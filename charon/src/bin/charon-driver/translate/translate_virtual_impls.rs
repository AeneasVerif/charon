//! Virtual impls are trait impls that rustc considers to exist but which don't have a `DefId`. We generate
//! a `TraitImpl` and method ourselves, as if they had been normal source-code impls.
use super::translate_ctx::*;
use crate::hax;
use charon_lib::ast::*;

/// The built-in impl or method to generate. These impls use a hax derived id.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VirtualImplKind {
    /// A fictitious `impl Destruct for T` whose `drop_glue` method contains the drop glue code for
    /// `T`: it calls `Drop::drop` for the type and then drops its fields.
    Destruct,
    /// An impl of the appropriate `Fn*` trait for a closure, function item or function pointer.
    /// Its method is `call_once`, `call_mut` or `call`.
    Callable(ClosureKind),
}

impl VirtualImplKind {
    pub fn virtual_trait(self) -> hax::VirtualTrait {
        match self {
            VirtualImplKind::Destruct => hax::VirtualTrait::Destruct,
            VirtualImplKind::Callable(ClosureKind::FnOnce) => hax::VirtualTrait::FnOnce,
            VirtualImplKind::Callable(ClosureKind::FnMut) => hax::VirtualTrait::FnMut,
            VirtualImplKind::Callable(ClosureKind::Fn) => hax::VirtualTrait::Fn,
        }
    }

    /// Whether the method we generate takes `self` by reference. If so, it takes an extra lifetime
    /// parameter for that borrow.
    pub fn has_self_borrow(self) -> bool {
        !matches!(self, VirtualImplKind::Callable(ClosureKind::FnOnce))
    }

    /// The derived item for the method we generate.
    pub fn method_derived_kind(self) -> hax::DerivedItemKind {
        match self {
            VirtualImplKind::Destruct => hax::DerivedItemKind::DropGlueMethodImpl,
            VirtualImplKind::Callable(kind) => hax::DerivedItemKind::FnCallMethodImpl(kind.into()),
        }
    }
}

impl<'tcx> ItemTransCtx<'tcx, '_> {
    fn virtual_method_id(
        &mut self,
        kind: VirtualImplKind,
        vimpl: &hax::VirtualTraitImpl<'tcx>,
        trait_id: TraitDeclId,
    ) -> Result<TraitMethodId, Error> {
        match kind {
            // Destruct doesn't have a method but we give it a fake one.
            VirtualImplKind::Destruct => {
                self.translate_drop_glue_method_id(&vimpl.trait_pred.trait_ref.def_id, trait_id)
            }
            _ => self.translate_trait_method_id(trait_id, &vimpl.methods[0].def_id),
        }
    }

    fn virtual_method_sig(
        &mut self,
        kind: VirtualImplKind,
        span: Span,
        vimpl: &hax::VirtualTraitImpl<'tcx>,
        self_ty: Ty,
    ) -> Result<FunSig, Error> {
        let self_borrow_region = self
            .the_only_binder()
            .self_borrow_region
            .map(|rid| Region::Var(DeBruijnVar::new_at_zero(rid)));
        Ok(match kind {
            // Destruct doesn't have a method but we give it a fake one.
            VirtualImplKind::Destruct => {
                self.drop_glue_method_sig(self_ty, self_borrow_region.unwrap())
            }
            _ => self
                .translate_poly_fun_sig(span, &vimpl.methods[0].sig)?
                .apply(self_borrow_region.into_iter().collect()),
        })
    }

    fn virtual_method_body(
        &mut self,
        kind: VirtualImplKind,
        span: Span,
        def: &hax::FullDef<'tcx>,
        signature: &FunSig,
    ) -> Result<Body, Error> {
        match kind {
            VirtualImplKind::Destruct => self.translate_drop_glue_method_body(span, def),
            VirtualImplKind::Callable(target_kind) => {
                self.translate_callable_method_body(span, def, target_kind, signature)
            }
        }
    }

    #[tracing::instrument(skip(self, item_meta, def))]
    pub fn translate_virtual_impl(
        mut self,
        impl_id: TraitImplId,
        item_meta: ItemMeta,
        def: &hax::FullDef<'tcx>,
    ) -> Result<TraitImpl, Error> {
        let span = item_meta.span;
        let kind = match def.def_id().as_derived() {
            Some(hax::DerivedItemKind::DestructImpl) => VirtualImplKind::Destruct,
            Some(hax::DerivedItemKind::FnImpl(kind)) => {
                let kind = super::translate_closures::translate_closure_kind(kind);
                VirtualImplKind::Callable(kind)
            }
            _ => unreachable!(),
        };
        let vimpl = def.virtual_impl(self.hax_state(), kind.virtual_trait());
        let mut timpl = self.translate_virtual_trait_impl(impl_id, item_meta, def.this(), vimpl)?;

        // In mono mode trait decls have no methods except `Desctruct::drop_glue`
        if self.monomorphize() && kind != VirtualImplKind::Destruct {
            return Ok(timpl);
        }

        // Add the method we generate. It takes the impl generics, plus a lifetime for the borrow
        // of `self` if it takes `self` by reference.
        let trait_id = timpl.impl_trait.id;
        let method_id = self.virtual_method_id(kind, vimpl, trait_id)?;
        let method_binder = {
            let s = self.hax_state_with_id();
            let method_item = def
                .this()
                .derived_base(s)
                .make_derived(s, kind.method_derived_kind());
            let fun_id = self.register_item(span, &method_item);
            let method_params = if kind.has_self_borrow() {
                Self::self_borrow_params()
            } else {
                GenericParams::empty()
            };
            let generics = self
                .outermost_binder()
                .params
                .identity_args_at_depth(DeBruijnId::one())
                .concat(&method_params.identity_args());
            Binder::new(
                BinderKind::TraitMethod(trait_id, method_id),
                method_params,
                FunDeclRef {
                    id: fun_id,
                    generics: Box::new(generics),
                },
            )
        };
        timpl.methods.set_slot_extend(method_id, method_binder);

        Ok(timpl)
    }

    /// Translate the method we generate for a virtual impl.
    #[tracing::instrument(skip(self, item_meta, def))]
    pub fn translate_virtual_method(
        mut self,
        def_id: FunDeclId,
        item_meta: ItemMeta,
        def: &hax::FullDef<'tcx>,
    ) -> Result<FunDecl, Error> {
        let span = item_meta.span;
        let vimpl_kind = match def.def_id().as_derived() {
            Some(hax::DerivedItemKind::DropGlueMethodImpl) => VirtualImplKind::Destruct,
            Some(hax::DerivedItemKind::FnCallMethodImpl(kind)) => {
                let kind = super::translate_closures::translate_closure_kind(kind);
                VirtualImplKind::Callable(kind)
            }
            _ => unreachable!(),
        };
        let vimpl = def.virtual_impl(self.hax_state(), vimpl_kind.virtual_trait());
        let trait_pred = &vimpl.trait_pred;
        let implemented_trait = self.translate_trait_predicate(span, trait_pred)?;
        let item_id = self.virtual_method_id(vimpl_kind, vimpl, implemented_trait.id)?;
        let self_ty = implemented_trait
            .self_ty(&self.t_ctx.translated)
            .unwrap()
            .clone();
        let signature = self.virtual_method_sig(vimpl_kind, span, vimpl, self_ty)?;

        let src = {
            let mut impl_generics = self.the_only_binder().params.identity_args();
            if vimpl_kind.has_self_borrow() {
                impl_generics.regions.pop();
            }
            let impl_kind = match vimpl_kind {
                VirtualImplKind::Destruct => hax::DerivedItemKind::DestructImpl,
                VirtualImplKind::Callable(kind) => hax::DerivedItemKind::FnImpl(kind.into()),
            };
            let impl_item = def
                .this()
                .derived_base(self.hax_state())
                .make_derived(self.hax_state_with_id(), impl_kind);
            let impl_id = self.register_item(span, &impl_item);
            FunSource::TraitImpl {
                impl_ref: TraitImplRef {
                    id: impl_id,
                    generics: Box::new(impl_generics),
                },
                trait_ref: implemented_trait,
                item_id,
                reuses_default: false,
            }
        };

        let body = if item_meta.opacity.with_private_contents().is_opaque() {
            Body::Opaque
        } else {
            self.virtual_method_body(vimpl_kind, span, def, &signature)?
        };

        Ok(FunDecl {
            def_id,
            item_meta,
            generics: self.into_generics(),
            signature: Box::new(signature),
            src,
            body,
        })
    }
}
