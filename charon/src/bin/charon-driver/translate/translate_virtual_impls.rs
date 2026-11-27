//! Virtual impls are trait impls that rustc considers to exist but which don't have a `DefId`. We generate
//! a `TraitImpl` and method ourselves, as if they had been normal source-code impls.
use super::translate_ctx::*;
use crate::hax;
use crate::translate::translate_crate::{TransItemSourceKind, VirtualImplKind};
use charon_lib::ast::*;

impl VirtualImplKind {
    pub fn from_virtual_trait(vtrait: hax::VirtualTrait) -> Self {
        match vtrait {
            hax::VirtualTrait::Destruct => VirtualImplKind::Destruct,
            hax::VirtualTrait::FnOnce => VirtualImplKind::Callable(ClosureKind::FnOnce),
            hax::VirtualTrait::FnMut => VirtualImplKind::Callable(ClosureKind::FnMut),
            hax::VirtualTrait::Fn => VirtualImplKind::Callable(ClosureKind::Fn),
        }
    }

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

    /// The name of the method we generate.
    pub fn method_path_elem(self) -> PathElem {
        match self {
            VirtualImplKind::Destruct => {
                PathElem::Builtin(BuiltinPathElem::DropGlue, Disambiguator::ZERO)
            }
            VirtualImplKind::Callable(kind) => {
                PathElem::Ident(kind.method_name().into(), Disambiguator::ZERO)
            }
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

    fn virtual_method_body(
        &mut self,
        kind: VirtualImplKind,
        span: Span,
        self_def: &hax::FullDef<'tcx>,
        vimpl: &hax::VirtualTraitImpl<'tcx>,
        signature: &FunSig,
    ) -> Result<Body, Error> {
        match kind {
            VirtualImplKind::Destruct => self.translate_drop_glue_method_body(span, self_def),
            VirtualImplKind::Callable(target_kind) => {
                self.translate_callable_method_body(span, self_def, vimpl, target_kind, signature)
            }
        }
    }

    #[tracing::instrument(skip(self, item_meta, def))]
    pub fn translate_virtual_impl(
        mut self,
        impl_id: TraitImplId,
        item_meta: ItemMeta,
        def: &hax::FullDef<'tcx>,
        kind: VirtualImplKind,
    ) -> Result<TraitImpl, Error> {
        let span = item_meta.span;
        // `Fn*` impls have their own `DefId`; the `Destruct` impl is identified by its self type.
        // The vtable is still identified by the self item.
        let (vimpl, self_item) = if let hax::FullDefKind::VirtualImpl(v) = def.kind() {
            let self_item = def.param_env().unwrap().parent.clone().unwrap();
            (&v.vimpl, self_item)
        } else {
            let vimpl = def.virtual_impl(self.hax_state(), kind.virtual_trait());
            (vimpl, def.this().clone())
        };
        let mut timpl = self.translate_virtual_trait_impl(
            impl_id,
            item_meta,
            &self_item,
            TransImplSource::Virtual(kind),
            vimpl,
        )?;

        // In mono mode trait decls have no methods except `Desctruct::drop_glue`
        if self.monomorphize() && kind != VirtualImplKind::Destruct {
            return Ok(timpl);
        }

        // Add the method we generate. It takes the impl generics, plus a lifetime for the borrow
        // of `self` if it takes `self` by reference.
        let trait_id = timpl.impl_trait.id;
        let method_id = self.virtual_method_id(kind, vimpl, trait_id)?;
        let method_binder = {
            let fun_id = if let Some(id) = def.def_id().as_virtual_impl() {
                let method_item = def
                    .this()
                    .with_def_id(self.hax_state(), &id.method_def_id(self.hax_state()));
                self.register_item(span, &method_item, TransItemSourceKind::Fun)
            } else {
                self.register_item(span, def.this(), TransItemSourceKind::VirtualMethod(kind))
            };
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
        kind: VirtualImplKind,
    ) -> Result<FunDecl, Error> {
        let span = item_meta.span;
        // `Fn*` impls and their method have their own `DefId`; the `Destruct` impl and its method
        // are identified by their self type.
        let impl_def;
        let self_def;
        let (self_def, vimpl, impl_item, impl_kind) =
            if let hax::FullDefKind::VirtualAssocFn(_) = def.kind() {
                let impl_item = def.param_env().unwrap().parent.clone().unwrap();
                impl_def = self.hax_def(&impl_item)?;
                let hax::FullDefKind::VirtualImpl(v) = impl_def.kind() else {
                    unreachable!()
                };
                self_def = self.hax_def(impl_def.param_env().unwrap().parent.as_ref().unwrap())?;
                (&*self_def, &v.vimpl, impl_item, TransImplSource::Normal)
            } else {
                let vimpl = def.virtual_impl(self.hax_state(), kind.virtual_trait());
                (
                    def,
                    vimpl,
                    def.this().clone(),
                    TransImplSource::Virtual(kind),
                )
            };
        let trait_pred = &vimpl.trait_pred;
        let implemented_trait = self.translate_trait_predicate(span, trait_pred)?;
        let item_id = self.virtual_method_id(kind, vimpl, implemented_trait.id)?;
        let signature = match def.kind() {
            hax::FullDefKind::VirtualAssocFn(m) => self.translate_fun_sig(span, &m.sig.value)?,
            // Destruct doesn't have a method but we give it a fake one.
            _ => {
                let self_ty = implemented_trait
                    .self_ty(&self.t_ctx.translated)
                    .unwrap()
                    .clone();
                let self_borrow_region = self.self_borrow_region();
                self.drop_glue_method_sig(self_ty, self_borrow_region)
            }
        };

        let src = {
            let mut impl_generics = self.the_only_binder().params.identity_args();
            if kind.has_self_borrow() {
                impl_generics.regions.pop();
            }
            let impl_id =
                self.register_item(span, &impl_item, TransItemSourceKind::TraitImpl(impl_kind));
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
            self.virtual_method_body(kind, span, self_def, vimpl, &signature)?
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
