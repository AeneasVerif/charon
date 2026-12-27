use super::translate_crate::*;
use super::translate_ctx::*;
use crate::frontend as front;
use crate::frontend::{BaseState, SInto, UnderOwnerState};
use charon_lib::ast::*;
use charon_lib::formatter::IntoFormatter;
use charon_lib::options::ConstHandling;
use charon_lib::pretty::Pretty;
use itertools::Itertools;
use rustc_middle::ty;
use rustc_span::sym;
use std::mem;

impl<'tcx> TranslateCtx<'tcx> {
    pub(crate) fn translate_item(&mut self, item_src: &TransItemSource<'tcx>) {
        let _guard = charon_lib::timing::scope_lazy("translate-item", || {
            let kind = format!("{:?}", item_src.kind());
            kind.split('(').next().unwrap().to_owned()
        });
        let trans_id = self.register_no_enqueue(&None, item_src);
        let def_id = item_src.def_id();
        if self.translate_stack.contains(&trans_id) {
            register_error!(
                self,
                Span::dummy(),
                "Cycle detected while translating {def_id:?}! Stack: {:?}",
                &self.translate_stack
            );
            return;
        }
        self.translate_stack.push(trans_id);
        let error = self.with_def_id(def_id, &trans_id, |mut ctx| {
            let span = ctx.def_span(def_id);
            // Catch cycles
            let res = {
                // Stopgap measure because there are still many panics in charon and the frontend.
                let mut ctx = std::panic::AssertUnwindSafe(&mut ctx);
                std::panic::catch_unwind(move || ctx.translate_item_aux(item_src, trans_id))
            };
            match res {
                Ok(Ok(())) => None,
                // Translation error
                Ok(Err(err)) => {
                    register_error!(ctx, span, "Item `{def_id:?}` caused errors; ignoring.");
                    Some(err)
                }
                // Panic
                Err(_) => Some(register_error!(
                    ctx,
                    span,
                    "Thread panicked when extracting item `{def_id:?}`."
                )),
            }
        });
        if let Some(trans_id) = trans_id.as_item()
            && self.errors.borrow().item_has_errors(trans_id)
        {
            match self.translated.get_item_mut(trans_id) {
                Some(mut item) => item.item_meta().has_errors = true,
                None => {
                    if let Some(error) = error {
                        self.translated
                            .set_not_translated_reason(trans_id, NotTranslatedReason::Error(error))
                    }
                }
            }
        }
        // We must be careful not to early-return from this function to not unbalance the stack.
        self.translate_stack.pop();
    }

    pub(crate) fn translate_item_aux(
        &mut self,
        item_src: &TransItemSource<'tcx>,
        trans_id: ItemOrModuleId,
    ) -> Result<(), Error> {
        let name = match trans_id.as_item() {
            // Items get their name when they're registered.
            Some(id) => self.translated.item_name(id).clone(),
            None => self.translate_name(item_src),
        };
        let opacity = self.opacity_for_name(&name);
        // We always translate at least a skeleton of impls, so that names render.
        if opacity.is_invisible() && !item_src.kind().is_trait_impl() {
            // Don't even start translating the item. In particular don't call `frontend_def` on it.
            if let Some(id) = trans_id.as_item() {
                self.translated
                    .set_not_translated_reason(id, NotTranslatedReason::Excluded);
            }
            return Ok(());
        }
        let def = self.frontend_def_for_item(item_src)?;
        let item_meta = self.translate_item_meta(&def, item_src, name, opacity);
        if item_meta.opacity.is_invisible() && !item_src.kind().is_trait_impl() {
            if let Some(id) = trans_id.as_item() {
                self.translated
                    .set_not_translated_reason(id, NotTranslatedReason::Excluded);
            }
            return Ok(());
        }

        // For items in the current crate that have bodies, also enqueue items defined in that
        // body.
        if !item_meta.opacity.is_opaque()
            && let Some(def_id) = def.def_id().derived_base().as_real_def_id()
            && let Some(ldid) = def_id.as_local()
            && let node = self.tcx.hir_node_by_def_id(ldid)
            && let Some(body_id) = node.body_id()
        {
            use rustc_hir::intravisit;
            struct EnqueueNestedItems<'a, 'tcx> {
                ctx: &'a mut TranslateCtx<'tcx>,
                parent: ContainmentNode,
            }
            impl<'tcx> intravisit::Visitor<'tcx> for EnqueueNestedItems<'_, 'tcx> {
                fn visit_nested_item(&mut self, id: rustc_hir::ItemId) {
                    let def_id = id.owner_id.def_id.to_def_id();
                    let def_id = def_id.sinto(&self.ctx.frontend_state);
                    self.ctx.enqueue_module_item(&def_id, self.parent);
                }
            }
            let body = self.tcx.hir_body(body_id);
            intravisit::walk_body(
                &mut EnqueueNestedItems {
                    ctx: self,
                    parent: trans_id.into(),
                },
                body,
            );
        }

        // Initialize the item translation context
        let mut bt_ctx = ItemTransCtx::new(item_src.clone(), trans_id, self);
        trace!(
            "About to translate item `{:?}`; \
            target_id={trans_id:?}, mono={}",
            def.def_id(),
            bt_ctx.monomorphize(),
        );
        let trans_kind = item_src.kind();
        if !matches!(trans_kind, ItemOrModuleKind::Module) {
            bt_ctx.translate_item_generics(item_meta.span, &def)?;
        }
        match trans_kind {
            ItemOrModuleKind::Module => bt_ctx.register_module(item_meta, &def),
            ItemOrModuleKind::Item(ItemKind::Type) => {
                let id = trans_id.expect_item();
                let ty = bt_ctx.translate_type_decl(id, item_meta, &def)?;
                self.translated.type_decls.set_slot(id, ty);
            }
            ItemOrModuleKind::Item(ItemKind::Fun) => {
                let id = trans_id.expect_item();
                let fun_decl = bt_ctx.translate_fun_decl(id, item_meta, &def)?;
                self.translated.fun_decls.set_slot(id, fun_decl);
            }
            ItemOrModuleKind::Item(ItemKind::Global) => {
                let id = trans_id.expect_item();
                let global_decl = bt_ctx.translate_global(id, item_meta, &def)?;
                self.translated.global_decls.set_slot(id, global_decl);
            }
            ItemOrModuleKind::Item(ItemKind::TraitDecl) => {
                let id = trans_id.expect_item();
                let trait_decl = bt_ctx.translate_trait_decl(id, item_meta, &def)?;
                self.translated.trait_decls.set_slot(id, trait_decl);
            }
            ItemOrModuleKind::Item(ItemKind::TraitImpl) => {
                let id = trans_id.expect_item();
                let trait_impl = bt_ctx.translate_trait_impl(id, item_meta, &def)?;
                self.translated.trait_impls.set_slot(id, trait_impl);
            }
        }
        Ok(())
    }

    /// While translating an item you may need the contents of another. Use this to retreive the
    /// translated version of this item. Use with care as this could create cycles.
    pub(crate) fn get_or_translate(&mut self, id: ItemId) -> Result<ItemRef<'_>, Error> {
        // We have to call `get_item` a few times because we're running into the classic `Polonius`
        // problem case.
        if self.translated.get_item(id).is_none() {
            let item_source = self.reverse_id_map.get(&id).unwrap().clone();
            self.translate_item(&item_source);
            if self.translated.get_item(id).is_none() {
                let span = self.def_span(item_source.def_id());
                let name = id.to_string_with_ctx(&self.into_fmt());
                // Not a real error, its message won't be displayed.
                return Err(Error {
                    span,
                    msg: format!("Failed to translate item {name}."),
                });
                // raise_error!(self, span, "Failed to translate item {name}.")
            }
            // Add to avoid the double translation of the same item
            self.processed.insert(item_source.clone());
        }
        let item = self.translated.get_item(id);
        Ok(item.unwrap())
    }

    /// Record that `method_id` is an implementation of the given method of the trait. If the
    /// method is not used anywhere yet we simply record the implementation. If the method is used
    /// then we enqueue it for translation.
    pub fn register_method_impl(
        &mut self,
        trait_id: TraitDeclId,
        method_id: TraitMethodId,
        fun_id: FunDeclId,
    ) {
        match &mut self.method_status[trait_id][method_id] {
            MethodStatus::Unused { implementors } => {
                implementors.insert(fun_id);
            }
            MethodStatus::Used => {
                self.enqueue_id(fun_id);
            }
        }
    }

    /// Mark the method as "used", which will enqueue for translation all the implementations of
    /// that method.
    pub fn mark_method_as_used(&mut self, trait_id: TraitDeclId, method_id: TraitMethodId) {
        let old_status = mem::replace(
            &mut self.method_status[trait_id][method_id],
            MethodStatus::Used,
        );
        match old_status {
            MethodStatus::Unused { implementors } => {
                for fun_id in implementors {
                    self.enqueue_id(fun_id);
                }
            }
            MethodStatus::Used => {}
        }
    }

    /// Cleanup the trait impls:
    /// - keep only the methods we marked as "used"
    /// - mark as lazy the impl vtables we didn't translate
    pub fn cleanup_impls(&mut self) {
        let method_is_used = |trait_id: TraitDeclId, method_id: TraitMethodId| {
            matches!(self.method_status[trait_id][method_id], MethodStatus::Used)
        };
        for tdecl in self.translated.trait_decls.iter_mut() {
            tdecl
                .methods
                .retain(|i, _m| method_is_used(tdecl.def_id, i));
        }
        for timpl in self.translated.trait_impls.iter_mut() {
            let trait_id = timpl.impl_trait.id;
            timpl.methods.retain(|i, _m| method_is_used(trait_id, i));
            if let VTableDecl::VTable(vtable) = &timpl.vtable
                && self.translated.global_decls.get(vtable.id).is_none()
            {
                timpl.vtable = VTableDecl::Lazy;
            }
        }
    }
}

enum TraitItemSource {
    Default {
        trait_ref: TraitDeclRef,
        item_id: AssocItemId,
    },
    Impl {
        impl_ref: TraitImplRef,
        trait_ref: TraitDeclRef,
        item_id: AssocItemId,
        reuses_default: bool,
    },
}

impl<'tcx> ItemTransCtx<'tcx, '_> {
    /// Register the items inside this module or inherent impl.
    // TODO: we may want to accumulate the set of modules we found, to check that all
    // the opaque modules given as arguments actually exist
    #[tracing::instrument(skip(self, item_meta, def))]
    pub(crate) fn register_module(&mut self, item_meta: ItemMeta, def: &front::FullDef<'tcx>) {
        if !item_meta.opacity.is_transparent() {
            return;
        }
        let this: ContainmentNode = self.item_id.into();
        match def.kind() {
            front::FullDefKind::InherentImpl(i) => {
                for item_id in i.items(self.frontend_state()) {
                    self.t_ctx.enqueue_module_item(item_id, this);
                }
            }
            front::FullDefKind::Mod(m) => {
                for (_, def_id) in m.items(self.frontend_state()) {
                    self.t_ctx.enqueue_module_item(def_id, this);
                }
            }
            _ => panic!("Item should be a module but isn't: {def:?}"),
        }
    }

    fn get_trait_item_source(
        &mut self,
        span: Span,
        def: &front::FullDef<'tcx>,
    ) -> Result<Option<TraitItemSource>, Error> {
        let Some(assoc) = def.as_associated_item() else {
            return Ok(None);
        };
        Ok(Some(match assoc.container() {
            // E.g.:
            // ```
            // impl<T> List<T> {
            //   fn new() -> Self { ... } <- inherent method
            // }
            // ```
            front::AssocItemContainer::InherentImplContainer => return Ok(None),
            // E.g.:
            // ```
            // impl Foo for Bar {
            //   fn baz(...) { ... } // <- implementation of a trait method
            // }
            // ```
            front::AssocItemContainer::TraitImplContainer { .. } => {
                let impl_ = assoc.param_env().parent.as_ref().unwrap();
                let implemented_trait_ref = assoc.trait_ref(self.frontend_state()).unwrap();
                let impl_ref = self.translate_trait_impl_ref(span, impl_)?;
                let trait_ref = self.translate_trait_ref(span, &implemented_trait_ref)?;
                let item_id = self.translate_assoc_item_id(trait_ref.id, assoc.def_id())?;
                if matches!(assoc, front::AssocItem::Fn(_)) {
                    // If the implementation is getting translated, that means the method is
                    // getting used.
                    let method_id = *item_id.as_method().unwrap();
                    self.mark_method_as_used(trait_ref.id, method_id);
                }
                TraitItemSource::Impl {
                    impl_ref,
                    trait_ref,
                    item_id,
                    reuses_default: false,
                }
            }
            // This method is the *declaration* of a trait item
            // E.g.:
            // ```
            // trait Foo {
            //   fn baz(...); // <- declaration of a trait method
            // }
            // ```
            front::AssocItemContainer::TraitContainer => {
                let trait_ref = assoc.param_env().parent.as_ref().unwrap();
                // The trait id should be Some(...): trait markers (that we may eliminate)
                // don't have associated items.
                let trait_ref = self.translate_trait_ref(span, trait_ref)?;
                let item_id = self.translate_assoc_item_id(trait_ref.id, assoc.def_id())?;
                if matches!(assoc, front::AssocItem::Fn(_)) {
                    // If the method fundecl is getting translated, that means the method is
                    // getting used.
                    let method_id = *item_id.as_method().unwrap();
                    self.mark_method_as_used(trait_ref.id, method_id);
                }
                TraitItemSource::Default { trait_ref, item_id }
            }
        }))
    }

    /// Translate a type definition.
    ///
    /// Note that we translate the types one by one: we don't need to take into
    /// account the fact that some types are mutually recursive at this point
    /// (we will need to take that into account when generating the code in a file).
    #[tracing::instrument(skip(self, item_meta, def))]
    pub fn translate_type_decl(
        mut self,
        trans_id: TypeDeclId,
        item_meta: ItemMeta,
        def: &front::FullDef<'tcx>,
    ) -> Result<TypeDecl, Error> {
        if let front::FullDefKind::Adt(adt) = def.kind()
            && matches!(adt.adt_kind(), front::AdtKind::VTable)
        {
            let trait_def = self.poly_frontend_def(def.def_id().peel_derived())?;
            return self.translate_vtable_struct(trans_id, item_meta, &trait_def);
        }
        let span = item_meta.span;

        // Get the kind of the type decl.
        let src = if let front::FullDefKind::Closure(_) = def.kind() {
            let info = self.translate_closure_info(span, def)?;
            TypeSource::Closure { info }
        } else if let front::FullDefKind::Coroutine(_) = def.kind() {
            let info = self.translate_coroutine_info(span, def)?;
            TypeSource::Coroutine { info }
        } else if let Some(builtin) = self.recognize_builtin_adt(def.this()) {
            TypeSource::Builtin(builtin)
        } else {
            TypeSource::Normal
        };

        // Translate type body
        let kind = match def.kind() {
            _ if item_meta.opacity.is_opaque() => Ok(TypeDeclKind::Opaque),
            front::FullDefKind::OpaqueTy | front::FullDefKind::ForeignTy => {
                Ok(TypeDeclKind::Opaque)
            }
            front::FullDefKind::TyAlias(a) => {
                // Don't error on missing trait refs.
                self.error_on_trait_proof_error = false;
                self.translate_ty(span, a.ty()).map(TypeDeclKind::Alias)
            }
            front::FullDefKind::Adt(_) => self.translate_adt_def(trans_id, span, &item_meta, def),
            front::FullDefKind::Closure(c) => self.translate_closure_adt(span, c),
            front::FullDefKind::Coroutine(c) => self.translate_coroutine_adt(span, def, c),
            _ => panic!("Unexpected item when translating types: {def:?}"),
        };

        let kind = match kind {
            Ok(kind) => kind,
            Err(err) => TypeDeclKind::Error(err.msg),
        };

        // Also translate the `Drop` impl of the type. A generic function may drop a value whose type only
        // its caller mentions: then nothing else mentions the impl, and consumers could not know that
        // dropping the type runs code. As no item depends on it, the impl may be absent from
        // `ordered_decls`. In mono mode, the drop itself mentions the impl. The drop of an opaque type
        // may run any code anyway.
        if !self.monomorphize()
            && !matches!(kind, TypeDeclKind::Opaque)
            && matches!(def.kind(), front::FullDefKind::Adt(_))
            && let Some(rust_def_id) = def.def_id().as_real_def_id()
            && let Some(destructor) = self.tcx.adt_destructor(rust_def_id)
        {
            let impl_def_id = self.tcx.parent(destructor.did).sinto(&self.frontend_state);
            let impl_def = self.poly_frontend_def(&impl_def_id)?;
            let _: TraitImplId = self.register_item(span, impl_def.this());
        }

        let layout = TargetLayouts(
            self.translate_layout(span, def.this(), Some(&kind))
                .into_iter()
                .map(|l| (self.get_target_triple(), l))
                .collect(),
        );
        let ptr_metadata = self.translate_ptr_metadata(span, def.this())?;
        // We compute the marker traits. We can not compute markers when the type
        // is generic (because the answer might depend on the markers of the parameters),
        // but when the only generics are lifetimes we can, since lifetimes do not affect
        // the marker traits.
        let marker_traits = (!def.this().mentions_non_lt_param).then(|| {
            let ty = def.type_of(&self.frontend_state).unwrap();
            let tcx = self.frontend_state.base().tcx;
            let typing_env = self.frontend_state.typing_env();
            let implements = |trait_id| {
                let tref = ty::Binder::dummy(ty::TraitRef::new(tcx, trait_id, [ty]));
                !front::solve_trait(&self.frontend_state, tref)
                    .kind
                    .is_error()
            };
            Box::new(ImplementsMarkerTraits {
                is_sized: ty.is_sized(tcx, typing_env),
                is_send: implements(tcx.get_diagnostic_item(sym::Send).unwrap()),
                is_sync: implements(tcx.lang_items().sync_trait().unwrap()),
                is_freeze: ty.is_freeze(tcx, typing_env),
                is_unpin: ty.is_unpin(tcx, typing_env),
            })
        });
        Ok(TypeDecl {
            def_id: trans_id,
            item_meta,
            generics: self.into_generics(),
            kind,
            src,
            layout,
            monomorphic_layouts: Default::default(),
            ptr_metadata,
            marker_traits,
        })
    }

    /// Translate one function.
    #[tracing::instrument(skip(self, item_meta, def))]
    pub fn translate_fun_decl(
        mut self,
        def_id: FunDeclId,
        item_meta: ItemMeta,
        def: &front::FullDef<'tcx>,
    ) -> Result<FunDecl, Error> {
        use front::DerivedItemKind;
        let span = item_meta.span;

        let src = if def.def_id().as_derived() == Some(&DerivedItemKind::Initializer) {
            let global_id =
                self.register_item(span, &def.this().derived_base(self.frontend_state()));
            FunSource::GlobalInitializer(GlobalDeclRef {
                id: global_id,
                generics: Box::new(self.outermost_generics().identity_args()),
            })
        } else if matches!(
            def.def_id().as_derived(),
            Some(DerivedItemKind::VTableMethodShim | DerivedItemKind::VTableDropShim)
        ) {
            FunSource::VTableShim
        } else if matches!(
            def.def_id().kind,
            front::DefKind::Fn(front::FnKind::Ctor(_))
        ) {
            FunSource::AdtConstructor
        } else if let Some(parent) = &def.param_env().unwrap().parent
            && matches!(parent.def_id.kind, front::DefKind::InherentImpl)
        {
            let parent_def = self.frontend_def(parent)?;
            let self_ty = parent_def
                .kind()
                .as_inherent_impl()
                .unwrap()
                .ty(self.frontend_state());
            FunSource::InherentImpl {
                self_ty: self.translate_ty(span, &self_ty)?,
            }
        } else {
            match self.get_trait_item_source(span, def)? {
                None => FunSource::Normal,
                Some(TraitItemSource::Default { trait_ref, item_id }) => FunSource::TraitDefault {
                    trait_ref,
                    item_id: *item_id.as_method().unwrap(),
                },
                Some(TraitItemSource::Impl {
                    impl_ref,
                    trait_ref,
                    item_id,
                    reuses_default,
                }) => FunSource::TraitImpl {
                    impl_ref,
                    trait_ref,
                    item_id: *item_id.as_method().unwrap(),
                    reuses_default,
                },
            }
        };

        // Translate the function signature
        trace!("Translating function signature");
        let signature = match def.kind() {
            front::FullDefKind::Fn(f) => self.translate_fun_sig(span, &f.sig().value)?,
            _ => panic!("Unexpected definition for function: {def:?}"),
        };

        let intrinsic_def_id = match def.def_id().as_derived() {
            Some(DerivedItemKind::IntrinsicFallback) => def.def_id().peel_derived(),
            _ => def.def_id(),
        };
        let intrinsic = intrinsic_def_id
            .as_real_def_id()
            .and_then(|id| self.tcx.intrinsic(id));

        let body = if let Some(intrinsic) = intrinsic
            && intrinsic.name == ty::Intrinsic::Rustc(sym::type_id)
            && def.def_id().as_derived() == Some(&front::DerivedItemKind::IntrinsicFallback)
        {
            self.build_type_id_body(span, &signature)?
        } else if let Some(intrinsic) = intrinsic
            && def.def_id().as_derived() != Some(&front::DerivedItemKind::IntrinsicFallback)
        {
            // we special-case type_id: we give it a custom fallback that is the spec
            let is_type_id = intrinsic.name == ty::Intrinsic::Rustc(sym::type_id);
            let arg_names = self.translate_argument_names(def, signature.inputs.len());
            let fallback = if intrinsic.must_be_overridden && !is_type_id {
                None
            } else {
                let fallback = def.this().make_derived(
                    self.frontend_state_with_id(),
                    front::DerivedItemKind::IntrinsicFallback,
                );
                Some(self.translate_item(span, &fallback)?)
            };
            // from nightly-2026-10-29 onwards, we can use tcx.tool_attrs for this (https://rust.tf/164900)
            let fallback_is_spec = item_meta
                .attr_info
                .attributes
                .iter()
                .filter_map(|a| a.as_unknown())
                .any(|a| a.path == "miri::intrinsic_fallback_is_spec");
            Body::Intrinsic {
                name: intrinsic.name.to_string(),
                arg_names,
                fallback,
                fallback_is_spec: fallback_is_spec || is_type_id,
            }
        } else if let Some(symbol) = self.t_ctx.extern_item_symbol_name(def) {
            let mut definition = LinkedExtern::Unlinked;
            if self.options.link_extern_fns
                && let front::FullDefKind::Fn(..) = def.kind()
            {
                let exported = self.t_ctx.exported_fns(&symbol);
                let mut translate_fn = |instance: ty::Instance<'tcx>| {
                    let item = front::ItemRef::translate(
                        self.frontend_state_with_id(),
                        instance.def_id(),
                        instance.args,
                    );
                    self.translate_item(span, &item)
                };
                definition = match exported {
                    ExportedFns::None => LinkedExtern::Unlinked,
                    ExportedFns::Strong(instance) => {
                        LinkedExtern::StronglyLinked(translate_fn(instance)?)
                    }
                    ExportedFns::Weak(instances) => LinkedExtern::WeaklyLinked(
                        instances.into_iter().map(translate_fn).try_collect()?,
                    ),
                    ExportedFns::AllocatorShim(instance) => {
                        LinkedExtern::AllocatorShim(translate_fn(instance)?)
                    }
                    ExportedFns::Many => {
                        register_error!(
                            self,
                            span,
                            "several functions are exported under the symbol `{symbol}`"
                        );
                        LinkedExtern::Unlinked
                    }
                };
            }
            Body::Extern { symbol, definition }
        } else if item_meta.diagnostic_item.as_deref()
            == Some(names::BOX_ASSUME_INIT_INTO_VEC_UNSAFE)
            && self.options.treat_box_as_builtin
        {
            // FIXME(#865): the MIR we get is unusably optimized. Instead we build our own body
            // here.
            self.build_box_assume_init_into_vec_unsafe(span, def)?
        } else if item_meta.lang_item.as_ref() == Some(&from_rustc::LangItem::DropGlue) {
            self.build_drop_glue_body(span, def, &signature)?
        } else if item_meta.opacity.with_private_contents().is_opaque() {
            Body::Opaque
        } else if matches!(
            def.def_id().kind,
            front::DefKind::Fn(front::FnKind::Ctor(_))
        ) {
            self.build_ctor_body(span, def)?
        } else if def.def_id().as_derived() == Some(&DerivedItemKind::ClosureAsFnCast) {
            self.translate_stateless_closure_as_fn_body(span, def, &signature)?
        } else if def.def_id().as_derived() == Some(&DerivedItemKind::VTableMethodShim) {
            self.translate_vtable_shim_body(span, def, &signature)?
        } else if def.def_id().as_derived() == Some(&DerivedItemKind::VTableDropShim) {
            self.translate_vtable_drop_shim_body(span, def, &signature)?
        } else if let Some(DerivedItemKind::BuiltinAssocItemImpl(_)) = def.def_id().as_derived() {
            match def.def_id().peel_derived().as_derived() {
                Some(DerivedItemKind::FnImpl(kind)) => {
                    let kind = super::translate_closures::translate_closure_kind(kind);
                    self.translate_callable_method_body(span, def, kind, &signature)?
                }
                Some(DerivedItemKind::DestructImpl) => {
                    self.translate_drop_glue_method_body(span, def)?
                }
                Some(DerivedItemKind::ShimImpl(_)) => {
                    let method = def.kind().as_fn().unwrap();
                    let body = method
                        .shim_body(self.frontend_state())
                        .expect("`ShimImpl`s have a shim");
                    self.translate_body(span, body, &None)
                }
                Some(DerivedItemKind::CoroutineImpl) => {
                    let base = def.this().derived_base(self.frontend_state());
                    let base_def = self.frontend_def(&base)?;
                    self.translate_def_body(span, &base_def)
                }
                _ => unreachable!("unexpected built-in impl"),
            }
        } else if def.def_id().as_derived() == Some(&DerivedItemKind::Initializer) {
            let base = def.this().peel_derived(self.frontend_state());
            let base_def = self.frontend_def(&base)?;
            if matches!(
                base.def_id.kind,
                front::DefKind::Const(front::ConstKind::Ctor(_))
            ) {
                self.build_ctor_body(span, &base_def)?
            } else {
                self.translate_def_body(span, &base_def)
            }
        } else {
            // Translate the MIR body for this definition.
            self.translate_def_body(item_meta.span, def)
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

    /// Translate one global.
    #[tracing::instrument(skip(self, item_meta, def))]
    pub fn translate_global(
        mut self,
        def_id: GlobalDeclId,
        item_meta: ItemMeta,
        def: &front::FullDef<'tcx>,
    ) -> Result<GlobalDecl, Error> {
        let span = item_meta.span;

        // Retrieve the kind
        let item_source = match self.get_trait_item_source(span, def)? {
            None if def.def_id().as_derived() == Some(&front::DerivedItemKind::VTableImpl) => {
                self.get_vtable_instance_source(span, def)?
            }
            None => GlobalSource::Normal,
            Some(TraitItemSource::Default { trait_ref, item_id }) => GlobalSource::TraitDefault {
                trait_ref,
                item_id: *item_id.as_const().unwrap(),
            },
            Some(TraitItemSource::Impl {
                impl_ref,
                trait_ref,
                item_id,
                reuses_default,
            }) => GlobalSource::TraitImpl {
                impl_ref,
                trait_ref,
                item_id: *item_id.as_const().unwrap(),
                reuses_default,
            },
        };

        trace!("Translating global type");
        let ty = match def.kind() {
            front::FullDefKind::Const(c) => c.ty(),
            front::FullDefKind::Static(s) => s.ty(),
            _ => panic!("Unexpected def for constant: {def:?}"),
        };
        let ty = self.translate_ty(span, ty)?;

        let (size, align) = if let front::DefIdBase::Alloc(alloc_id) = def.def_id().base {
            let tcx = self.t_ctx.tcx;
            let alloc = rustc_const_uneval::GlobalRef::Alloc(alloc_id)
                .memory(tcx)
                .unwrap()
                .inner();
            (
                Size::new(alloc.size().bytes()),
                Size::new(alloc.align.bytes()),
            )
        } else {
            let mut align = SizeExpr::align_of(&ty);
            if let front::FullDefKind::Static(_) = def.kind()
                && let Some(rust_def_id) = def.def_id().as_real_def_id()
                && let Some(attr_align) = self.t_ctx.tcx.codegen_fn_attrs(rust_def_id).alignment
            {
                align = SizeExpr::max_align(vec![
                    align,
                    SizeExpr::from_usize(attr_align.bytes().into()),
                ]);
            }
            (
                Size::from_expr(SizeExpr::size_of(&ty)),
                Size::from_expr(align),
            )
        };

        let global_kind = match def.kind() {
            front::FullDefKind::Static(_)
                if def.def_id().as_derived() == Some(&front::DerivedItemKind::VTableImpl) =>
            {
                GlobalKind::VTable
            }
            front::FullDefKind::Static(st) => {
                let s = self.frontend_state();
                let is_mut = st.mutability(s) == front::Mutability::Mut;
                let is_safe = st.safety(s) == front::Safety::Safe;
                let is_thread_local = st.thread_local(s);
                GlobalKind::Static {
                    is_mut,
                    is_safe,
                    is_thread_local,
                }
            }
            front::FullDefKind::Const(c)
                if matches!(
                    c.kind(),
                    front::ConstKind::TopLevel
                        | front::ConstKind::Assoc
                        | front::ConstKind::Ctor(_)
                ) =>
            {
                GlobalKind::NamedConst
            }
            front::FullDefKind::Const(_) => GlobalKind::AnonConst,
            _ => panic!("Unexpected def for constant: {def:?}"),
        };

        // Try to evaluate the constant/static into a value if requested. This isn't always
        // possible (e.g. for generic constants or recursive statics), in which case we fall back
        // to a call to the initializer below. Globals that stand for an anonymous allocation have
        // no initializer, so they are always evaluated.
        let is_anon_alloc = matches!(def.def_id().base, front::DefIdBase::Alloc(..));
        let mode = match self.options.consts {
            ConstHandling::Bytes => Some(front::ReadMode::Bytes),
            ConstHandling::Values => Some(front::ReadMode::Structured),
            ConstHandling::Initializers if is_anon_alloc => Some(front::ReadMode::Structured),
            ConstHandling::Initializers => None,
        };
        let value = if global_kind == GlobalKind::VTable {
            let kind = if item_meta.opacity.with_private_contents().is_opaque() {
                ConstantExprKind::Opaque("VTable was chosen to be opaque".to_string())
            } else {
                self.gen_vtable_value(span, def, ty.kind().as_adt().unwrap().clone())?
            };
            ConstantExpr::new(kind, ty.clone())
        } else if let front::FullDefKind::Static(_) = def.kind()
            && let Some(rust_def_id) = def.def_id().as_real_def_id()
            && self
                .t_ctx
                .tcx
                .codegen_fn_attrs(rust_def_id)
                .import_linkage
                .is_some()
            && let Some(symbol) = self.t_ctx.extern_item_symbol_name(def)
        {
            // A foreign static with `#[linkage]` holds the address of the symbol it names.
            let addr = ConstantExpr::new(
                ConstantExprKind::ExternSymbol(symbol),
                Ty::new(TyKind::RawPtr(Ty::mk_unit(), RefKind::Shared)),
            );
            ConstantExpr::new(
                ConstantExprKind::Cast(addr, CastKind::Transmute(ty.clone())),
                ty.clone(),
            )
        } else if let Some(evaluated) =
            mode.and_then(|mode| def.evaluate(self.frontend_state_with_id(), mode))
        {
            self.translate_constant_expr(span, &evaluated)?
        } else {
            // Default: the value is a call to the initializer function, which uses the same
            // generic parameters as the global.
            let initializer = self.register_item(
                span,
                &def.this().make_derived(
                    self.frontend_state_with_id(),
                    front::DerivedItemKind::Initializer,
                ),
            );
            ConstantExpr::new(
                ConstantExprKind::Call(
                    FnPtr::new(
                        FnPtrKind::Fun(initializer),
                        self.outermost_generics().identity_args(),
                    ),
                    vec![],
                ),
                ty.clone(),
            )
        };

        Ok(GlobalDecl {
            def_id,
            item_meta,
            generics: self.into_generics(),
            ty,
            size,
            align,
            ptr_metadata: ConstantExpr::mk_unit(),
            src: item_source,
            global_kind,
            value,
        })
    }

    // either Poly or MonoTrait
    #[tracing::instrument(skip(self, item_meta, def))]
    pub fn translate_trait_decl(
        mut self,
        trait_decl_id: TraitDeclId,
        item_meta: ItemMeta,
        def: &front::FullDef<'tcx>,
    ) -> Result<TraitDecl, Error> {
        let span = item_meta.span;

        let front::FullDefKind::Trait(t) = def.kind() else {
            raise_error!(self, span, "Unexpected definition: {def:?}");
        };
        let s = self.frontend_state();
        let implied_predicates = t.implied_predicates();
        let src = if t.is_alias(s) {
            TraitDeclSource::TraitAlias
        } else {
            TraitDeclSource::Normal
        };
        let is_unsafe = t.is_unsafe(s);
        let is_auto = t.is_auto(s);
        let impl_restriction = if let Some(mod_id) = t.impl_restriction(s) {
            let mod_src = TransItemSource::polymorphic(&mod_id);
            ImplRestriction::Restricted(self.translate_name(&mod_src))
        } else {
            ImplRestriction::Unrestricted
        };

        // Register implied predicates. We gather the clauses and consider the other predicates as
        // required since the distinction doesn't matter for non-trait-clauses.
        let mut implied_clauses = Default::default();
        self.translate_predicates(
            implied_predicates,
            PredicateOrigin::WhereClauseOnTrait,
            Some(&mut implied_clauses),
        )?;

        let vtable = self.translate_vtable_struct_ref_no_enqueue(span, def.this())?;

        if t.is_alias(self.frontend_state()) {
            // Trait aliases don't have any items. Everything interesting is in the parent clauses.
            return Ok(TraitDecl {
                def_id: trait_decl_id,
                item_meta,
                src,
                is_unsafe,
                is_auto,
                impl_restriction: impl_restriction.clone(),
                implied_clauses,
                generics: self.into_generics(),
                consts: Default::default(),
                types: Default::default(),
                methods: Default::default(),
                vtable,
            });
        }

        let self_trait_ref = TraitRef::new(
            TraitRefKind::SelfId,
            self.translate_trait_predicate(span, &t.self_predicate(self.frontend_state()))?,
        );

        // Translate the associated items
        self.register_assoc_items(def.def_id(), trait_decl_id)?;
        let mut consts: IndexMap<AssocConstId, _> = IndexMap::new();
        let mut types: IndexMap<AssocTypeId, _> = IndexMap::new();
        let mut methods: IndexMap<TraitMethodId, _> = IndexMap::new();

        for item_def_id in t.items(self.frontend_state()) {
            // TODO: support methods and consts in mono mode. For now we only keep the synthetic
            // `drop_glue` method.
            if self.monomorphize()
                && item_def_id.as_derived() != Some(&front::DerivedItemKind::DropGlueMethodDef)
            {
                continue;
            }
            let item_span = self.def_span(item_def_id);
            let assoc_item_id = self.translate_assoc_item_id(trait_decl_id, item_def_id)?;
            let item_name = self
                .translated
                .assoc_item_name(trait_decl_id, assoc_item_id);

            // In --mono mode, we keep only non-polymorphic items; in not-mono mode, we use the
            // polymorphic item as usual.
            let item_def = self.poly_frontend_def(item_def_id)?;
            let has_default = item_def
                .as_associated_item()
                .unwrap()
                .has_default(self.frontend_state());
            let item_src = TransItemSource::polymorphic(item_def_id);
            let attr_info = self.translate_attr_info(&item_def);

            match item_def.kind() {
                front::FullDefKind::Fn(f) => {
                    let trait_method_id = *assoc_item_id.as_method().unwrap();
                    let method_name = self.translate_name(&item_src);
                    let method_opacity = self.opacity_for_name(&method_name);
                    let method_item_meta =
                        self.translate_item_meta(&item_def, &item_src, method_name, method_opacity);
                    let method_containment_id =
                        ContainmentNode::TraitMethod(trait_decl_id, trait_method_id);
                    // By default we only enqueue required methods (those that don't have a default
                    // impl). If the trait is transparent, we enqueue all its methods.
                    if self.options.translate_all_methods
                        || item_meta.opacity.is_transparent()
                        || !has_default
                    {
                        self.mark_method_as_used(trait_decl_id, trait_method_id);
                        self.record_containment(
                            ItemId::TraitDecl(trait_decl_id),
                            method_containment_id,
                        );
                    }
                    let default_fun_id = has_default.then(|| {
                        let fun_id = self.register_no_enqueue(item_span, &item_src);
                        // Register this method.
                        self.register_method_impl(trait_decl_id, trait_method_id, fun_id);
                        self.record_containment(method_containment_id, ItemId::Fun(fun_id));
                        fun_id
                    });

                    let binder_kind = BinderKind::TraitMethod(trait_decl_id, trait_method_id);
                    let mut method = self.translate_binder_for_def(
                        item_span,
                        binder_kind,
                        &item_def,
                        |bt_ctx| {
                            assert_eq!(bt_ctx.binding_levels.len(), 2);
                            let default = default_fun_id.map(|id| {
                                let fun_generics = bt_ctx
                                    .outermost_binder()
                                    .params
                                    .identity_args_at_depth(DeBruijnId::one())
                                    .concat(
                                        &bt_ctx
                                            .innermost_binder()
                                            .params
                                            .identity_args_at_depth(DeBruijnId::zero()),
                                    );
                                FunDeclRef {
                                    id,
                                    generics: Box::new(fun_generics),
                                }
                            });
                            // `skip_binder` is allowed because `translate_binder_for_def` puts the
                            // late bound params in scope.
                            let signature = if bt_ctx.monomorphize() {
                                // Can only reach here for the drop glue method.
                                // FIXME: put something real here
                                bt_ctx.drop_glue_method_sig(
                                    Ty::mk_unit(),
                                    Region::Var(DeBruijnVar::new_at_zero(RegionId::ZERO)),
                                )
                            } else {
                                bt_ctx
                                    .translate_fun_sig(span, f.sig().frontend_skip_binder_ref())?
                            };
                            Ok(TraitMethod {
                                name: item_name,
                                item_meta: method_item_meta,
                                signature,
                                default,
                            })
                        },
                    )?;
                    // In the frontend, associated items take an extra explicit `Self: Trait` clause, but we
                    // don't want that to be part of the method clauses. Hence we remove the first
                    // bound clause and replace its uses with references to the ambient `Self`
                    // clause available in trait declarations.
                    struct ReplaceSelfVisitor;
                    impl VarsVisitor for ReplaceSelfVisitor {
                        fn visit_clause_var(
                            &mut self,
                            v: ClauseDbVar,
                        ) -> Option<ClauseReplacement> {
                            if let DeBruijnVar::Bound(DeBruijnId::ZERO, clause_id) = v {
                                // Replace clause 0 and decrement the others.
                                Some(if let Some(new_id) = clause_id.index().checked_sub(1) {
                                    ClauseReplacement::Var(DeBruijnVar::Bound(
                                        DeBruijnId::ZERO,
                                        TraitClauseId::new(new_id),
                                    ))
                                } else {
                                    ClauseReplacement::Proof(RegionBinder::empty(
                                        TraitRefKind::SelfId,
                                    ))
                                })
                            } else {
                                None
                            }
                        }
                    }
                    method.params.visit_vars(&mut ReplaceSelfVisitor);
                    method.skip_binder.visit_vars(&mut ReplaceSelfVisitor);
                    method
                        .params
                        .trait_clauses
                        .remove_and_shift_ids(TraitClauseId::ZERO);
                    method.params.trait_clauses.iter_mut().for_each(|clause| {
                        clause.clause_id -= 1;
                    });

                    // We insert the `Binder<TraitMethod>` unconditionally here; we'll remove the
                    // ones that correspond to unused methods at the end of translation.
                    methods.set_slot_extend(trait_method_id, method);
                }
                front::FullDefKind::Const(c) => {
                    let assoc_const_id = *assoc_item_id.as_const().unwrap();
                    // The const is defined in a context that has an extra `Self: Trait` clause, so
                    // we translate it bound first.
                    let bound_assoc_const = self.translate_binder_for_def(
                        item_span,
                        BinderKind::Other,
                        &item_def,
                        |ctx| {
                            // Check if the constant has a value (i.e., a body).
                            let default = has_default.then(|| {
                                // The parameters of the constant are the same as those of the item that
                                // declares them.
                                let id = ctx.register_and_enqueue(item_span, item_src);
                                if item_meta.opacity.is_transparent() {
                                    ctx.record_containment(
                                        ItemId::TraitDecl(trait_decl_id),
                                        ItemId::Global(id),
                                    );
                                }
                                let generics = ctx
                                    .outermost_binder()
                                    .params
                                    .identity_args_at_depth(DeBruijnId::one())
                                    .concat(
                                        &ctx.innermost_binder()
                                            .params
                                            .identity_args_at_depth(DeBruijnId::zero()),
                                    );
                                GlobalDeclRef {
                                    id,
                                    generics: Box::new(generics),
                                }
                            });
                            let ty = ctx.translate_ty(item_span, c.ty())?;
                            Ok(TraitAssocConst {
                                name: item_name,
                                attr_info,
                                ty,
                                default,
                            })
                        },
                    )?;
                    let assoc_const = bound_assoc_const.apply(&{
                        let mut generics = GenericArgs::empty();
                        // Provide the `Self` clause.
                        generics
                            .trait_refs
                            .push(PolyTraitRef::empty(self_trait_ref.clone()));
                        generics
                    });
                    consts.set_slot_extend(assoc_const_id, assoc_const);
                }
                front::FullDefKind::AssocTy(assoc_ty_def) => {
                    let assoc_type_id = *assoc_item_id.as_type().unwrap();
                    let binder_kind = BinderKind::TraitType(trait_decl_id, assoc_type_id);
                    let assoc_ty =
                        self.translate_binder_for_def(item_span, binder_kind, &item_def, |ctx| {
                            // Also add the implied predicates.
                            let mut implied_clauses = Default::default();
                            ctx.translate_predicates(
                                assoc_ty_def.implied_predicates(),
                                PredicateOrigin::TraitItem(assoc_type_id),
                                Some(&mut implied_clauses),
                            )?;

                            let default = assoc_ty_def
                                .value(ctx.frontend_state())
                                .map(|(ty, trait_proofs)| -> Result<_, Error> {
                                    let ty = ctx.translate_ty(item_span, &ty)?;
                                    let trefs = ctx.translate_trait_proofs(span, &trait_proofs)?;
                                    Ok(TraitAssocTyImpl {
                                        value: ty,
                                        implied_trait_refs: trefs,
                                    })
                                })
                                .transpose()?;
                            Ok(TraitAssocTy {
                                name: item_name,
                                attr_info,
                                default,
                                implied_clauses,
                            })
                        })?;
                    types.set_slot_extend(assoc_type_id, assoc_ty);
                }
                _ => panic!("Unexpected definition for trait item: {item_def:?}"),
            }
        }

        Ok(TraitDecl {
            def_id: trait_decl_id,
            item_meta,
            src,
            is_unsafe,
            is_auto,
            impl_restriction,
            implied_clauses,
            generics: self.into_generics(),
            consts,
            types,
            methods,
            vtable,
        })
    }

    #[tracing::instrument(skip(self, item_meta, def))]
    pub fn translate_trait_impl(
        mut self,
        def_id: TraitImplId,
        item_meta: ItemMeta,
        def: &front::FullDef<'tcx>,
    ) -> Result<TraitImpl, Error> {
        let span = item_meta.span;

        let timpl = def.kind().as_trait_impl().unwrap();

        // Retrieve the information about the implemented trait.
        let trait_pred = timpl.trait_pred();
        let implemented_trait = self.translate_trait_ref(span, &trait_pred.trait_ref)?;
        // The trait refs which implement the parent clauses of the implemented trait decl.
        let implied_trait_refs = self.translate_trait_proofs(span, timpl.implied_trait_proofs())?;
        let trait_id = implemented_trait.id;
        let is_negative = !trait_pred.is_positive;
        let is_unsafe = timpl.is_unsafe(self.frontend_state());
        let src = match def.def_id().as_derived() {
            Some(front::DerivedItemKind::TraitAliasImpl) => TraitImplSource::TraitAlias,
            Some(_) => TraitImplSource::Builtin,
            None => TraitImplSource::Normal,
        };

        // Translate the bare minimum needed for names.
        if self.is_poly_in_mono(&self.item_src) || item_meta.opacity.is_invisible() {
            let msg = if self.is_poly_in_mono(&self.item_src) {
                "polymorphic impl in monomorphic mode".into()
            } else {
                "excluded impl".into()
            };
            return Ok(TraitImpl {
                def_id,
                item_meta,
                src,
                impl_trait: implemented_trait,
                is_negative,
                is_unsafe,
                generics: self.into_generics(),
                implied_trait_refs,
                consts: Default::default(),
                types: Default::default(),
                methods: Default::default(),
                vtable: VTableDecl::Unknown(msg),
            });
        }

        // A `TraitRef` that points to this impl with the correct generics.
        let self_predicate = TraitRef::new(
            TraitRefKind::TraitImpl(TraitImplRef {
                id: def_id,
                generics: Box::new(self.the_only_binder().params.identity_args()),
            }),
            implemented_trait.clone(),
        );

        let vtable = self.translate_trait_impl_vtable(span, &trait_pred.trait_ref, def.this())?;

        {
            // Debugging
            let ctx = self.into_fmt();
            let refs = implied_trait_refs
                .iter()
                .map(|c| c.with_ctx(&ctx))
                .format("\n");
            trace!(
                "Trait impl: {:?}\n- implied_trait_refs:\n{}",
                def.def_id(),
                refs
            );
        }

        let implemented_trait_def = self.poly_frontend_def(&trait_pred.trait_ref.def_id)?;

        // Gather the associated items
        let mut consts: IndexMap<AssocConstId, _> = IndexMap::new();
        let mut types: IndexMap<AssocTypeId, _> = IndexMap::new();
        let mut methods: IndexMap<TraitMethodId, _> = IndexMap::new();

        // In mono mode, we do not translate any associated items apart from the made-up
        // `Destruct::drop_glue` method.
        if self.monomorphize()
            && implemented_trait_def.lang_item(self.frontend_state()) != Some(sym::destruct)
        {
            return Ok(TraitImpl {
                def_id,
                item_meta,
                src,
                impl_trait: implemented_trait,
                is_negative,
                is_unsafe,
                generics: self.into_generics(),
                implied_trait_refs,
                consts,
                types,
                methods,
                vtable,
            });
        }

        for impl_item in timpl.items(self.frontend_state()) {
            let item_def_id = impl_item.def_id().unwrap_or(impl_item.decl_def_id());
            let item_span = self.def_span(item_def_id);
            let assoc_item_id = self.translate_assoc_item_id(trait_id, item_def_id)?;

            // In not-mono mode, we use the polymorphic item as usual.
            let item_src = TransItemSource::polymorphic(item_def_id);
            match item_def_id.kind {
                front::DefKind::Fn(front::FnKind::Assoc) => {
                    let trait_method_id = *assoc_item_id.as_method().unwrap();
                    let binder_kind = BinderKind::TraitMethod(trait_id, trait_method_id);
                    let bound_fn_ref = match &impl_item.value {
                        Some(value) => {
                            // By default we only enqueue required methods (those that don't have a default
                            // impl). If the impl is transparent, we enqueue all the implemented methods.
                            if item_meta.opacity.is_transparent() {
                                self.mark_method_as_used(trait_id, trait_method_id);
                            }
                            self.translate_trait_item_binder(
                                item_span,
                                binder_kind,
                                value,
                                PredicateOrigin::WhereClauseOnFn,
                                |ctx, value| {
                                    let bound_fn_ptr = ctx.translate_bound_fn_ptr_no_enqueue(
                                        item_span,
                                        &value.item,
                                    )?;
                                    // FIXME(#513): the regions may not match.
                                    let late_bound_regions: RegionArgs = ctx
                                        .innermost_binder()
                                        .bound_region_vars
                                        .iter()
                                        .map(|rid| Region::Var(DeBruijnVar::new_at_zero(*rid)))
                                        .collect();
                                    let fn_ptr = bound_fn_ptr.apply(late_bound_regions);
                                    Ok(FunDeclRef {
                                        id: *fn_ptr.kind.as_fun().unwrap(),
                                        generics: fn_ptr.generics,
                                    })
                                },
                            )?
                        }
                        // We fill that in later, in `fill_default_trait_items`.
                        None => continue,
                    };

                    // Register this method.
                    self.register_method_impl(
                        trait_id,
                        trait_method_id,
                        bound_fn_ref.skip_binder.id,
                    );
                    if item_meta.opacity.is_transparent() && impl_item.value.is_some() {
                        self.record_containment(
                            ItemId::TraitImpl(def_id),
                            ItemId::Fun(bound_fn_ref.skip_binder.id),
                        );
                    }

                    // We insert the `Binder<FunDeclRef>` unconditionally here; we'll remove the
                    // ones that correspond to unused methods at the end of translation.
                    methods.set_slot_extend(trait_method_id, bound_fn_ref);
                }
                front::DefKind::Const(front::ConstKind::Assoc) => {
                    let assoc_const_id = *assoc_item_id.as_const().unwrap();
                    let id = self.register_and_enqueue(item_span, item_src);
                    if item_meta.opacity.is_transparent() && impl_item.value.is_some() {
                        self.record_containment(ItemId::TraitImpl(def_id), ItemId::Global(id));
                    }
                    // The parameters of the constant are the same as those of the item that
                    // declares them.
                    let generics = match &impl_item.value {
                        Some(_) => self.the_only_binder().params.identity_args(),
                        None => {
                            let mut generics = implemented_trait.generics.as_ref().clone();
                            // For default consts, we add an extra `Self` predicate.
                            generics
                                .trait_refs
                                .push(PolyTraitRef::empty(self_predicate.clone()));
                            generics
                        }
                    };
                    let gref = GlobalDeclRef {
                        id,
                        generics: Box::new(generics),
                    };
                    consts.set_slot_extend(assoc_const_id, gref);
                }
                front::DefKind::Ty(front::TyDefKind::Assoc) => {
                    let assoc_type_id = *assoc_item_id.as_type().unwrap();
                    let binder_kind = BinderKind::TraitType(trait_id, assoc_type_id);
                    let assoc_ty = match &impl_item.value {
                        Some(impl_value) => self.translate_trait_item_binder(
                            item_span,
                            binder_kind,
                            impl_value,
                            PredicateOrigin::WhereClauseOnType,
                            |ctx, impl_value| {
                                let ty = ctx.translate_ty(
                                    item_span,
                                    impl_value.assoc_ty_value.as_ref().unwrap(),
                                )?;
                                let implied_trait_refs = ctx.translate_trait_proofs(
                                    item_span,
                                    &impl_value.implied_trait_proofs,
                                )?;
                                Ok(TraitAssocTyImpl {
                                    value: ty,
                                    implied_trait_refs,
                                })
                            },
                        )?,
                        // We fill that in later, in `fill_default_trait_items`.
                        None => continue,
                    };

                    types.set_slot_extend(assoc_type_id, assoc_ty);
                }
                _ => panic!("Unexpected definition for trait item: {item_def_id:?}"),
            }
        }

        Ok(TraitImpl {
            def_id,
            item_meta,
            src,
            impl_trait: implemented_trait,
            is_negative,
            is_unsafe,
            generics: self.into_generics(),
            implied_trait_refs,
            consts,
            types,
            methods,
            vtable,
        })
    }
}
