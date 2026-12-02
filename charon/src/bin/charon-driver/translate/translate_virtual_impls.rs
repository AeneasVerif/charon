//! Virtual impls are trait impls that rustc considers to exist but which don't have a `DefId`. We generate
//! a `TraitImpl` and method ourselves, as if they had been normal source-code impls.
use super::translate_ctx::*;
use crate::frontend as front;
use charon_lib::ast::*;

impl<'tcx> ItemTransCtx<'tcx, '_> {
    #[tracing::instrument(skip(self, item_meta, def))]
    pub fn translate_virtual_impl(
        mut self,
        impl_id: TraitImplId,
        item_meta: ItemMeta,
        def: &front::FullDef<'tcx>,
    ) -> Result<TraitImpl, Error> {
        let span = item_meta.span;
        let vimpl = def.virtual_impl(self.frontend_state(), front::VirtualTrait::Destruct);
        let mut timpl = self.translate_virtual_trait_impl(impl_id, item_meta, def.this(), vimpl)?;

        // Add the drop glue method, with a lifetime parameter for the borrow of `self`.
        let trait_id = timpl.impl_trait.id;
        let method_id =
            self.translate_drop_glue_method_id(&vimpl.trait_pred.trait_ref.def_id, trait_id)?;
        let method_binder = {
            let s = self.frontend_state_with_id();
            let method_item = def
                .this()
                .derived_base(s)
                .make_derived(s, front::DerivedItemKind::DropGlueMethodImpl);
            let fun_id = self.register_item(span, &method_item);
            let method_params = Self::self_borrow_params();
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
}
