use itertools::Itertools;
use rustc_hash::FxHashSet as HashSet;

use crate::{ast::*, name_matcher::NamePattern};

use crate::transform::{TransformCtx, ctx::TransformPass};

struct RemoveLastParam {
    types: HashSet<TypeDeclId>,
}
type RemoveLastParamVisitor = MemoizedVisitor<RemoveLastParam, ()>;

impl VisitAstMut for RemoveLastParamVisitor {
    fn visit_with_cached_type_info<T: AstVisitable + HashConsable>(
        &mut self,
        x: &mut HashConsed<WithCachedTypeInfo<T>>,
    ) -> ControlFlow<Self::Break> {
        self.visit_memoized(x)
    }

    fn enter_type_decl_ref(&mut self, x: &mut TypeDeclRef) {
        if self.types.contains(&x.id) {
            // Remove the last param.
            x.generics.types.pop();
        }
    }
}

pub struct Transform;
impl TransformPass for Transform {
    fn transform_ctx(&self, ctx: &mut TransformCtx) {
        if !ctx.options.hide_allocator {
            return;
        }
        let types = &[
            "alloc::boxed::Box",
            "alloc::vec::Vec",
            "alloc::rcs::rc::Rc",
            "alloc::rcs::arc::Arc",
        ];

        let types: Vec<NamePattern> = types
            .iter()
            .map(|s| NamePattern::parse(s).unwrap())
            .collect_vec();
        let types: HashSet<TypeDeclId> = ctx
            .translated
            .type_decls
            .iter_names()
            .filter(|(_, name)| types.iter().any(|p| p.matches(&ctx.translated, name)))
            .map(|(id, _)| id)
            .collect();

        for &id in &types {
            if let Some(tdecl) = ctx.translated.type_decls.get_mut(id) {
                if tdecl.generics.types.is_empty() {
                    // We monomorpohized this type.
                    tdecl.item_meta.name.with_last_mut(|mono| {
                        mono.as_monomorphized_mut().unwrap().types.pop().unwrap()
                    });
                } else {
                    struct SubstWithErrorVisitor(TypeVarId);
                    impl VarsVisitor for SubstWithErrorVisitor {
                        fn visit_type_var(&mut self, v: TypeDbVar) -> Option<Ty> {
                            if let DeBruijnVar::Bound(DeBruijnId::ZERO, var_id) = v
                                && var_id == self.0
                            {
                                Some(
                                    TyKind::Error("removed allocator parameter".to_owned())
                                        .into_ty(),
                                )
                            } else {
                                None
                            }
                        }
                    }
                    let tvar = tdecl.generics.types.pop().unwrap();
                    tdecl.visit_vars(&mut SubstWithErrorVisitor(tvar.index));
                }
            }
        }

        let _ = ctx.translated.drive_mut(&mut RemoveLastParamVisitor::new(
            RemoveLastParam { types },
            (),
        ));
    }
}
