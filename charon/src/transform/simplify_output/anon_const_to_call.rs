use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::transform::CowBox;
use crate::transform::{TransformCtx, ctx::UllbcPass};
use crate::ullbc_ast::*;

pub struct Transform {
    anon_consts: HashMap<GlobalDeclId, FunDeclId>,
}

/// These globals and their initializers must remain available: a constant repeat cannot use a
/// runtime call to evaluate its elements, as the element type may not be `Copy`/`Clone`.
pub(super) fn globals_in_constant_repeats(krate: &TranslatedCrate) -> HashSet<GlobalDeclId> {
    #[derive(Visitor)]
    struct RepeatedGlobals(HashSet<GlobalDeclId>);
    impl VisitAst for RepeatedGlobals {
        fn visit_with_cached_type_info<T: AstVisitable + HashConsable>(
            &mut self,
            value: &HashConsed<WithCachedTypeInfo<T>>,
        ) -> ControlFlow<Self::Break> {
            if value.type_info().mentions_constant_repeat() {
                self.visit_inner(value)
            } else {
                ControlFlow::Continue(())
            }
        }
        fn enter_constant_expr_kind(&mut self, kind: &ConstantExprKind) {
            if let ConstantExprKind::Repeat { .. } = kind {
                kind.dyn_visit(|gref: &GlobalDeclRef| {
                    self.0.insert(gref.id);
                });
            }
        }
    }
    RepeatedGlobals(HashSet::default())
        .visit_by_val_infallible(krate)
        .0
}

impl Transform {
    pub fn new(ctx: &mut TransformCtx) -> CowBox<dyn UllbcPass> {
        // Map each anon const id to its initializer.
        let anon_consts = ctx
            .translated
            .global_decls
            .iter()
            .filter(|gdecl| matches!(gdecl.global_kind, GlobalKind::AnonConst))
            .filter_map(|gdecl| Some((gdecl.def_id, gdecl.init_fun_id()?)))
            .collect();
        CowBox::Owned(Box::new(Transform { anon_consts }))
    }
}
impl UllbcPass for Transform {
    fn should_run(&self, options: &crate::options::TranslateOptions) -> bool {
        options.inline_anon_consts && !self.anon_consts.is_empty()
    }
    fn transform_body(&self, _ctx: &mut TransformCtx, body: &mut ullbc_ast::ExprBody) {
        for block_id in body.body.indices() {
            let Some(block) = body.body.get_mut(block_id) else {
                continue;
            };
            let mut new_calls: Vec<(Place, Call)> = vec![];
            block.dyn_visit_in_body_mut(|op: &mut Operand| {
                if let Operand::Const(c) = op
                    && let ConstantExprKind::Global(gref) = c.kind()
                    && let Some(initializer) = self.anon_consts.get(&gref.id)
                {
                    let return_place = body.locals.new_var(None, c.ty().clone());
                    new_calls.push((
                        return_place.clone(),
                        Call {
                            func: FnOperand::Regular(FnPtr::new(
                                FnPtrKind::Fun(*initializer),
                                gref.generics.clone(),
                            )),
                            args: vec![],
                            safety: CallSafety::Inherit,
                        },
                    ));
                    *op = Operand::Move(return_place);
                }
            });
            if !new_calls.is_empty() {
                let kind = body.body[block_id].kind;
                // Move the current block out of the way.
                let block = body.body[block_id].take();
                let mut next_block = body.body.push(block);
                // Each new block jumps to the previous one after completion
                for (dest, call) in new_calls {
                    // Const eval mustn't unwind into runtime.
                    let unwind = body
                        .body
                        .push(BlockData::new_unreachable(kind.further_unwind_kind()));
                    next_block = body.body.push(BlockData {
                        statements: vec![Statement::new(
                            Span::dummy(),
                            StatementKind::StorageLive(dest.as_local().unwrap()),
                        )],
                        terminator: Terminator::new(
                            Span::dummy(),
                            TerminatorKind::Call {
                                call,
                                dest,
                                target: next_block,
                                on_unwind: unwind,
                            },
                        ),
                        kind,
                    });
                }
                // Instead of the current block, start evaluating the new bodies.
                body.body[block_id] = BlockData::new_goto(Span::dummy(), next_block, kind);
            }
        }
    }
    fn finalize(&self, ctx: &mut TransformCtx) {
        let repeated_globals = globals_in_constant_repeats(&ctx.translated);
        for gid in self.anon_consts.keys() {
            if !repeated_globals.contains(gid) {
                let reason = NotTranslatedReason::Removed(RemovedCause::ReplacedByInitializer);
                ctx.translated.global_decls.remove(*gid, reason);
            }
        }
    }
}
