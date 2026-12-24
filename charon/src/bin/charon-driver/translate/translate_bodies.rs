//! Translate functions from the rust compiler MIR to our internal representation.
//! Our internal representation is very close to MIR, but is more convenient for
//! us to handle, and easier to maintain - rustc's representation can evolve
//! independently.

use itertools::Itertools;
use rustc_attr_ir::LangItem;
use std::borrow::Cow;
use std::collections::VecDeque;
use std::mem;
use std::ops::Deref;
use std::ops::DerefMut;
use std::panic;
use std::rc::Rc;

use crate::frontend as front;
use crate::frontend::SInto;
use rustc_middle::mir;
use rustc_middle::ty;
use rustc_span::{Symbol, kw, sym};

use super::translate_ctx::*;
use super::user_type_annotations::UserTypeAnnotations;
use charon_lib::formatter::{FmtCtx, IntoFormatter, compute_local_names};
use charon_lib::name_matcher::NamePattern;
use charon_lib::options::TranslateOptions;
use charon_lib::pretty::Pretty;
use charon_lib::transform::ctx::BodyTransformCtx;
use charon_lib::ullbc_ast::*;

/// A translation context for function bodies.
pub(crate) struct BodyTransCtx<'tcx, 'tctx, 'ictx> {
    /// The translation context for the item.
    pub i_ctx: &'ictx mut ItemTransCtx<'tcx, 'tctx>,
    /// The MIR body being translated.
    pub mir_body: &'ictx mir::Body<'tcx>,
    /// List of body locals.
    pub local_decls: &'ictx rustc_index::IndexVec<mir::Local, mir::LocalDecl<'tcx>>,
    /// Types supplied explicitly by the user.
    pub user_type_annotations: UserTypeAnnotations,

    /// What kind of drops we get in this body.
    pub drop_kind: DropKind,
    /// The (regular) variables in the current function body.
    pub locals: Locals,
    /// The map from rust variable indices to translated variables indices.
    pub locals_map: rustc_index::IndexVec<mir::Local, LocalId>,
    /// The caller location argument, if this is a `#[track_caller]` function.
    pub caller_location: Option<Place>,
    /// The translated blocks.
    pub blocks: IndexMap<BlockId, BlockData>,
    /// The map from rust blocks to translated blocks.
    /// Note that when translating terminators like DropAndReplace, we might have
    /// to introduce new blocks which don't appear in the original MIR.
    pub blocks_map: rustc_index::IndexVec<mir::BasicBlock, Option<BlockId>>,
    /// We register the blocks to translate in a stack, so as to avoid
    /// writing the translation functions as recursive functions. We do
    /// so because we had stack overflows in the past.
    pub blocks_stack: VecDeque<mir::BasicBlock>,
}

impl<'tcx, 'tctx, 'ictx> BodyTransCtx<'tcx, 'tctx, 'ictx> {
    pub(crate) fn new(
        i_ctx: &'ictx mut ItemTransCtx<'tcx, 'tctx>,
        body: &'ictx Rc<mir::Body<'tcx>>,
        drop_kind: DropKind,
    ) -> Result<Self, Error> {
        i_ctx.lifetime_freshener = (!i_ctx.options.erase_body_lifetimes).then(IndexMap::new);
        let user_type_annotations = UserTypeAnnotations::new(i_ctx, body)?;

        // Translate the local variables.
        let mut locals = Locals {
            arg_count: body.arg_count,
            ..Default::default()
        };
        let mut locals_map = rustc_index::IndexVec::with_capacity(body.local_decls.len());
        let mut names = front::local_names(body);
        let mut caller_location = None;

        // Translate the parameters
        for (index, var) in body.local_decls.iter_enumerated() {
            let name = names[index].take();

            // Translate the type
            let span = i_ctx.translate_span(&var.source_info.span);
            let (ty, borrowck_constraints) = user_type_annotations.translate_local_ty(
                i_ctx,
                span,
                locals.locals.next_idx(),
                var,
            )?;

            // Add the variable to the environment
            let local_id = locals.locals.push_with(|index| Local {
                index,
                name,
                span,
                ty,
                mutable: var.mutability.is_mut(),
                borrowck_constraints,
                drop_flag_for: None,
            });
            locals_map.push(local_id);

            // Sneak in the `caller_location` argument, after all explicit arguments, if needed.
            if index.as_usize() == body.arg_count
                && i_ctx.requires_caller_location(i_ctx.item_src.def_id())
            {
                let span = i_ctx.translate_span(&body.span);
                let ty = i_ctx.translate_rustc_ty(span, &i_ctx.tcx.caller_location_ty())?;
                locals.arg_count += 1;
                caller_location = Some(locals.new_var(Some("caller_location".to_string()), ty));
            }
        }

        Ok(BodyTransCtx {
            i_ctx,
            mir_body: body,
            local_decls: &body.local_decls,
            user_type_annotations,
            drop_kind,
            locals,
            locals_map,
            caller_location,
            blocks: Default::default(),
            blocks_map: rustc_index::IndexVec::from_elem_n(None, body.basic_blocks.len()),
            blocks_stack: Default::default(),
        })
    }
}

impl<'tcx, 'tctx, 'ictx> Deref for BodyTransCtx<'tcx, 'tctx, 'ictx> {
    type Target = ItemTransCtx<'tcx, 'tctx>;
    fn deref(&self) -> &Self::Target {
        self.i_ctx
    }
}
impl<'tcx, 'tctx, 'ictx> DerefMut for BodyTransCtx<'tcx, 'tctx, 'ictx> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.i_ctx
    }
}

/// A translation context for function blocks.
pub(crate) struct BlockTransCtx<'tcx, 'tctx, 'ictx, 'bctx> {
    /// The translation context for the item.
    pub b_ctx: &'bctx mut BodyTransCtx<'tcx, 'tctx, 'ictx>,
    /// Block onto which we're adding statements.
    pub current_block: BlockId,
    /// The kind of the current block.
    pub kind: UnwindKind,
    /// Span of the statement or terminator currently being translated.
    pub span: Span,
    /// List of currently translated statements
    pub statements: Vec<Statement>,
}

impl<'tcx, 'tctx, 'ictx, 'bctx> BlockTransCtx<'tcx, 'tctx, 'ictx, 'bctx> {
    pub(crate) fn new(
        b_ctx: &'bctx mut BodyTransCtx<'tcx, 'tctx, 'ictx>,
        current_block: BlockId,
        kind: UnwindKind,
    ) -> Self {
        BlockTransCtx {
            b_ctx,
            current_block,
            kind,
            span: Span::dummy(),
            statements: Vec::new(),
        }
    }

    fn finish_current_block(self, terminator: Terminator) {
        let block = BlockData {
            statements: self.statements,
            terminator,
            kind: self.kind,
        };
        self.b_ctx.blocks.set_slot(self.current_block, block);
    }

    /// Used for non-diverging intrinsics.
    fn push_nounwind_call(&mut self, span: Span, dest: Place, call: Call) {
        let target = self.blocks.reserve_slot();
        let unwind_kind = self.kind.further_unwind_kind();
        let on_unwind = self
            .blocks
            .push(Terminator::new(span, TerminatorKind::UndefinedBehavior).into_block(unwind_kind));
        let block = BlockData {
            statements: mem::take(&mut self.statements),
            terminator: Terminator::new(
                span,
                TerminatorKind::Call {
                    call,
                    dest,
                    target,
                    on_unwind,
                },
            ),
            kind: self.kind,
        };
        let current_block = mem::replace(&mut self.current_block, target);
        self.blocks.set_slot(current_block, block);
    }
}

impl<'tcx, 'tctx, 'ictx, 'bctx> Deref for BlockTransCtx<'tcx, 'tctx, 'ictx, 'bctx> {
    type Target = BodyTransCtx<'tcx, 'tctx, 'ictx>;
    fn deref(&self) -> &Self::Target {
        self.b_ctx
    }
}
impl<'tcx, 'tctx, 'ictx, 'bctx> DerefMut for BlockTransCtx<'tcx, 'tctx, 'ictx, 'bctx> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.b_ctx
    }
}

impl<'tcx> TranslateCtx<'tcx> {
    pub fn translate_variant_id(&self, id: front::VariantIdx) -> VariantId {
        VariantId::new(id.as_usize())
    }

    pub fn translate_field_id(&self, id: front::FieldIdx) -> FieldId {
        FieldId::new(id.index())
    }

    pub fn translate_metadata_path(&self, path: &[front::FieldIdx]) -> MetadataPath {
        path.iter().map(|id| self.translate_field_id(*id)).collect()
    }

    fn translate_borrow_kind(
        &self,
        span: Span,
        borrow_kind: mir::BorrowKind,
    ) -> Result<BorrowKind, Error> {
        Ok(match borrow_kind {
            mir::BorrowKind::Shared => BorrowKind::Shared,
            mir::BorrowKind::Mut { kind } => match kind {
                mir::MutBorrowKind::Default => BorrowKind::Mut,
                mir::MutBorrowKind::TwoPhaseBorrow => BorrowKind::TwoPhaseMut,
                mir::MutBorrowKind::ClosureCapture => BorrowKind::UniqueImmutable,
            },
            mir::BorrowKind::Fake(mir::FakeBorrowKind::Shallow) => BorrowKind::Shallow,
            // This one is used only in deref patterns.
            mir::BorrowKind::Fake(mir::FakeBorrowKind::Deep) => {
                raise_error!(self, span, "deref patterns are not supported")
            }
        })
    }
}

impl<'tcx> ItemTransCtx<'tcx, '_> {
    /// Translate the names of the arguments of this function, if they are available.
    pub fn translate_argument_names(
        &mut self,
        def: &front::FullDef<'tcx>,
        n_args: usize,
    ) -> Vec<Option<String>> {
        let Some(def_id) = def.def_id().as_real_def_id() else {
            return vec![None; n_args];
        };
        (self.tcx.fn_arg_idents(def_id).iter())
            .map(|ident| Some(ident.filter(|i| i.name != kw::Underscore)?.to_string()))
            .collect()
    }

    /// Translate the MIR body of this definition if it has one. Catches any error and returns
    /// `Body::Error` instead
    pub fn translate_def_body(&mut self, span: Span, def: &front::FullDef<'tcx>) -> Body {
        match self.translate_def_body_inner(span, def) {
            Ok(body) => body,
            Err(e) => Body::Error(e),
        }
    }

    fn translate_def_body_inner(
        &mut self,
        span: Span,
        def: &front::FullDef<'tcx>,
    ) -> Result<Body, Error> {
        // Retrieve the body
        if let Some(body) = self.get_mir(&def.this().derived_base(self.frontend_state()), span)? {
            Ok(self.translate_body(span, body, &def.source_text(self.frontend_state())))
        } else if let Some(value) =
            def.evaluate(self.frontend_state_with_id(), front::ReadMode::Structured)
        {
            // For globals without MIR, generate a body by evaluating the global. This is how we
            // get the value of statics (which have no cross-crate MIR at all) and of "trivial"
            // consts (whose value rustc stores directly instead of encoding MIR for it).
            let c = self.translate_constant_expr(span, &value)?;
            let mut bb = BodyBuilder::new(span, 0);
            let ret = bb.new_var(None, c.ty().clone());
            bb.push_statement(StatementKind::Assign(
                ret,
                Rvalue::Use(Operand::Const(c), WithRetag::No),
            ));
            Ok(Body::Unstructured(bb.build()))
        } else {
            Ok(Body::Missing)
        }
    }

    /// Translate a function body. Catches errors and returns `Body::Error` instead.
    /// That's the entrypoint of this module.
    pub fn translate_body(
        &mut self,
        span: Span,
        body: mir::Body<'tcx>,
        source_text: &Option<String>,
    ) -> Body {
        let _guard = charon_lib::timing::scope("translate-body");
        let drop_kind = match body.phase {
            mir::MirPhase::Built | mir::MirPhase::Analysis(..) => DropKind::Conditional,
            mir::MirPhase::Runtime(..) => DropKind::Precise,
        };
        let mut ctx = panic::AssertUnwindSafe(&mut *self);
        let body = panic::AssertUnwindSafe(body);
        // Stopgap measure because there are still many panics in charon and the frontend.
        let res = panic::catch_unwind(move || {
            let body = Rc::new({ body }.0);
            let ctx = BodyTransCtx::new(*ctx, &body, drop_kind)?;
            ctx.translate_body(&body, source_text)
        });
        match res {
            Ok(Ok(body)) => body,
            // Translation error
            Ok(Err(e)) => Body::Error(e),
            // Panic
            Err(_) => {
                let e = register_error!(self, span, "Thread panicked when extracting body.");
                Body::Error(e)
            }
        }
    }

    pub(crate) fn translate_unsizing_metadata(
        &mut self,
        span: Span,
        meta: &front::UnsizingMetadata<'tcx>,
    ) -> Result<UnsizingMetadata, Error> {
        Ok(match meta {
            front::UnsizingMetadata::Length(len) => {
                let len = self.translate_constant_expr(span, len)?;
                UnsizingMetadata::Length(len)
            }
            front::UnsizingMetadata::DirectVTable(trait_proof) => {
                let tref = self.translate_trait_proof(span, trait_proof)?;
                let vtable = self.translate_vtable_instance_const(span, trait_proof)?;
                UnsizingMetadata::VTable(Box::new(tref), vtable)
            }
            front::UnsizingMetadata::NestedVTable(dyn_trait_proof) => {
                // This binds a fake `T: SrcTrait` variable.
                let binder =
                    self.translate_dyn_binder(span, dyn_trait_proof, |ctx, _, trait_proof| {
                        ctx.translate_trait_proof(span, trait_proof)
                    })?;

                // Compute the supertrait path from the source tref to the target
                // tref.
                let target_proof = binder.skip_binder.clone().erase();
                let mut target_tref = &target_proof;
                let mut clause_path: Vec<(TraitDeclId, TraitClauseId)> = vec![];
                while let TraitRefKind::ParentClause(tref, id, _) = &target_tref.kind {
                    clause_path.push((tref.trait_id(), *id));
                    target_tref = tref;
                }

                let mut field_path = thin_vec::ThinVec::new();
                for &(trait_id, clause_id) in clause_path.iter().rev() {
                    if let Ok(ItemRef::TraitDecl(tdecl)) = self.get_or_translate(trait_id.into())
                        && let vtable_decl_id = tdecl.vtable.as_ref().unwrap().id
                        && let Ok(ItemRef::Type(vtable_decl)) =
                            self.get_or_translate(vtable_decl_id.into())
                    {
                        let TypeSource::VTable { supertrait_map, .. } = &vtable_decl.src else {
                            unreachable!()
                        };
                        field_path.push(supertrait_map[clause_id].unwrap());
                    } else {
                        break;
                    }
                }

                assert_eq!(field_path.len(), clause_path.len());
                UnsizingMetadata::VTableUpcast(field_path)
            }
            front::UnsizingMetadata::UnsizeClause(trait_proof) => UnsizingMetadata::UnsizeClause(
                self.translate_trait_proof(span, trait_proof)?.erase(),
            ),
            front::UnsizingMetadata::CoerceUnsizedClause(trait_proof) => {
                UnsizingMetadata::CoerceUnsizedClause(
                    self.translate_trait_proof(span, trait_proof)?.erase(),
                )
            }
        })
    }

    /// Translates the `&'static Location<'static>` constant that describes `location_span`.
    pub(crate) fn translate_caller_location_const(
        &mut self,
        span: Span,
        location_span: rustc_span::Span,
    ) -> Result<ConstantExpr, Error> {
        let tcx = self.tcx;
        // The accurate thing would be to call `tcx.span_as_caller_location`, but we go through
        // our own span machinery for things to be consistent (namely, file names).
        let loc_span = location_span
            .ctxt()
            .outer_expn()
            .expansion_cause()
            .unwrap_or(location_span);
        let caller = tcx.sess.source_map().lookup_char_pos(loc_span.lo());
        let file = self.translate_filename(caller.file.name.clone());
        // Do we want something like `ConstOperand::CallerLocation(Span)`? It would avoid leaking
        // `Span` details, but it's quite delicate as it needs an allocation and NUL-terminating
        // the filename...
        // Adding a spec fallback body to `intrinsics::caller_location`, with fake arguments,
        // wouldn't be semantically equivalent as the  caller location is in read-only memory, which
        // we can't emulate in a shim.
        let location = tcx.const_caller_location(
            Symbol::intern(&file.to_string()),
            caller.line as u32,
            caller.col_display as u32 + 1,
        );
        let constant = mir::ConstOperand {
            span: location_span,
            user_ty: None,
            const_: mir::Const::Val(location, tcx.caller_location_ty()),
        };
        let constant = self.catch_sinto(span, &constant)?;
        let front::ConstOperandKind::Value(constant) = &constant.kind else {
            unreachable!()
        };
        self.translate_constant_expr(span, constant)
    }

    /// Generate a fake function body for ADT constructors.
    pub(crate) fn build_ctor_body(
        &mut self,
        span: Span,
        def: &front::FullDef<'tcx>,
    ) -> Result<Body, Error> {
        let s = self.frontend_state_with_id();
        let variant_item = def.this().typing_parent(s).unwrap();
        let adt_item = variant_item.typing_parent(s).unwrap();

        let variant_def = self.frontend_def(&variant_item)?;
        let variant = variant_def.kind().as_variant().unwrap();

        let tref = self.translate_type_decl_ref(span, &adt_item)?;
        let output_ty = TyKind::Adt(tref.clone()).into_ty();

        let mut builder = BodyBuilder::new(span, variant.fields().len());
        let return_place = builder.new_var(None, output_ty);
        let args: Vec<_> = variant
            .fields()
            .iter()
            .map(|field_item| -> Result<Operand, Error> {
                let field_def = self.frontend_def(field_item)?;
                let field = field_def.kind().as_field().unwrap();
                let ty = self.translate_ty(span, field.ty())?;
                let place = builder.new_var(None, ty);
                Ok(Operand::Move(place))
            })
            .try_collect()?;
        let variant = match adt_item.def_id.kind {
            front::DefKind::Adt(front::AdtKind::Enum) => {
                Some(self.translate_variant_id(variant.variant_idx()))
            }
            front::DefKind::Adt(front::AdtKind::Struct) => None,
            _ => unreachable!(),
        };
        builder.push_statement(StatementKind::Assign(
            return_place,
            Rvalue::Aggregate(AggregateKind::Adt(tref, variant, None), args),
        ));
        Ok(Body::Unstructured(builder.build()))
    }

    /// FIXME(#865): Generate a function body for the `box_assume_init_into_vec_unsafe` function,
    /// because the MIR we get for it is too optimized to be usable.
    pub(crate) fn build_box_assume_init_into_vec_unsafe(
        &mut self,
        span: Span,
        def: &front::FullDef<'tcx>,
    ) -> Result<Body, Error> {
        // pub fn box_assume_init_into_vec_unsafe<T, const N: usize>(
        //     b: Box<MaybeUninit<[T; N]>>,
        // ) -> Vec<T> {
        //     let x: Box<[T; N]> = unsafe { Box::assume_init(b) };
        //     let y = x as Box<[T]>;
        //     core::slice::into_vec(y)
        // }
        let tcx = self.tcx;
        let f = def.kind().as_fn().unwrap();
        let frontend_sig = f.sig().frontend_skip_binder_ref();
        let sig = self.translate_fun_sig(span, frontend_sig)?;

        // Get the `[T; N]` and `A` parameters.
        let (array_rust_ty, alloc_rust_ty) = {
            let input_box_rust_args = {
                let front::TyKind::Adt(input_box) = frontend_sig.inputs[0].kind() else {
                    raise_error!(
                        self,
                        span,
                        "expected a boxed input in the frontend signature"
                    );
                };
                input_box.item.rustc_args(self.frontend_state_with_id())
            };
            let maybe_uninit_array_rust_ty = input_box_rust_args[0].as_type().unwrap();
            let alloc_rust_ty = input_box_rust_args[1].as_type().unwrap();
            let ty::Adt(_, maybe_uninit_rust_args) = maybe_uninit_array_rust_ty.kind() else {
                raise_error!(
                    self,
                    span,
                    "expected `MaybeUninit<[T; N]>` in the frontend signature"
                );
            };
            let Some(array_rust_ty) = maybe_uninit_rust_args[0].as_type() else {
                raise_error!(
                    self,
                    span,
                    "expected the first `MaybeUninit` parameter to be a type"
                );
            };
            (array_rust_ty, alloc_rust_ty)
        };
        // `T`
        let elem_rust_ty = array_rust_ty.builtin_index().unwrap();
        // `[T]`
        let slice_rust_ty = ty::Ty::new_slice(tcx, elem_rust_ty);
        // `Box<[T; N]>`
        let box_array_rust_ty = ty::Ty::new_box(tcx, array_rust_ty);
        let box_array_ty = self.translate_rustc_ty(span, &box_array_rust_ty)?;
        // `Box<[T]>`
        let box_slice_rust_ty = ty::Ty::new_box(tcx, slice_rust_ty);
        let box_slice_ty = self.translate_rustc_ty(span, &box_slice_rust_ty)?;

        if !self.monomorphize() {
            // Make `Box::new` and `Box::write` available to a later construction pass.
            let path = NamePattern::parse(names::BOX_NEW).unwrap();
            let box_new_def_id = self.resolve_single_path(span, &path)?;
            let box_new_args = tcx.mk_args(&[array_rust_ty.into()]);
            let box_new_item = front::ItemRef::translate(
                self.frontend_state_with_id(),
                box_new_def_id,
                box_new_args,
            );
            let _ = self.translate_fn_ptr(span, &box_new_item)?;

            let path = NamePattern::parse(names::BOX_WRITE).unwrap();
            let box_write_def_id = self.resolve_single_path(span, &path)?;
            let box_write_args = tcx.mk_args(&[array_rust_ty.into(), alloc_rust_ty.into()]);
            let box_write_item = front::ItemRef::translate(
                self.frontend_state_with_id(),
                box_write_def_id,
                box_write_args,
            );
            let _ = self.translate_fn_ptr(span, &box_write_item)?;
        }

        let body = {
            let mut builder = BodyBuilder::new(span, sig.inputs.len());
            let return_place = builder.new_var(Some("ret".to_string()), sig.output.clone());
            let input = builder.new_var(Some("b".to_string()), sig.inputs[0].clone());
            let initialized_box = builder.new_var(Some("x".to_string()), box_array_ty.clone());
            let box_slice = builder.new_var(Some("y".to_string()), box_slice_ty.clone());

            let call = {
                let assume_init_fn = {
                    let path = NamePattern::parse("alloc::boxed::Box::assume_init").unwrap();
                    let assume_init_def_id = self
                        .resolve_path(span, &path, true)?
                        .into_iter()
                        // There's `assume_init` on `Box<MU<T>>` and `Box<[MU<T>]>`, we want the former.
                        .filter(|&def_id| {
                            let sig = self.tcx.fn_sig(def_id);
                            !sig.skip_binder().inputs().skip_binder()[0]
                                .expect_boxed_ty()
                                .is_slice()
                        })
                        .exactly_one()
                        .unwrap();
                    let assume_init_args =
                        tcx.mk_args(&[array_rust_ty.into(), alloc_rust_ty.into()]);
                    let assume_init_item = front::ItemRef::translate(
                        self.frontend_state_with_id(),
                        assume_init_def_id,
                        assume_init_args,
                    );
                    self.translate_fn_ptr(span, &assume_init_item)?
                };
                Call {
                    func: FnOperand::Regular(assume_init_fn),
                    args: vec![Operand::Move(input)],
                    safety: CallSafety::Inherit,
                }
            };
            builder.call(initialized_box.clone(), call);

            builder.push_statement({
                let (path, meta) = front::compute_unsizing_metadata(
                    &self.frontend_state,
                    box_array_rust_ty,
                    box_slice_rust_ty,
                );
                let meta = self.translate_unsizing_metadata(span, &meta)?;
                let path = self.translate_metadata_path(&path);
                StatementKind::Assign(
                    box_slice.clone(),
                    Rvalue::UnaryOp(
                        UnOp::Cast(CastKind::Unsize(box_slice_ty, meta, path)),
                        Operand::Move(initialized_box),
                    ),
                )
            });

            let call = {
                let into_vec_fn = {
                    let path = NamePattern::parse("slice::into_vec").unwrap();
                    let into_vec_def_id = self.resolve_single_path(span, &path)?;
                    let into_vec_args = tcx.mk_args(&[elem_rust_ty.into(), alloc_rust_ty.into()]);
                    let into_vec_item = front::ItemRef::translate(
                        self.frontend_state_with_id(),
                        into_vec_def_id,
                        into_vec_args,
                    );
                    self.translate_fn_ptr(span, &into_vec_item)?
                };
                Call {
                    func: FnOperand::Regular(into_vec_fn),
                    args: vec![Operand::Move(box_slice)],
                    safety: CallSafety::Inherit,
                }
            };
            builder.call(return_place, call);
            builder.build()
        };

        Ok(Body::Unstructured(body))
    }

    /// Generate a function body for `core::intrinsics::type_id`.
    pub(crate) fn build_type_id_body(
        &mut self,
        span: Span,
        signature: &FunSig,
    ) -> Result<Body, Error> {
        let generics = self.outermost_generics().identity_args();
        let type_id_ty = generics.types[0].clone();

        let mut builder = BodyBuilder::new(span, signature.inputs.len());
        let return_place = builder.new_var(Some("ret".to_string()), signature.output.clone());
        let type_id = ConstantExpr::new(
            ConstantExprKind::TypeId(type_id_ty),
            signature.output.clone(),
        );
        builder.push_statement(StatementKind::Assign(
            return_place,
            Rvalue::Use(Operand::Const(type_id), WithRetag::No),
        ));
        Ok(Body::Unstructured(builder.build()))
    }

    /// Generate a function body for `core::ptr::drop_glue`.
    pub(crate) fn build_drop_glue_body(
        &mut self,
        span: Span,
        def: &front::FullDef<'tcx>,
        signature: &FunSig,
    ) -> Result<Body, Error> {
        assert!(def.kind().is_fn());
        let def_id = def.def_id().as_real_def_id().unwrap();
        let rustc_args = def.this().rustc_args(self.frontend_state_with_id());
        let rustc_sig = self.tcx.fn_sig(def_id).instantiate(self.tcx, rustc_args);
        // `skip_binder` is ok because we have that lifetime in scope.
        let input_ty = rustc_sig.skip_binder().inputs()[0];
        let pointee_ty = input_ty
            .builtin_deref(true)
            .expect("`drop_glue` argument is not a pointer");
        let fn_ptr = self.translate_drop_glue_method_call(span, pointee_ty)?;

        let mut builder = BodyBuilder::new(span, signature.inputs.len());
        let return_place = builder.new_var(Some("ret".to_string()), signature.output.clone());
        builder.push_statement(StatementKind::Assign(return_place, Rvalue::unit_value()));
        let input = builder.new_var(None, signature.inputs[0].clone());
        builder.insert_drop(input.deref(), fn_ptr);
        Ok(Body::Unstructured(builder.build()))
    }
}

impl<'tcx> BodyTransCtx<'tcx, '_, '_> {
    pub(crate) fn translate_local(&self, local: &mir::Local) -> Option<LocalId> {
        self.locals_map.get(*local).copied()
    }

    /// Translate a basic block id and register it, if it hasn't been done.
    fn translate_basic_block_id(&mut self, block_id: mir::BasicBlock) -> BlockId {
        match self.blocks_map[block_id] {
            Some(id) => id,
            // Generate a fresh id - this also registers the block
            None => {
                // Push to the stack of blocks awaiting translation
                self.blocks_stack.push_back(block_id);
                let id = self.blocks.reserve_slot();
                // Insert in the map
                self.blocks_map[block_id] = Some(id);
                id
            }
        }
    }

    fn translate_basic_block(
        &mut self,
        block_id: BlockId,
        source_scopes: &rustc_index::IndexVec<mir::SourceScope, mir::SourceScopeData>,
        block: &mir::BasicBlockData<'tcx>,
    ) -> Result<(), Error> {
        // Translate the statements
        let kind = if block.is_cleanup {
            UnwindKind::Cleanup
        } else {
            UnwindKind::Regular
        };
        let mut block_ctx = BlockTransCtx::new(self, block_id, kind);
        for statement in &block.statements {
            trace!("statement: {:?}", statement);
            block_ctx.translate_statement(source_scopes, statement)?;
        }

        // Translate the terminator
        let terminator = block.terminator.as_ref().unwrap();
        block_ctx.translate_terminator(source_scopes, terminator)?;

        Ok(())
    }

    /// Gather all the lines that start with `//` inside the given span.
    fn translate_body_comments(
        &mut self,
        source_text: &Option<String>,
        charon_span: Span,
    ) -> Vec<(u32, Vec<String>)> {
        if let Some(body_text) = source_text {
            let mut comments = body_text
                .lines()
                // Iter through the lines of this body in reverse order.
                .rev()
                .enumerate()
                // Compute the absolute line number
                .filter_map(|(i, line)| {
                    Some(((charon_span.data().end.line).checked_sub(i as u32)?, line))
                })
                // Extract the comment if this line starts with `//`
                .map(|(line_nbr, line)| (line_nbr, line.trim_start().strip_prefix("//")))
                .peekable()
                .batching(|iter| {
                    // Get the next line. This is not a comment: it's either the last line of the
                    // body or a line that wasn't consumed by `peeking_take_while`.
                    let (line_nbr, _first) = iter.next()?;
                    // Collect all the comments before this line.
                    let mut comments = iter
                        // `peeking_take_while` ensures we don't consume a line that returns
                        // `false`. It will be consumed by the next round of `batching`.
                        .peeking_take_while(|(_, opt_comment)| opt_comment.is_some())
                        .map(|(_, opt_comment)| opt_comment.unwrap())
                        .map(|s| s.strip_prefix(" ").unwrap_or(s))
                        .map(str::to_owned)
                        .collect_vec();
                    comments.reverse();
                    Some((line_nbr, comments))
                })
                .filter(|(_, comments)| !comments.is_empty())
                .collect_vec();
            comments.reverse();
            comments
        } else {
            Vec::new()
        }
    }

    fn translate_body(
        mut self,
        mir_body: &mir::Body<'tcx>,
        source_text: &Option<String>,
    ) -> Result<Body, Error> {
        // Compute the span information
        let span = self.translate_span(&mir_body.span);

        // Translate the expression body
        trace!("Translating the expression body");

        // Register the start block
        let id = self.translate_basic_block_id(rustc_index::Idx::new(mir::START_BLOCK.as_usize()));
        assert!(id == START_BLOCK_ID);

        // For as long as there are blocks in the stack, translate them
        while let Some(mir_block_id) = self.blocks_stack.pop_front() {
            let mir_block = mir_body.basic_blocks.get(mir_block_id).unwrap();
            let block_id = self.translate_basic_block_id(mir_block_id);
            self.translate_basic_block(block_id, &mir_body.source_scopes, mir_block)?;
        }

        // Record the outlives that need to hold throughout the body.
        let outlives = self.user_type_annotations.outlives.drain(..).map(|pred| {
            let kind = StatementKind::Borrowck(BorrowckStatement::SetOutlives(pred));
            Statement::new(span, kind)
        });
        self.blocks[START_BLOCK_ID]
            .statements
            .splice(0..0, outlives);

        // Create the body
        let comments = self.translate_body_comments(source_text, span);
        Ok(Body::Unstructured(ExprBody {
            span,
            locals: self.locals,
            bound_body_regions: self
                .i_ctx
                .lifetime_freshener
                .take()
                .map_or(0, |v| v.slot_count()),
            body: self.blocks.make_contiguous(),
            comments,
        }))
    }
}

impl BodyTransformCtx for BlockTransCtx<'_, '_, '_, '_> {
    fn get_crate(&self) -> &TranslatedCrate {
        &self.translated
    }

    fn get_options(&self) -> &TranslateOptions {
        &self.options
    }

    fn get_params(&self) -> &GenericParams {
        self.outermost_generics()
    }

    fn get_locals_mut(&mut self) -> &mut Locals {
        &mut self.locals
    }

    fn insert_storage_live_stmt(&mut self, local: LocalId) {
        self.statements
            .push(Statement::new(self.span, StatementKind::StorageLive(local)));
    }

    fn insert_storage_dead_stmt(&mut self, local: LocalId) {
        self.statements
            .push(Statement::new(self.span, StatementKind::StorageDead(local)));
    }

    fn insert_assn_stmt(&mut self, place: Place, rvalue: Rvalue) {
        self.statements.push(Statement::new(
            self.span,
            StatementKind::Assign(place, rvalue),
        ));
    }
}

impl<'tcx> BlockTransCtx<'tcx, '_, '_, '_> {
    fn missing_ptr_metadata() -> Operand {
        Operand::Const(ConstantExpr::new(
            ConstantExprKind::Opaque("Missing metadata".to_string()),
            Ty::mk_unit(),
        ))
    }

    fn translate_thread_local_ref(
        &mut self,
        span: Span,
        def_id: rustc_hir::def_id::DefId,
    ) -> Result<Rvalue, Error> {
        let args = ty::GenericArgs::empty();
        let item = front::translate_item_ref(&self.frontend_state, def_id, args);
        let global_ref = self.translate_global_decl_ref(span, &item)?;

        let ptr_ty = self.tcx.thread_local_ptr_ty(def_id);
        let ty = ptr_ty.builtin_deref(true).unwrap();
        let ty = self.translate_rustc_ty(span, &ty)?;
        let place = Place::new_global(global_ref, ty);
        match ptr_ty.kind() {
            ty::TyKind::Ref(_, _, mutability) => {
                let kind = if mutability.is_mut() {
                    BorrowKind::Mut
                } else {
                    BorrowKind::Shared
                };
                Ok(Rvalue::Ref {
                    place,
                    kind,
                    // Will be fixed by the cleanup pass `insert_ptr_metadata`.
                    ptr_metadata: Self::missing_ptr_metadata(),
                })
            }
            ty::TyKind::RawPtr(_, mutability) => {
                let kind = if mutability.is_mut() {
                    RefKind::Mut
                } else {
                    RefKind::Shared
                };
                Ok(Rvalue::RawPtr {
                    place,
                    kind,
                    // Will be fixed by the cleanup pass `insert_ptr_metadata`.
                    ptr_metadata: Self::missing_ptr_metadata(),
                })
            }
            _ => raise_error!(
                self,
                span,
                "unexpected type for thread-local reference: {ptr_ty:?}"
            ),
        }
    }

    fn translate_binaryop_kind(&mut self, _span: Span, binop: mir::BinOp) -> Result<BinOp, Error> {
        Ok(match binop {
            mir::BinOp::BitXor => BinOp::BitXor,
            mir::BinOp::BitAnd => BinOp::BitAnd,
            mir::BinOp::BitOr => BinOp::BitOr,
            mir::BinOp::Eq => BinOp::Eq,
            mir::BinOp::Lt => BinOp::Lt,
            mir::BinOp::Le => BinOp::Le,
            mir::BinOp::Ne => BinOp::Ne,
            mir::BinOp::Ge => BinOp::Ge,
            mir::BinOp::Gt => BinOp::Gt,
            mir::BinOp::Add => BinOp::Add(OverflowMode::Wrap),
            mir::BinOp::AddUnchecked => BinOp::Add(OverflowMode::UB),
            mir::BinOp::Sub => BinOp::Sub(OverflowMode::Wrap),
            mir::BinOp::SubUnchecked => BinOp::Sub(OverflowMode::UB),
            mir::BinOp::Mul => BinOp::Mul(OverflowMode::Wrap),
            mir::BinOp::MulUnchecked => BinOp::Mul(OverflowMode::UB),
            mir::BinOp::Div => BinOp::Div(OverflowMode::UB),
            mir::BinOp::Rem => BinOp::Rem(OverflowMode::UB),
            mir::BinOp::AddWithOverflow
            | mir::BinOp::SubWithOverflow
            | mir::BinOp::MulWithOverflow => unreachable!("handled in `translate_statement`"),
            mir::BinOp::Shl => BinOp::Shl(OverflowMode::Wrap),
            mir::BinOp::ShlUnchecked => BinOp::Shl(OverflowMode::UB),
            mir::BinOp::Shr => BinOp::Shr(OverflowMode::Wrap),
            mir::BinOp::ShrUnchecked => BinOp::Shr(OverflowMode::UB),
            mir::BinOp::Cmp => BinOp::Cmp,
            mir::BinOp::Offset => unreachable!("handled in `translate_mir_rvalue`"),
        })
    }

    fn translate_place(
        &mut self,
        span: Span,
        mir_place: &mir::Place<'tcx>,
    ) -> Result<Place, Error> {
        use crate::frontend::{BaseState, SInto};
        use rustc_middle::ty;

        let tcx = self.frontend_state.base().tcx;
        let local_decls = self.local_decls;
        let mut place_ty: mir::PlaceTy = mir::Place::from(mir_place.local).ty(local_decls, tcx);
        let var_id = self.translate_local(&mir_place.local).unwrap();
        let mut place = self.locals.place_for_var(var_id);
        for elem in mir_place.projection.as_slice() {
            use mir::ProjectionElem::*;
            if let TyKind::Error(msg) = place.ty().kind() {
                return Err(Error {
                    span,
                    msg: msg.clone(),
                });
            }
            let projected_place_ty = place_ty.projection_ty(tcx, *elem);
            let next_place_ty = projected_place_ty.ty.sinto(&self.frontend_state);
            let next_place_ty = self.translate_ty(span, &next_place_ty)?;
            let proj_elem = match elem {
                Deref => ProjectionElem::Deref,
                PhantomDeref => {
                    raise_error!(self, span, "unsupported phantom dereference in MIR place");
                }
                Field(index, _) => {
                    let TyKind::Adt(tref) = place.ty().kind() else {
                        raise_error!(
                            self,
                            span,
                            "found unexpected type in field projection: {}",
                            next_place_ty.with_ctx(&self.into_fmt())
                        )
                    };
                    let field_id = self.translate_field_id(*index);
                    match place_ty.ty.kind() {
                        ty::Adt(adt_def, _) => {
                            let variant = place_ty.variant_index;
                            let variant_id = variant.map(|id| self.translate_variant_id(id));
                            let generics = &tref.generics;
                            match tref.as_builtin() {
                                None => {
                                    assert!(
                                        ((adt_def.is_struct() || adt_def.is_union())
                                            && variant.is_none())
                                            || (adt_def.is_enum() && variant.is_some())
                                    );
                                    ProjectionElem::Field(variant_id, field_id)
                                }
                                Some(BuiltinAdt::Tuple) => {
                                    assert!(generics.regions.is_empty());
                                    assert!(variant.is_none());
                                    assert!(generics.const_generics.is_empty());
                                    ProjectionElem::Field(None, field_id)
                                }
                                Some(BuiltinAdt::Box)
                                    if self.t_ctx.options.treat_box_as_builtin =>
                                {
                                    // Some sanity checks
                                    assert!(generics.regions.is_empty());
                                    assert!(
                                        self.t_ctx.options.monomorphize_with_frontend
                                            || generics.types.len() == 2
                                    );
                                    assert!(generics.const_generics.is_empty());
                                    if field_id == FieldId::ZERO {
                                        // We pretend the pointee field is a deref.
                                        ProjectionElem::Deref
                                    } else {
                                        raise_error!(
                                            self,
                                            span,
                                            "trying to access the allocator field from Box, \
                                            but it is being treated as a builtin (without allocator)"
                                        )
                                    }
                                }
                                Some(BuiltinAdt::Box) => ProjectionElem::Field(None, field_id),
                                Some(_) => {
                                    raise_error!(self, span, "Unexpected field projection")
                                }
                            }
                        }
                        ty::Tuple(_types) => ProjectionElem::Field(None, field_id),
                        // We get there when we access one of the fields of the state captured by a
                        // closure.
                        ty::Closure(..) => ProjectionElem::Field(None, field_id),
                        // An upvar from the coroutine, or one of the locals of the state machine.
                        ty::Coroutine(_, args) => {
                            match place_ty.variant_index {
                                // A shared upvar; we (arbitrarily) pick variant 0; we ensure all upvars overlap
                                // across all variants. Maybe we could be smarter about the variant used?
                                None => ProjectionElem::Field(Some(VariantId::ZERO), field_id),
                                // A local in the state machine. We store it as `MaybeUninit`, so we need to
                                // project to the field with the data.
                                Some(variant) => {
                                    let local_ty = projected_place_ty.ty;
                                    let variant_id = self.translate_variant_id(variant);
                                    // The fields go after all upvars, so we need to offset it!
                                    let field_id = field_id + args.as_coroutine().upvar_tys().len();
                                    let maybe_uninit_ty = ty::Ty::new_maybe_uninit(tcx, local_ty);
                                    place = place.project(
                                        ProjectionElem::Field(Some(variant_id), field_id),
                                        self.translate_rustc_ty(span, &maybe_uninit_ty)?,
                                    );
                                    // `MaybeUninit<T>.value: ManuallyDrop<T>`
                                    let manually_drop = tcx.adt_def(tcx.require_lang_item(
                                        LangItem::ManuallyDrop,
                                        rustc_span::DUMMY_SP,
                                    ));
                                    let manually_drop_ty = ty::Ty::new_adt(
                                        tcx,
                                        manually_drop,
                                        tcx.mk_args(&[local_ty.into()]),
                                    );
                                    place = place.project(
                                        ProjectionElem::Field(None, FieldId::new(1)),
                                        self.translate_rustc_ty(span, &manually_drop_ty)?,
                                    );
                                    // `ManuallyDrop<T>.value: T`
                                    ProjectionElem::Field(None, FieldId::new(0))
                                }
                            }
                        }
                        _ => panic!(),
                    }
                }
                Index(local) => {
                    let offset =
                        self.translate_operand(span, &mir::Operand::Copy((*local).into()))?;
                    ProjectionElem::Index {
                        offset: Box::new(offset),
                        from_end: false,
                    }
                }
                &ConstantIndex {
                    offset, from_end, ..
                } => {
                    let offset =
                        Operand::Const(IntegerValue::mk_usize(offset as u128).to_constant());
                    ProjectionElem::Index {
                        offset: Box::new(offset),
                        from_end,
                    }
                }
                &Subslice { from, to, from_end } => {
                    let from = Operand::Const(IntegerValue::mk_usize(from as u128).to_constant());
                    let to = Operand::Const(IntegerValue::mk_usize(to as u128).to_constant());
                    ProjectionElem::Subslice {
                        from: Box::new(from),
                        to: Box::new(to),
                        from_end,
                    }
                }
                OpaqueCast(..) => {
                    raise_error!(self, span, "Unexpected ProjectionElem::OpaqueCast");
                }
                Downcast { .. } => {
                    // We keep the same `Place`, the variant is tracked in the `PlaceTy` and we can
                    // access it next loop iteration.
                    place_ty = projected_place_ty;
                    continue;
                }
                UnwrapUnsafeBinder { .. } => {
                    raise_error!(self, span, "unsupported feature: unsafe binders");
                }
            };
            place = place.project(proj_elem, next_place_ty);
            place_ty = projected_place_ty;
        }
        Ok(place)
    }

    /// Translate an operand
    fn translate_operand(
        &mut self,
        span: Span,
        operand: &mir::Operand<'tcx>,
    ) -> Result<Operand, Error> {
        Ok(match operand {
            mir::Operand::Copy(place) => {
                let ty = place.ty(self.local_decls, self.tcx).ty;
                let p = self.translate_place(span, place)?;
                if let Some(proof) = front::solve_copy(&self.frontend_state, ty) {
                    let proof = self.translate_trait_proof(span, &proof)?.no_bound_vars();
                    Operand::Copy(p, proof)
                } else {
                    // Runtime MIR replaces `CopyForDeref` with `Copy`, so we may end up here for
                    // non-`Copy` types such as mutable references.
                    Operand::Read(p)
                }
            }
            mir::Operand::Move(place) => {
                let p = self.translate_place(span, place)?;
                Operand::Move(p)
            }
            mir::Operand::Constant(const_op) => {
                let annotated_ty = if let Some(base) = const_op.user_ty {
                    self.user_type_annotations.translate_annotation(base)
                } else {
                    None
                };
                let const_op = self.catch_sinto(span, &const_op)?;
                let operand = match &const_op.kind {
                    front::ConstOperandKind::Value(constant) => {
                        let constant = self.translate_constant_expr(span, constant)?;
                        Operand::Const(constant)
                    }
                    front::ConstOperandKind::Promoted(item) => {
                        // A promoted constant that could not be evaluated.
                        let global_ref = self.translate_global_decl_ref(span, item)?;
                        let constant = ConstantExpr::new(
                            ConstantExprKind::Global(global_ref),
                            self.translate_ty(span, &const_op.ty)?,
                        );
                        Operand::Const(constant)
                    }
                };
                if let Some(annotated_ty) = annotated_ty
                    && annotated_ty != *operand.ty()
                {
                    if let TyKind::FnDef(fn_ptr) = annotated_ty.kind() {
                        // The function type is a singleton hence determines the value uniquely.
                        // Prefer using the annotated type to preserve explicit turbofishing
                        // choices.
                        let fn_ptr = self.erase_region_binder(fn_ptr.clone());
                        Operand::Const(ConstantExpr::new(
                            ConstantExprKind::FnDef(fn_ptr),
                            annotated_ty,
                        ))
                    } else {
                        // For other constants, add the type annotation as a separate constraint.
                        let place = self.fresh_var(None, operand.ty().clone());
                        self.insert_assn_stmt(place.clone(), Rvalue::Use(operand, WithRetag::No));
                        self.statements.push(Statement::new(
                            span,
                            StatementKind::Borrowck(BorrowckStatement::SetType(
                                PlaceTypeConstraint {
                                    place: place.clone(),
                                    ty: annotated_ty,
                                    variance: Variance::Invariant,
                                },
                            )),
                        ));
                        Operand::Move(place)
                    }
                } else {
                    operand
                }
            }
            mir::Operand::RuntimeChecks(check) => {
                let op = match check {
                    mir::RuntimeChecks::UbChecks => NullOp::UbChecks,
                    mir::RuntimeChecks::OverflowChecks => NullOp::OverflowChecks,
                    mir::RuntimeChecks::ContractChecks => NullOp::ContractChecks,
                };
                let local = self.fresh_var(None, Ty::mk_bool());
                self.insert_assn_stmt(local.clone(), Rvalue::NullaryOp(op));
                Operand::Move(local)
            }
        })
    }

    /// Translate an rvalue
    fn translate_mir_rvalue(
        &mut self,
        span: Span,
        rvalue: &mir::Rvalue<'tcx>,
        tgt_ty: &Ty,
    ) -> Result<Rvalue, Error> {
        match rvalue {
            mir::Rvalue::Use(operand, retag) => {
                let retag = match retag {
                    mir::WithRetag::Yes => WithRetag::Yes,
                    mir::WithRetag::No => WithRetag::No,
                };
                Ok(Rvalue::Use(self.translate_operand(span, operand)?, retag))
            }
            mir::Rvalue::CopyForDeref(place) => {
                // A read of a pointer, used only for derefing it. The pointer need not be `Copy`.
                let place = self.translate_place(span, place)?;
                Ok(Rvalue::Use(Operand::Read(place), WithRetag::No))
            }
            mir::Rvalue::Repeat(operand, _) => {
                let copy_proof = {
                    let rust_ty = operand.ty(self.local_decls, self.tcx);
                    front::solve_copy(&self.frontend_state, rust_ty)
                };
                let operand = self.translate_operand(span, operand)?;
                let TyKind::Array(elem_ty, len, ty_is_sized) = tgt_ty.kind() else {
                    raise_error!(self, span, "array repeat has non-array type")
                };
                if let Some(copy_proof) = copy_proof {
                    let elem_is_copy = self
                        .translate_trait_proof(span, &copy_proof)?
                        .no_bound_vars();
                    Ok(Rvalue::Repeat {
                        operand,
                        count: len.clone(),
                        elem_is_copy,
                        elem_is_sized: ty_is_sized.clone(),
                    })
                } else if let Operand::Const(value) = operand {
                    let value = ConstantExpr::new(
                        ConstantExprKind::Repeat {
                            value,
                            count: len.clone(),
                            value_is_sized: ty_is_sized.clone(),
                        },
                        tgt_ty.clone(),
                    );
                    Ok(Rvalue::Use(Operand::Const(value), WithRetag::Yes))
                } else if len.as_usize_literal() == Some(1) {
                    // A single element can be moved into the array without being `Copy`.
                    Ok(Rvalue::Aggregate(
                        AggregateKind::Array(elem_ty.clone(), len.clone(), ty_is_sized.clone()),
                        vec![operand],
                    ))
                } else {
                    raise_error!(
                        self,
                        span,
                        "Rvalue::Repeat found with an operand that is neither constant nor `Copy`"
                    )
                }
            }
            mir::Rvalue::Ref(_region, borrow_kind, place) => {
                let place = self.translate_place(span, place)?;
                let borrow_kind = self.translate_borrow_kind(span, *borrow_kind)?;
                Ok(Rvalue::Ref {
                    place,
                    kind: borrow_kind,
                    // Will be fixed by the cleanup pass `insert_ptr_metadata`.
                    ptr_metadata: Self::missing_ptr_metadata(),
                })
            }
            mir::Rvalue::RawPtr(mtbl, place) => {
                let mtbl = match mtbl {
                    mir::RawPtrKind::Mut => RefKind::Mut,
                    mir::RawPtrKind::Const => RefKind::Shared,
                    mir::RawPtrKind::FakeForPtrMetadata => RefKind::Shared,
                };
                let place = self.translate_place(span, place)?;
                Ok(Rvalue::RawPtr {
                    place,
                    kind: mtbl,
                    // Will be fixed by the cleanup pass `insert_ptr_metadata`.
                    ptr_metadata: Self::missing_ptr_metadata(),
                })
            }
            mir::Rvalue::Cast(cast_kind, mir_operand, rust_tgt_ty) => {
                let op_ty = mir_operand.ty(self.local_decls, self.tcx);
                let tgt_ty = self.translate_rustc_ty(span, rust_tgt_ty)?;

                // Translate the operand
                let mut operand = self.translate_operand(span, mir_operand)?;

                let mut cast_kind = match cast_kind {
                    mir::CastKind::IntToInt
                    | mir::CastKind::IntToFloat
                    | mir::CastKind::FloatToInt
                    | mir::CastKind::FloatToFloat => {
                        let tgt_ty = *tgt_ty.kind().as_scalar().unwrap();
                        CastKind::Scalar(tgt_ty)
                    }
                    mir::CastKind::PtrToPtr
                    | mir::CastKind::PointerCoercion(
                        ty::adjustment::PointerCoercion::MutToConstPointer,
                        ..,
                    )
                    | mir::CastKind::PointerCoercion(
                        ty::adjustment::PointerCoercion::ArrayToPointer,
                        ..,
                    )
                    | mir::CastKind::FnPtrToPtr => CastKind::RawPtr(tgt_ty.clone()),

                    mir::CastKind::PointerExposeProvenance => {
                        let tgt_ty = *tgt_ty.kind().as_scalar().unwrap().as_integer().unwrap();
                        CastKind::PtrExposeProvenance(tgt_ty)
                    }
                    mir::CastKind::PointerWithExposedProvenance => {
                        CastKind::PtrWithExposedProvenance(tgt_ty.clone())
                    }
                    mir::CastKind::PointerCoercion(
                        ty::adjustment::PointerCoercion::ClosureFnPointer(_),
                        ..,
                    ) => {
                        let frontend_op_ty: front::Ty = self.catch_sinto(span, &op_ty)?;
                        // We model casts of closures to function pointers by generating a new
                        // function item without the closure's state, that calls the actual closure.
                        let front::TyKind::Closure(closure) = frontend_op_ty.kind() else {
                            unreachable!("Non-closure type in PointerCoercion::ClosureFnPointer");
                        };
                        let fn_ref: RegionBinder<FunDeclRef> =
                            self.translate_stateless_closure_as_fn_ref(span, closure)?;
                        let fn_ptr_bound: RegionBinder<FnPtr> = fn_ref.map(FunDeclRef::into);
                        let fn_ptr: FnPtr = self.erase_region_binder(fn_ptr_bound.clone());
                        let src_ty = TyKind::FnDef(fn_ptr_bound).into_ty();
                        operand = Operand::Const(ConstantExpr::new(
                            ConstantExprKind::FnDef(fn_ptr),
                            src_ty.clone(),
                        ));
                        CastKind::FnDefToFnPtr
                    }
                    mir::CastKind::PointerCoercion(
                        ty::adjustment::PointerCoercion::ReifyFnPointer(_),
                        ..,
                    ) => {
                        if let front_op_ty = self.catch_sinto::<_, front::Ty>(span, &op_ty)?
                            && let front::TyKind::FnDef(fn_def) = front_op_ty.kind()
                            && self.requires_caller_location(&fn_def.item.def_id)
                        {
                            let shim = fn_def.item.make_derived(
                                self.frontend_state_with_id(),
                                front::DerivedItemKind::ReifyShim,
                            );
                            let fn_ptr_bound = self.translate_bound_fn_ptr(span, &shim)?;
                            let fn_ptr: FnPtr = self.erase_region_binder(fn_ptr_bound.clone());
                            let src_ty = TyKind::FnDef(fn_ptr_bound).into_ty();
                            operand = Operand::Const(ConstantExpr::new(
                                ConstantExprKind::FnDef(fn_ptr),
                                src_ty,
                            ));
                        }
                        CastKind::FnDefToFnPtr
                    }
                    mir::CastKind::PointerCoercion(
                        ty::adjustment::PointerCoercion::UnsafeFnPointer,
                        ..,
                    ) => CastKind::FnPtrToUnsafe,
                    mir::CastKind::Transmute => CastKind::Transmute(tgt_ty.clone()),
                    mir::CastKind::BoxDerefTransmute => CastKind::BoxDerefTransmute(tgt_ty.clone()),
                    mir::CastKind::Subtype => CastKind::Subtype(tgt_ty.clone()),
                    mir::CastKind::PointerCoercion(ty::adjustment::PointerCoercion::Unsize, ..) => {
                        let (path, meta) = front::compute_unsizing_metadata(
                            &self.frontend_state,
                            op_ty,
                            *rust_tgt_ty,
                        );
                        let meta = self.translate_unsizing_metadata(span, &meta)?;
                        CastKind::Unsize(tgt_ty.clone(), meta, self.translate_metadata_path(&path))
                    }
                };

                // We're more precise than rustc: we separate "cast to fn ptr" and "safety cast",
                // so we reconstruct the distinction here.
                if let CastKind::FnDefToFnPtr = cast_kind {
                    let rustc_sig = match op_ty.kind() {
                        ty::TyKind::FnDef(..) => op_ty.fn_sig(self.tcx),
                        ty::TyKind::Closure(_, args) => {
                            front::closure_sig(self.tcx, args.as_closure())
                        }
                        _ => unreachable!("Expected a function definition or closure"),
                    };
                    let rustc_fn_ptr = ty::Ty::new_fn_ptr(self.tcx, rustc_sig);
                    let intermediate_ty = self.translate_rustc_ty(span, &rustc_fn_ptr)?;
                    let (TyKind::FnPtr(interm), TyKind::FnPtr(target)) =
                        (intermediate_ty.kind(), tgt_ty.kind())
                    else {
                        raise_error!(self, span, "Expected function pointers in fn pointer cast")
                    };
                    if interm.skip_binder.is_unsafe != target.skip_binder.is_unsafe {
                        let local = self.rval_to_place(
                            Rvalue::UnaryOp(UnOp::Cast(CastKind::FnDefToFnPtr), operand),
                            intermediate_ty.clone(),
                        );
                        operand = Operand::Move(local);
                        cast_kind = CastKind::FnPtrToUnsafe;
                    }
                }

                Ok(Rvalue::UnaryOp(UnOp::Cast(cast_kind), operand))
            }
            // `ptr.offset(n)` becomes `&raw (*ptr).offset(n)`.
            mir::Rvalue::BinaryOp(mir::BinOp::Offset, (ptr, n)) => {
                let TyKind::RawPtr(pointee, kind) = tgt_ty.kind() else {
                    raise_error!(self, span, "`Offset` on a non-raw-pointer type")
                };
                let rust_pointee = ptr
                    .ty(self.local_decls, self.tcx)
                    .builtin_deref(true)
                    .unwrap();
                let pointee_is_sized = self.translate_sized_proof(span, rust_pointee)?;
                let ptr = match self.translate_operand(span, ptr)? {
                    Operand::Copy(p, _) | Operand::Read(p) | Operand::Move(p) => p,
                    op @ Operand::Const(_) => {
                        let ty = op.ty().clone();
                        self.rval_to_place(Rvalue::Use(op, WithRetag::No), ty)
                    }
                };
                let n = self.translate_operand(span, n)?;
                // MIR's `Offset` is UB if it goes out of bounds.
                let offset = self.offset_projection(
                    n,
                    Some(pointee),
                    true,
                    pointee.clone(),
                    pointee_is_sized,
                );
                let place = ptr.deref().project(offset, pointee.clone());
                Ok(Rvalue::RawPtr {
                    place,
                    kind: *kind,
                    ptr_metadata: Operand::mk_const_unit(),
                })
            }
            mir::Rvalue::BinaryOp(binop, (left, right)) => Ok(Rvalue::BinaryOp(
                self.translate_binaryop_kind(span, *binop)?,
                self.translate_operand(span, left)?,
                self.translate_operand(span, right)?,
            )),
            mir::Rvalue::UnaryOp(unop, operand) => {
                let operand_ty = operand.ty(self.local_decls, self.tcx);
                let operand = self.translate_operand(span, operand)?;
                let unop = match unop {
                    mir::UnOp::Not => UnOp::Not,
                    mir::UnOp::Neg => UnOp::Neg(OverflowMode::Wrap),
                    mir::UnOp::PtrMetadata => match operand {
                        Operand::Copy(p, _) | Operand::Read(p) | Operand::Move(p) => {
                            let metadata_ty = unop.ty(self.tcx, operand_ty);
                            let proof = front::solve_copy(&self.frontend_state, metadata_ty)
                                .expect("pointer metadata is always Copy");
                            let proof = self.translate_trait_proof(span, &proof)?.no_bound_vars();
                            return Ok(Rvalue::Use(
                                Operand::Copy(
                                    p.project(ProjectionElem::PtrMetadata, tgt_ty.clone()),
                                    proof,
                                ),
                                WithRetag::No,
                            ));
                        }
                        Operand::Const(_) => {
                            panic!("unexpected metadata operand")
                        }
                    },
                };
                Ok(Rvalue::UnaryOp(unop, operand))
            }
            mir::Rvalue::Discriminant(place) => {
                let place = self.translate_place(span, place)?;
                Ok(Rvalue::Discriminant(place))
            }
            mir::Rvalue::Aggregate(aggregate_kind, operands) => {
                // It seems this instruction is not present in certain passes:
                // for example, it seems it is not used in optimized MIR, where
                // ADT initialization is split into several instructions, for
                // instance:
                // ```
                // p = Pair { x:xv, y:yv };
                // ```
                // Might become:
                // ```
                // p.x = x;
                // p.y = yv;
                // ```

                // First translate the operands
                let operands_t: Vec<Operand> = operands
                    .iter()
                    .map(|op| self.translate_operand(span, op))
                    .try_collect()?;
                match aggregate_kind {
                    mir::AggregateKind::Array(ty) => {
                        let t_ty = self.translate_rustc_ty(span, ty)?;
                        let len = ConstantExpr::mk_usize(operands_t.len() as u128);
                        let TyKind::Array(_, _, ty_is_sized) = tgt_ty.kind() else {
                            raise_error!(self, span, "array aggregate has non-array type")
                        };
                        if operands_t.len() >= 2 && operands_t.iter().all(Operand::is_const) {
                            let fields =
                                operands_t.iter().map(|operand| operand.as_const().unwrap());
                            if let Ok(field) = fields.dedup().exactly_one()
                                && let Some(copy_proof) =
                                    front::solve_copy(&self.frontend_state, *ty)
                            {
                                let ty_is_copy = self
                                    .translate_trait_proof(span, &copy_proof)?
                                    .no_bound_vars();
                                return Ok(Rvalue::Repeat {
                                    operand: Operand::Const(field.clone()),
                                    count: len,
                                    elem_is_sized: ty_is_sized.clone(),
                                    elem_is_copy: ty_is_copy,
                                });
                            }
                        }
                        Ok(Rvalue::Aggregate(
                            AggregateKind::Array(t_ty, len, ty_is_sized.clone()),
                            operands_t,
                        ))
                    }
                    mir::AggregateKind::Tuple => {
                        let tys = operands.iter().map(|op| op.ty(self.local_decls, self.tcx));
                        let ty = ty::Ty::new_tup_from_iter(self.tcx, tys);
                        let ty = self.translate_rustc_ty(span, &ty)?;
                        let tref = ty.as_adt().unwrap().clone();
                        Ok(Rvalue::Aggregate(
                            AggregateKind::Adt(tref, None, None),
                            operands_t,
                        ))
                    }
                    mir::AggregateKind::Adt(
                        def_id,
                        variant_idx,
                        generics,
                        user_ty,
                        field_index,
                    ) => {
                        use ty::AdtKind;
                        trace!("{:?}", rvalue);

                        let adt_kind = self.tcx.adt_def(*def_id).adt_kind();
                        let tref = if let Some(user_ty) = *user_ty
                            && let Some(ty) =
                                self.user_type_annotations.translate_annotation(user_ty)
                        {
                            // Use the type annotation if there is one.
                            let TyKind::Adt(tref) = ty.kind() else {
                                raise_error!(self, span, "aggregate annotation has non-ADT type");
                            };
                            tref.clone()
                        } else {
                            let item =
                                front::translate_item_ref(&self.frontend_state, *def_id, *generics);
                            self.translate_type_decl_ref(span, &item)?
                        };
                        let variant_id = match adt_kind {
                            AdtKind::Struct | AdtKind::Union => None,
                            AdtKind::Enum => Some(self.translate_variant_id(*variant_idx)),
                        };
                        let field_id = match adt_kind {
                            AdtKind::Struct | AdtKind::Enum => None,
                            AdtKind::Union => Some(self.translate_field_id(field_index.unwrap())),
                        };

                        let akind = AggregateKind::Adt(tref, variant_id, field_id);
                        Ok(Rvalue::Aggregate(akind, operands_t))
                    }
                    mir::AggregateKind::Closure(def_id, generics) => {
                        let item =
                            front::translate_item_ref(&self.frontend_state, *def_id, *generics);
                        let tref = self.translate_closure_type_ref(span, &item)?;
                        let akind = AggregateKind::Adt(tref, None, None);
                        Ok(Rvalue::Aggregate(akind, operands_t))
                    }
                    mir::AggregateKind::RawPtr(ty, mutability) => {
                        let t_ty = self.translate_rustc_ty(span, ty)?;
                        let mutability = if mutability.is_mut() {
                            RefKind::Mut
                        } else {
                            RefKind::Shared
                        };

                        let akind = AggregateKind::RawPtr(t_ty, mutability);

                        Ok(Rvalue::Aggregate(akind, operands_t))
                    }
                    mir::AggregateKind::Coroutine(def_id, generics) => {
                        let item =
                            front::translate_item_ref(&self.frontend_state, *def_id, *generics);
                        let tref = self.translate_type_decl_ref(span, &item)?;
                        // A new coroutine is in its first state, whose only fields are the upvars.
                        let akind = AggregateKind::Adt(tref, Some(VariantId::ZERO), None);
                        Ok(Rvalue::Aggregate(akind, operands_t))
                    }
                    mir::AggregateKind::CoroutineClosure(..) => {
                        raise_error!(self, span, "Coroutine closures are not supported");
                    }
                }
            }
            mir::Rvalue::ThreadLocalRef(def_id) => self.translate_thread_local_ref(span, *def_id),
            mir::Rvalue::WrapUnsafeBinder { .. } => {
                raise_error!(
                    self,
                    span,
                    "charon does not support unsafe lifetime binders"
                );
            }
            mir::Rvalue::Reborrow(..) => {
                raise_error!(
                    self,
                    span,
                    "charon does not support reborrow rvalues (for Reborrow traits)"
                );
            }
        }
    }

    /// Translate a statement.
    fn translate_statement(
        &mut self,
        source_scopes: &rustc_index::IndexVec<mir::SourceScope, mir::SourceScopeData>,
        statement: &mir::Statement<'tcx>,
    ) -> Result<(), Error> {
        trace!("About to translate statement (MIR) {:?}", statement);
        let span = self.translate_span_from_source_info(source_scopes, &statement.source_info);

        self.span = span;
        let kind: Option<StatementKind> = match &statement.kind {
            mir::StatementKind::Assign((
                place,
                mir::Rvalue::BinaryOp(
                    binop @ (mir::BinOp::AddWithOverflow
                    | mir::BinOp::SubWithOverflow
                    | mir::BinOp::MulWithOverflow),
                    (left, right),
                ),
            )) => {
                // Translate these binops to intrinsic calls to make binops easier to typecheck:
                // their return type is a tuple, which we monomorphize hence it's hard to compute
                // ourselves.
                let name = match binop {
                    mir::BinOp::AddWithOverflow => sym::add_with_overflow,
                    mir::BinOp::SubWithOverflow => sym::sub_with_overflow,
                    mir::BinOp::MulWithOverflow => sym::mul_with_overflow,
                    _ => unreachable!(),
                };
                let ty = left.ty(self.local_decls, self.tcx);
                let generic_args = self.tcx.mk_args(&[ty.into()]);
                let dest = self.translate_place(span, place)?;
                let left = self.translate_operand(span, left)?;
                let right = self.translate_operand(span, right)?;
                self.translate_intrinsic_call(span, dest, name, generic_args, vec![left, right])?;
                None
            }
            mir::StatementKind::Assign((place, rvalue)) => {
                let t_place = self.translate_place(span, place)?;
                let t_rvalue = self.translate_mir_rvalue(span, rvalue, t_place.ty())?;
                Some(StatementKind::Assign(t_place, t_rvalue))
            }
            mir::StatementKind::SetDiscriminant {
                place,
                variant_index,
            } => {
                let t_place = self.translate_place(span, place)?;
                let variant_id = self.translate_variant_id(*variant_index);
                Some(StatementKind::SetDiscriminant(t_place, variant_id))
            }
            mir::StatementKind::StorageLive(local) => {
                let var_id = self.translate_local(local).unwrap();
                Some(StatementKind::StorageLive(var_id))
            }
            mir::StatementKind::StorageDead(local) => {
                let var_id = self.translate_local(local).unwrap();
                Some(StatementKind::StorageDead(var_id))
            }
            mir::StatementKind::Intrinsic(mir::NonDivergingIntrinsic::Assume(op)) => {
                let op = self.translate_operand(span, op)?;
                let dest = self.locals.new_var(None, Ty::mk_unit());
                self.translate_intrinsic_call(
                    span,
                    dest,
                    sym::assume,
                    ty::GenericArgs::empty(),
                    vec![op],
                )?;
                None
            }
            mir::StatementKind::Intrinsic(mir::NonDivergingIntrinsic::CopyNonOverlapping(
                mir::CopyNonOverlapping { src, dst, count },
            )) => {
                let pointee_ty = src
                    .ty(self.local_decls, self.tcx)
                    .builtin_deref(true)
                    .unwrap();
                let generic_args = self.tcx.mk_args(&[pointee_ty.into()]);
                let src = self.translate_operand(span, src)?;
                let dst = self.translate_operand(span, dst)?;
                let count = self.translate_operand(span, count)?;
                let dest = self.locals.new_var(None, Ty::mk_unit());
                self.translate_intrinsic_call(
                    span,
                    dest,
                    sym::copy_nonoverlapping,
                    generic_args,
                    vec![src, dst, count],
                )?;
                None
            }
            mir::StatementKind::PlaceMention(place) => {
                let place = self.translate_place(span, place)?;
                // We only translate this for places with projections, as
                // no UB can arise from simply mentioning a local variable.
                if place.is_local() {
                    None
                } else {
                    Some(StatementKind::PlaceMention(place))
                }
            }
            mir::StatementKind::FakeRead((_, place)) => {
                let place = self.translate_place(span, place)?;
                Some(StatementKind::Borrowck(BorrowckStatement::FakeRead(place)))
            }
            mir::StatementKind::AscribeUserType((place, user_ty), variance) => {
                let variance = match variance {
                    ty::Variance::Covariant => Variance::Covariant,
                    ty::Variance::Invariant => Variance::Invariant,
                    ty::Variance::Contravariant => Variance::Contravariant,
                    // Does nothing so we discard it.
                    ty::Variance::Bivariant => return Ok(()),
                };
                let place = self.translate_place(span, place)?;
                let ty = self
                    .user_type_annotations
                    .translate_projected_annotation(user_ty);
                // This is a statement for practical impl reasons, but semantically this constrains
                // the local throughout the body.
                let local_id = place.local_id().expect("MIR ascription without a local");
                self.locals[local_id]
                    .borrowck_constraints
                    .push(PlaceTypeConstraint {
                        place,
                        ty,
                        variance,
                    });
                None
            }
            // Used for coverage instrumentation.
            mir::StatementKind::Coverage(_) => None,
            // Used in the interpreter to check that const code doesn't run for too long or even
            // indefinitely.
            mir::StatementKind::ConstEvalCounter => None,
            // Semantically equivalent to `Nop`, used only for rustc lints.
            mir::StatementKind::BackwardIncompatibleDropHint { .. } => None,
            mir::StatementKind::Nop => None,
        };

        let Some(kind) = kind else {
            return Ok(());
        };
        self.statements.push(Statement::new(span, kind));
        Ok(())
    }

    /// Translate a call to a non-diverging intrinsic.
    fn translate_intrinsic_call(
        &mut self,
        span: Span,
        dest: Place,
        name: Symbol,
        generic_args: ty::GenericArgs<'tcx>,
        args: Vec<Operand>,
    ) -> Result<(), Error> {
        // Sadly rustc doesn't expose a Symbol -> DefId map for intrinsics.
        let def_id = match self.t_ctx.intrinsic_def_ids.get(&name) {
            Some(&def_id) => def_id,
            None => {
                let path = NamePattern::parse(&format!("core::intrinsics::{name}")).unwrap();
                let def_id = self.resolve_single_path(span, &path)?;
                self.t_ctx.intrinsic_def_ids.insert(name, def_id);
                def_id
            }
        };
        assert!(self.tcx.is_rustc_intrinsic(def_id, name));
        let item = front::ItemRef::translate(self.frontend_state_with_id(), def_id, generic_args);
        let func = FnOperand::Regular(self.translate_fn_ptr(span, &item)?);
        self.push_nounwind_call(
            span,
            dest,
            Call {
                func,
                args,
                safety: CallSafety::Inherit,
            },
        );
        Ok(())
    }

    /// Translate a terminator
    fn translate_terminator(
        mut self,
        source_scopes: &rustc_index::IndexVec<mir::SourceScope, mir::SourceScopeData>,
        terminator: &mir::Terminator<'tcx>,
    ) -> Result<(), Error> {
        trace!("About to translate terminator (MIR) {:?}", terminator);
        let span = self.translate_span_from_source_info(source_scopes, &terminator.source_info);

        // Translate the terminator
        self.span = span;
        use mir::TerminatorKind;
        let kind: ullbc_ast::TerminatorKind = match &terminator.kind {
            TerminatorKind::Goto {
                target,
                loop_hint_attrs: _,
            } => {
                let target = self.translate_basic_block_id(*target);
                ullbc_ast::TerminatorKind::Goto { target }
            }
            TerminatorKind::SwitchInt { discr, targets, .. } => {
                let discr = self.translate_operand(span, discr)?;
                let (data, branches) = self.translate_switch_targets(span, discr, targets)?;
                ullbc_ast::TerminatorKind::Switch { data, branches }
            }
            TerminatorKind::UnwindResume => ullbc_ast::TerminatorKind::UnwindResume,
            TerminatorKind::UnwindTerminate(reason) => {
                self.translate_unwind_terminate(span, *reason)?
            }
            TerminatorKind::Return => ullbc_ast::TerminatorKind::Return,
            // A MIR `Unreachable` terminator indicates undefined behavior of the rust abstract
            // machine.
            TerminatorKind::Unreachable => ullbc_ast::TerminatorKind::UndefinedBehavior,
            TerminatorKind::Drop {
                place,
                target,
                unwind,
                ..
            } => self.translate_drop(span, place, target, unwind)?,
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                unwind,
                fn_span,
                ..
            } => self.translate_function_call(
                span,
                mir::SourceInfo {
                    span: *fn_span,
                    ..terminator.source_info
                },
                func,
                args,
                destination,
                target,
                unwind,
            )?,
            TerminatorKind::Assert {
                cond,
                expected,
                msg,
                target,
                unwind,
            } => {
                let on_unwind = self.translate_unwind_action(span, unwind)?;
                let kind = self.translate_assert_kind(span, msg)?;
                let (lang_item, mut args) = match &kind {
                    BuiltinAssertKind::BoundsCheck { len, index } => {
                        (LangItem::PanicBoundsCheck, vec![index.clone(), len.clone()])
                    }
                    BuiltinAssertKind::MisalignedPointerDereference { required, found } => (
                        LangItem::PanicMisalignedPointerDereference,
                        vec![required.clone(), found.clone()],
                    ),
                    BuiltinAssertKind::InvalidEnumConstruction(source) => {
                        (msg.panic_function(), vec![source.clone()])
                    }
                    _ => (msg.panic_function(), vec![]),
                };
                let def_id = self
                    .tcx
                    .require_lang_item(lang_item, terminator.source_info.span);
                let item = front::translate_item_ref(
                    &self.frontend_state,
                    def_id,
                    ty::GenericArgs::empty(),
                );
                let func = self.translate_fn_ptr(span, &item)?;

                let def_id = def_id.sinto(&self.frontend_state);
                if self.requires_caller_location(&def_id) {
                    args.push(self.translate_caller_location(terminator.source_info)?);
                }
                let assert = Assert {
                    cond: self.translate_operand(span, cond)?,
                    expected: *expected,
                    check_kind: Some(kind),
                    call: Box::new(Call {
                        func: FnOperand::Regular(func),
                        args,
                        safety: CallSafety::Inherit,
                    }),
                };
                let target = self.translate_basic_block_id(*target);
                ullbc_ast::TerminatorKind::Assert {
                    assert,
                    target,
                    on_unwind,
                }
            }
            TerminatorKind::FalseEdge {
                real_target,
                imaginary_target: _,
            } => {
                // False edges are used to make the borrow checker a bit conservative.
                // We translate them as Gotos.
                // Also note that they are used in some passes, and not in some others
                // (they are present in mir_promoted, but not mir_optimized).
                let target = self.translate_basic_block_id(*real_target);
                ullbc_ast::TerminatorKind::Goto { target }
            }
            TerminatorKind::FalseUnwind {
                real_target,
                unwind: _,
            } => {
                // We consider this to be a goto
                let target = self.translate_basic_block_id(*real_target);
                ullbc_ast::TerminatorKind::Goto { target }
            }
            TerminatorKind::InlineAsm {
                asm_macro,
                template,
                operands,
                options,
                targets,
                unwind,
                ..
            } => {
                use rustc_ast::ast::InlineAsmOptions as O;
                let kind = match asm_macro {
                    mir::InlineAsmMacro::Asm => AsmKind::Asm,
                    mir::InlineAsmMacro::NakedAsm => AsmKind::NakedAsm,
                };
                let options = AsmOptions {
                    pure: options.contains(O::PURE),
                    nomem: options.contains(O::NOMEM),
                    readonly: options.contains(O::READONLY),
                    preserves_flags: options.contains(O::PRESERVES_FLAGS),
                    noreturn: options.contains(O::NORETURN),
                    nostack: options.contains(O::NOSTACK),
                    att_syntax: options.contains(O::ATT_SYNTAX),
                    may_unwind: options.contains(O::MAY_UNWIND),
                };
                let template = template
                    .iter()
                    .map(|piece| match piece {
                        rustc_ast::ast::InlineAsmTemplatePiece::String(text) => {
                            AsmTemplatePiece::Text(text.to_string().into())
                        }
                        rustc_ast::ast::InlineAsmTemplatePiece::Placeholder {
                            operand_idx,
                            modifier,
                            span,
                        } => AsmTemplatePiece::Placeholder {
                            operand_id: AsmOperandId::from_usize(*operand_idx),
                            modifier: *modifier,
                            span: self.translate_span(span),
                        },
                    })
                    .collect();
                let has_fallthrough = matches!(kind, AsmKind::Asm) && !options.noreturn;
                let translate_reg = |reg: &rustc_target::asm::InlineAsmRegOrRegClass| match reg {
                    rustc_target::asm::InlineAsmRegOrRegClass::Reg(reg) => {
                        AsmRegister::Explicit(reg.name().to_string().into())
                    }
                    rustc_target::asm::InlineAsmRegOrRegClass::RegClass(class) => {
                        AsmRegister::Class(class.name().to_string().into())
                    }
                };
                let operands = operands
                    .iter()
                    .map(|operand| {
                        Ok(match operand {
                            mir::InlineAsmOperand::In { reg, value } => AsmOperand::In {
                                reg: translate_reg(reg),
                                value: self.translate_operand(span, value)?,
                            },
                            mir::InlineAsmOperand::Out { reg, late, place } => AsmOperand::Out {
                                reg: translate_reg(reg),
                                late: *late,
                                place: place
                                    .as_ref()
                                    .map(|place| self.translate_place(span, place))
                                    .transpose()?,
                            },
                            mir::InlineAsmOperand::InOut {
                                reg,
                                late,
                                in_value,
                                out_place,
                            } => AsmOperand::InOut {
                                reg: translate_reg(reg),
                                late: *late,
                                in_value: self.translate_operand(span, in_value)?,
                                out_place: out_place
                                    .as_ref()
                                    .map(|place| self.translate_place(span, place))
                                    .transpose()?,
                            },
                            mir::InlineAsmOperand::Const { value } => {
                                let Operand::Const(value) = self.translate_operand(
                                    span,
                                    &mir::Operand::Constant(value.clone()),
                                )?
                                else {
                                    unreachable!("inline asm const operand is not a constant")
                                };
                                AsmOperand::Const(value)
                            }
                            mir::InlineAsmOperand::SymFn { value } => {
                                let Operand::Const(value) = self.translate_operand(
                                    span,
                                    &mir::Operand::Constant(value.clone()),
                                )?
                                else {
                                    unreachable!("inline asm function symbol is not a constant")
                                };
                                let ConstantExprKind::FnDef(fn_ptr) = value.kind() else {
                                    unreachable!("inline asm function symbol is not a function")
                                };
                                AsmOperand::SymFn(fn_ptr.clone())
                            }
                            mir::InlineAsmOperand::SymStatic { def_id } => {
                                let item = front::translate_item_ref(
                                    &self.frontend_state,
                                    *def_id,
                                    ty::GenericArgs::empty(),
                                );
                                AsmOperand::SymStatic(self.translate_global_decl_ref(span, &item)?)
                            }
                            mir::InlineAsmOperand::Label { target_index } => AsmOperand::Label(
                                BranchId::from_usize(*target_index - usize::from(has_fallthrough)),
                            ),
                        })
                    })
                    .collect::<Result<IndexVec<AsmOperandId, _>, Error>>()?;
                let fallthrough =
                    has_fallthrough.then(|| self.translate_basic_block_id(targets[0]));
                let labels = targets
                    .iter()
                    .skip(usize::from(has_fallthrough))
                    .map(|target| self.translate_basic_block_id(*target))
                    .collect();
                let on_unwind = self.translate_unwind_action(span, unwind)?;
                let asm = Box::new(InlineAsm {
                    kind,
                    template,
                    operands,
                    options,
                });
                ullbc_ast::TerminatorKind::InlineAsm {
                    asm,
                    fallthrough,
                    labels,
                    on_unwind,
                }
            }
            TerminatorKind::CoroutineDrop
            | TerminatorKind::TailCall { .. }
            | TerminatorKind::Yield { .. } => {
                raise_error!(self, span, "Unsupported terminator: {:?}", terminator.kind);
            }
        };

        self.finish_current_block(Terminator::new(span, kind));
        Ok(())
    }

    /// Translate switch targets
    fn translate_switch_targets(
        &mut self,
        span: Span,
        discr: Operand,
        targets: &mir::SwitchTargets,
    ) -> Result<(SwitchData, IndexVec<BranchId, BlockId>), Error> {
        // Convert all the test values to the proper values.
        let otherwise = targets.otherwise();
        let switch_ty = discr.ty();
        let switch_scalar_ty = *switch_ty.as_scalar().unwrap();
        let mut branch_targets: IndexVec<BranchId, BlockId> = IndexVec::new();
        let mut target_to_branch: SeqHashMap<BlockId, BranchId> = SeqHashMap::default();
        let mut switch_branches = Vec::with_capacity(targets.iter().count());

        // Keep the historical true-then-false traversal order for boolean switches.
        let bool_fallback = (switch_scalar_ty == ScalarTy::Bool).then(|| {
            let target = self.translate_basic_block_id(otherwise);
            *target_to_branch
                .entry(target)
                .or_insert_with(|| branch_targets.push(target))
        });

        for (bits, target) in targets.iter() {
            let Some(kind) = ConstantExprKind::from_bits(&switch_scalar_ty, bits) else {
                raise_error!(self, span, "Can't match on type {switch_scalar_ty}")
            };
            let target = self.translate_basic_block_id(target);
            let branch_id = *target_to_branch
                .entry(target)
                .or_insert_with(|| branch_targets.push(target));
            let value = ConstantExpr::new(kind, switch_ty.clone());
            switch_branches.push((value, branch_id));
        }

        let fallback = bool_fallback.unwrap_or_else(|| {
            let target = self.translate_basic_block_id(otherwise);
            *target_to_branch
                .entry(target)
                .or_insert_with(|| branch_targets.push(target))
        });
        let data = SwitchData {
            scrutinee: SwitchScrutinee::Value(discr),
            branches: switch_branches,
            fallback: Some(fallback),
        };
        Ok((data, branch_targets))
    }

    /// Translate a function call statement.
    /// Note that `body` is the body of the function being translated, not of the
    /// function referenced in the function call: we need it in order to translate
    /// the blocks we go to after the function call returns.
    #[allow(clippy::too_many_arguments)]
    fn translate_function_call(
        &mut self,
        span: Span,
        source_info: mir::SourceInfo,
        func: &mir::Operand<'tcx>,
        args: &[front::Spanned<mir::Operand<'tcx>>],
        destination: &mir::Place<'tcx>,
        target: &Option<mir::BasicBlock>,
        unwind: &mir::UnwindAction,
    ) -> Result<TerminatorKind, Error> {
        let tcx = self.tcx;
        let op_ty = func.ty(self.local_decls, tcx);
        // There are two cases, depending on whether this is a "regular"
        // call to a top-level function identified by its id, or if we
        // are using a local function pointer (i.e., the operand is a "move").
        let lval = self.translate_place(span, destination)?;
        let on_unwind = self.translate_unwind_action(span, unwind)?;

        // If we are translating caller locations, replace the call to `intrinsics::caller_location`
        // with the materialized span.
        if self.options.translate_track_caller
            && let ty::FnDef(def_id, _) = *op_ty.kind()
            && tcx.is_rustc_intrinsic(def_id, sym::caller_location)
        {
            let location = self.translate_caller_location(source_info)?;
            let assign = StatementKind::Assign(lval, Rvalue::Use(location, WithRetag::No));
            self.statements.push(Statement::new(span, assign));
            let target = self.translate_basic_block_id(target.unwrap());
            return Ok(TerminatorKind::Goto { target });
        }

        // Translate the function operand.
        let op = self.translate_operand(span, func)?;
        let fn_operand = match op.ty().kind() {
            // The type of the value is one of the singleton types that corresponds to each
            // function, so we statically know which function is getting called.
            TyKind::FnDef(fn_ptr) => {
                let fn_ptr = self.erase_region_binder(fn_ptr.clone());
                FnOperand::Regular(fn_ptr)
            }
            // Otherwise, we're calling a function pointer.
            TyKind::FnPtr(sig) => {
                let regions = RegionArgs::new(
                    sig.regions
                        .map_ref_indexed(|_, _| self.translate_erased_region()),
                );
                FnOperand::Dynamic(Box::new(op), regions)
            }
            _ => raise_error!(
                self,
                span,
                "cannot call a value of type {}",
                op.ty().with_ctx(&self.into_fmt())
            ),
        };
        let mut args = self.translate_arguments(span, args)?;

        if matches!(op_ty.kind(), ty::FnDef(..))
            && let front_op_ty = self.catch_sinto::<_, front::Ty>(span, &op_ty)?
            && let front::TyKind::FnDef(fn_def) = front_op_ty.kind()
            && self.requires_caller_location(&fn_def.item.def_id)
        {
            args.push(self.translate_caller_location(source_info)?);
        }

        let safety = match op_ty.kind() {
            ty::TyKind::FnDef(def_id, generics) => 'safety_fndef: {
                let sig_is_unsafe = tcx.fn_sig(*def_id).skip_binder().safety().is_unsafe();

                // Safe `#[target_feature]` functions still get an unsafe signature, but calling them is safe if
                // the caller enables the same (or implying) features (safety.unsafe-target-feature-call).
                // We also get the inverse: `#[unsafe(force_target_feature)]` functions have a safe signature, but calling
                // them is unsafe if the caller does not enable the feature.
                let attrs = tcx.codegen_fn_attrs(*def_id);
                let caller = self.item_src.def_id().derived_base().as_real_or_promoted();
                let caller_features = caller
                    .map(|caller| tcx.typeck_root_def_id(caller))
                    .filter(|caller| tcx.def_kind(*caller).has_codegen_attrs())
                    .map_or(&[][..], |caller| {
                        &tcx.codegen_fn_attrs(caller).target_features[..]
                    });
                let has_feature =
                    tcx.is_target_feature_call_safe(&attrs.target_features, caller_features);
                if sig_is_unsafe && attrs.safe_target_features && has_feature {
                    break 'safety_fndef CallSafety::Safe;
                } else if !has_feature {
                    break 'safety_fndef CallSafety::Unsafe;
                }

                // Explicitly calling a `Drop` method is unsafe.
                if let Some(trait_id) = tcx.trait_of_assoc(*def_id)
                    && tcx.is_lang_item(trait_id, LangItem::Drop)
                {
                    break 'safety_fndef CallSafety::Unsafe;
                }

                // FIXME(#856) In mono mode, trait decls have no methods, so we track the safety of the function here,
                // and `transform_dyn_trait_calls` moves it into the signature of the called function pointer.
                let mono_dyn_call = self.monomorphize()
                    && tcx.trait_of_assoc(*def_id).is_some()
                    && generics.skip_binder().type_at(0).is_trait();
                if mono_dyn_call {
                    break 'safety_fndef if sig_is_unsafe {
                        CallSafety::Unsafe
                    } else {
                        CallSafety::Safe
                    };
                }

                CallSafety::Inherit
            }
            _ => CallSafety::Inherit,
        };

        let call = Call {
            func: fn_operand,
            args,
            safety,
        };

        let target = match target {
            Some(target) => self.translate_basic_block_id(*target),
            None => {
                let abort = Terminator::new(span, TerminatorKind::UndefinedBehavior);
                let kind = self.kind;
                self.blocks.push(abort.into_block(kind))
            }
        };

        Ok(TerminatorKind::Call {
            call,
            dest: lval,
            target,
            on_unwind,
        })
    }

    /// Returns the value to pass to a `#[track_caller]` callee called at `source_info`.
    fn translate_caller_location(
        &mut self,
        source_info: mir::SourceInfo,
    ) -> Result<Operand, Error> {
        // rustc returns the `caller_location` argument when we should forward our own caller
        // location; we pass `Some(None)` to recognize that case.
        let caller_location = self.caller_location.as_ref().map(|_| None);
        let location_span =
            self.mir_body
                .caller_location_span(source_info, caller_location, self.tcx, Some);
        let span = self.span;
        match location_span {
            None => {
                // The location is dynamically passed, through the implicit caller location arg.
                let ty = self.tcx.caller_location_ty();
                let proof = front::solve_copy(&self.frontend_state, ty).unwrap();
                let proof = self.translate_trait_proof(span, &proof)?.no_bound_vars();
                Ok(Operand::Copy(self.caller_location.clone().unwrap(), proof))
            }
            Some(location_span) => {
                // We statically know the location: create the const.
                let location = self.translate_caller_location_const(span, location_span)?;
                Ok(Operand::Const(location))
            }
        }
    }

    /// Translate a drop terminator
    #[allow(clippy::too_many_arguments)]
    fn translate_drop(
        &mut self,
        span: Span,
        place: &mir::Place<'tcx>,
        target: &mir::BasicBlock,
        unwind: &mir::UnwindAction,
    ) -> Result<TerminatorKind, Error> {
        let place_ty = place.ty(self.local_decls, self.tcx).ty;
        let fn_ptr = self.translate_drop_glue_method_call(span, place_ty)?;
        let place = self.translate_place(span, place)?;
        let target = self.translate_basic_block_id(*target);
        let on_unwind = self.translate_unwind_action(span, unwind)?;

        Ok(TerminatorKind::Drop {
            kind: self.drop_kind,
            place,
            fn_ptr,
            target,
            on_unwind,
        })
    }

    // construct unwind block for the terminators
    fn translate_unwind_action(
        &mut self,
        span: Span,
        unwind: &mir::UnwindAction,
    ) -> Result<BlockId, Error> {
        let unwind_kind = self.kind.further_unwind_kind();
        Ok(match unwind {
            mir::UnwindAction::Continue => {
                assert_eq!(unwind_kind, UnwindKind::Cleanup);
                let unwind_continue = Terminator::new(span, TerminatorKind::UnwindResume);
                self.blocks.push(unwind_continue.into_block(unwind_kind))
            }
            mir::UnwindAction::Unreachable => {
                let abort = Terminator::new(span, TerminatorKind::UndefinedBehavior);
                self.blocks.push(abort.into_block(unwind_kind))
            }
            mir::UnwindAction::Terminate(reason) => {
                let kind = self.translate_unwind_terminate(span, *reason)?;
                let abort = Terminator::new(span, kind);
                self.blocks.push(abort.into_block(unwind_kind))
            }
            mir::UnwindAction::Cleanup(bb) => self.translate_basic_block_id(*bb),
        })
    }

    fn translate_assert_kind(
        &mut self,
        span: Span,
        kind: &mir::AssertKind<mir::Operand<'tcx>>,
    ) -> Result<BuiltinAssertKind, Error> {
        match kind {
            mir::AssertKind::BoundsCheck { len, index } => {
                let len = self.translate_operand(span, len)?;
                let index = self.translate_operand(span, index)?;
                Ok(BuiltinAssertKind::BoundsCheck { len, index })
            }
            mir::AssertKind::Overflow(binop, left, right) => {
                let binop = self.translate_binaryop_kind(span, *binop)?;
                let left = self.translate_operand(span, left)?;
                let right = self.translate_operand(span, right)?;
                Ok(BuiltinAssertKind::Overflow(binop, left, right))
            }
            mir::AssertKind::OverflowNeg(operand) => {
                let operand = self.translate_operand(span, operand)?;
                Ok(BuiltinAssertKind::OverflowNeg(operand))
            }
            mir::AssertKind::DivisionByZero(operand) => {
                let operand = self.translate_operand(span, operand)?;
                Ok(BuiltinAssertKind::DivisionByZero(operand))
            }
            mir::AssertKind::RemainderByZero(operand) => {
                let operand = self.translate_operand(span, operand)?;
                Ok(BuiltinAssertKind::RemainderByZero(operand))
            }
            mir::AssertKind::MisalignedPointerDereference { required, found } => {
                let required = self.translate_operand(span, required)?;
                let found = self.translate_operand(span, found)?;
                Ok(BuiltinAssertKind::MisalignedPointerDereference { required, found })
            }
            mir::AssertKind::NullPointerDereference => {
                Ok(BuiltinAssertKind::NullPointerDereference)
            }
            mir::AssertKind::NullReferenceConstructed => {
                Ok(BuiltinAssertKind::NullReferenceCreated)
            }
            mir::AssertKind::InvalidEnumConstruction(operand) => {
                let operand = self.translate_operand(span, operand)?;
                Ok(BuiltinAssertKind::InvalidEnumConstruction(operand))
            }
            mir::AssertKind::ResumedAfterReturn(..) => Ok(BuiltinAssertKind::ResumedAfterReturn),
            mir::AssertKind::ResumedAfterPanic(..) => Ok(BuiltinAssertKind::ResumedAfterPanic),
            mir::AssertKind::ResumedAfterDrop(..) => Ok(BuiltinAssertKind::ResumedAfterDrop),
        }
    }

    fn translate_unwind_terminate(
        &mut self,
        span: Span,
        reason: mir::UnwindTerminateReason,
    ) -> Result<TerminatorKind, Error> {
        let def_id = self
            .tcx
            .require_lang_item(reason.lang_item(), rustc_span::DUMMY_SP);
        let item =
            front::translate_item_ref(&self.frontend_state, def_id, ty::GenericArgs::empty());
        let fun_ref = self.translate_item(span, &item)?;
        let reason = match reason {
            mir::UnwindTerminateReason::Abi => UnwindTerminateReason::Abi,
            mir::UnwindTerminateReason::InCleanup => UnwindTerminateReason::InCleanup,
        };
        Ok(TerminatorKind::UnwindTerminate(reason, fun_ref))
    }

    /// Evaluate function arguments in a context, and return the list of computed
    /// values.
    fn translate_arguments(
        &mut self,
        span: Span,
        args: &[front::Spanned<mir::Operand<'tcx>>],
    ) -> Result<Vec<Operand>, Error> {
        let mut t_args: Vec<Operand> = Vec::new();
        for arg in args.iter().map(|x| &x.node) {
            // Translate
            let op = self.translate_operand(span, arg)?;
            t_args.push(op);
        }
        Ok(t_args)
    }
}

impl<'a> IntoFormatter for &'a BodyTransCtx<'_, '_, '_> {
    type C = FmtCtx<'a>;
    fn into_fmt(self) -> Self::C {
        FmtCtx {
            local_names: Some(Cow::Owned(compute_local_names(&self.locals))),
            ..self.i_ctx.into_fmt()
        }
    }
}
