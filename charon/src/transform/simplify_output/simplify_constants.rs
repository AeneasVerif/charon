//! The MIR constant expressions lead to a lot of duplication: there are
//! for instance constant ADTs which duplicate the "regular" aggregated
//! ADTs in the operands, constant references, etc. This reduces the number
//! of cases to handle and eases the function translation in Aeneas.
//!
//! This pass removes all those occurrences, leaving only primitive constant expressions. It does
//! so by introducing intermediate statements.
//!
//! A small remark about the intermediate statements we introduce for the globals:
//! we do so because, when evaluating the code in "concrete" mode, it allows to
//! handle the globals like function calls.

use std::sync::Mutex;

use itertools::Itertools;
use rustc_hash::FxHashMap;

use crate::transform::ctx::{BodyTransformCtx, UllbcPass, UllbcStatementTransformCtx};
use crate::transform::{CowBox, TransformCtx};
use crate::ullbc_ast::*;

pub struct Transform {
    /// Count of `PromotedConst` items per parent item name, precomputed once before the pass
    /// runs so `new_promoted_global` does not rescan `all_item_names()` on every call.
    promoted_counts: Mutex<FxHashMap<Name, usize>>,
}

impl Transform {
    pub fn new(ctx: &TransformCtx) -> CowBox<dyn UllbcPass> {
        let mut promoted_counts = FxHashMap::default();
        if !ctx.options.raw_consts {
            for (_, n) in ctx.translated.all_item_names() {
                if matches!(
                    n.last(),
                    Some(PathElem::Builtin(BuiltinPathElem::PromotedConst, _))
                ) && let Some(parent) = n.parent()
                {
                    *promoted_counts.entry(parent.clone()).or_insert(0) += 1;
                }
            }
        }
        CowBox::Owned(Box::new(Self {
            promoted_counts: Mutex::new(promoted_counts),
        }))
    }

    /// Add a global holding `value`, named like the promoted constants of the current item, and return its place.
    /// `ptr_metadata` is the metadata of pointers to the global.
    fn new_promoted_global(
        &self,
        ctx: &mut UllbcStatementTransformCtx<'_>,
        value: ConstantExpr,
        ptr_metadata: ConstantExpr,
    ) -> GlobalDeclRef {
        let krate = &mut ctx.ctx.translated;
        let id = ItemId::Fun(*ctx.def_id);
        let mut name = krate.item_name(id).clone();
        let promoted_count = {
            let mut counts = self.promoted_counts.lock().unwrap();
            let count = counts.entry(name.clone()).or_insert(0);
            let current = *count;
            *count += 1;
            current
        };
        let disambiguator = Disambiguator::new(promoted_count);
        name.push(PathElem::Builtin(
            BuiltinPathElem::PromotedConst,
            disambiguator,
        ));
        let ty = value.ty().clone();
        let id = krate.global_decls.push_with(|def_id| GlobalDecl {
            def_id,
            item_meta: ItemMeta::dummy_public(
                ctx.span,
                name.clone(),
                true,
                ItemOpacity::Transparent,
            ),
            generics: GenericParams::empty(),
            ty: ty.clone(),
            size: Size::from_expr(SizeExpr::size_of(&ty)),
            align: Size::from_expr(SizeExpr::align_of(&ty)),
            ptr_metadata,
            src: GlobalSource::Normal,
            global_kind: GlobalKind::AnonConst,
            value,
        });
        GlobalDeclRef {
            id,
            generics: Box::new(GenericArgs::empty()),
        }
    }

    /// If the constant value is a constant ADT, push `Assign::Aggregate` statements
    /// to the vector of statements, that bind new variables to the ADT parts and
    /// the variable assigned to the complete ADT.
    ///
    /// Goes fom e.g. `f(T::A(x, y))` to `let a = T::A(x, y); f(a)`.
    /// The function is recursively called on the aggregate fields (e.g. here x and y).
    fn transform_constant_expr(
        &self,
        ctx: &mut UllbcStatementTransformCtx<'_>,
        mut val: ConstantExpr,
    ) -> Operand {
        let rval = match val.kind() {
            ConstantExprKind::Global(global_ref) => {
                return Operand::Read(Place::new_global(global_ref.clone(), val.ty().clone()));
            }
            ConstantExprKind::PtrNoProvenance(ptr) => {
                let usize_ty = Ty::mk_usize();
                let ptr_usize =
                    ConstantExprKind::Integer(IntegerValue::Unsigned(UIntTy::Usize, *ptr));
                let cast = UnOp::Cast(CastKind::RawPtr(val.ty().clone()));
                Rvalue::UnaryOp(cast, Operand::Const(ConstantExpr::new(ptr_usize, usize_ty)))
            }
            cexpr @ (ConstantExprKind::Ref(gplace, metadata)
            | ConstantExprKind::Ptr(_, gplace, metadata)) => {
                let rk = cexpr.as_ptr().map(|(rk, _, _)| *rk);
                let bval_is_sized = gplace.ty.get_ptr_metadata(ctx.get_crate()).is_none();

                // Peel off the projections, from the outermost one.
                let mut projs = vec![];
                let mut base = gplace;
                while let GlobalPlaceKind::Projection(sub, proj) = &base.kind {
                    projs.push((proj, &base.ty));
                    base = sub;
                }
                let mut place = match &base.kind {
                    // We view a vtable at type `()`, so we go through a pointer cast.
                    GlobalPlaceKind::Global(GlobalProvenance::Global(global_ref))
                        if let Some(decl) = ctx.ctx.translated.global_decls.get(global_ref.id)
                            && matches!(decl.src, GlobalSource::VTableInstance { .. }) =>
                    {
                        let decl_ty = decl.ty.clone().substitute(&global_ref.generics);
                        let vtable = Place::new_global(global_ref.clone(), decl_ty);
                        let vtable_ptr = ctx.raw_borrow_to_new_var(vtable, RefKind::Shared, None);
                        let ptr_ty = TyKind::RawPtr(base.ty.clone(), RefKind::Shared).into_ty();
                        let cast = UnOp::Cast(CastKind::RawPtr(ptr_ty.clone()));
                        let rval = Rvalue::UnaryOp(cast, Operand::Move(vtable_ptr));
                        ctx.rval_to_place(rval, ptr_ty).deref()
                    }
                    GlobalPlaceKind::Global(GlobalProvenance::Global(global_ref)) => {
                        Place::new_global(global_ref.clone(), base.ty.clone())
                    }
                    GlobalPlaceKind::Global(GlobalProvenance::Function(fn_ptr, fn_ptr_ty)) => {
                        let fn_ptr = ConstantExpr::new(
                            ConstantExprKind::FnPtr(fn_ptr.clone()),
                            fn_ptr_ty.clone(),
                        );
                        let fn_ptr = self.transform_constant_expr(ctx, fn_ptr);
                        let ptr_ty = TyKind::RawPtr(base.ty.clone(), RefKind::Shared).into_ty();
                        let cast = UnOp::Cast(CastKind::RawPtr(ptr_ty.clone()));
                        ctx.rval_to_place(Rvalue::UnaryOp(cast, fn_ptr), ptr_ty)
                            .deref()
                    }
                    GlobalPlaceKind::Global(GlobalProvenance::TypeId(_)) => {
                        let kind = ConstantExprKind::Opaque("pointer into a `TypeId`".into());
                        return Operand::Const(ConstantExpr::new(kind, val.ty().clone()));
                    }
                    GlobalPlaceKind::Projection(..) => unreachable!(),
                    // A local can't be unsized, so we put it in a new global
                    GlobalPlaceKind::Value(bval) if !bval_is_sized => {
                        let meta = match metadata.as_ref().unwrap() {
                            UnsizingMetadata::Length(meta) | UnsizingMetadata::VTable(_, meta) => {
                                meta
                            }
                            UnsizingMetadata::VTableUpcast(..)
                            | UnsizingMetadata::CoerceUnsizedClause(..)
                            | UnsizingMetadata::UnsizeClause(..) => {
                                unreachable!("unexpected const metadata")
                            }
                        };
                        let global_ref = self.new_promoted_global(ctx, bval.clone(), meta.clone());
                        Place::new_global(global_ref, bval.ty().clone())
                    }
                    GlobalPlaceKind::Value(bval) => {
                        // Recurse on the borrowed value
                        let bval = self.transform_constant_expr(ctx, bval.clone());

                        // Evaluate the referenced value
                        let bval_ty = bval.ty().clone();
                        ctx.rval_to_place(Rvalue::Use(bval, WithRetag::No), bval_ty)
                    }
                };
                for (proj, proj_ty) in projs.into_iter().rev() {
                    let op = |n: IntegerValue| Box::new(Operand::Const(n.to_constant()));
                    let proj = match *proj {
                        ConstProjectionElem::Field(variant_id, field_id) => {
                            ProjectionElem::Field(variant_id, field_id)
                        }
                        ConstProjectionElem::Index(i) => ProjectionElem::Index {
                            offset: op(i),
                            from_end: false,
                        },
                        ConstProjectionElem::Subslice { from, to } => ProjectionElem::Subslice {
                            from: op(from),
                            to: op(to),
                            from_end: false,
                        },
                        ConstProjectionElem::Offset {
                            count,
                            ref ty,
                            in_bounds,
                            ref pointee_is_sized,
                        } => ctx.offset_projection(
                            *op(count),
                            ty.as_ref(),
                            in_bounds,
                            proj_ty.clone(),
                            pointee_is_sized.clone(),
                        ),
                    };
                    place = place.project(proj, proj_ty.clone());
                }
                // A sized place is unsized after being borrowed, if there's metadata.
                let mut rval = match (rk, metadata.clone().filter(|_| bval_is_sized)) {
                    // Borrow the place.
                    (None, None) => ctx.borrow(place, BorrowKind::Shared),
                    (Some(rk), None) => ctx.raw_borrow(place, rk),
                    // Unsizing borrow.
                    (None, Some(metadata)) => {
                        let sized_ref = ctx.borrow_to_new_var(place, BorrowKind::Shared, None);
                        Rvalue::UnaryOp(
                            UnOp::Cast(CastKind::Unsize(
                                val.ty().clone(),
                                metadata,
                                MetadataPath::new(),
                            )),
                            Operand::Move(sized_ref),
                        )
                    }
                    (Some(rk), Some(metadata)) => {
                        let sized_raw_ref = ctx.raw_borrow_to_new_var(place, rk, None);
                        Rvalue::UnaryOp(
                            UnOp::Cast(CastKind::Unsize(
                                val.ty().clone(),
                                metadata,
                                MetadataPath::new(),
                            )),
                            Operand::Move(sized_raw_ref),
                        )
                    }
                };
                // The metadata of an unsized global may be a vtable reference, which we lower too.
                if let Rvalue::Ref { ptr_metadata, .. } | Rvalue::RawPtr { ptr_metadata, .. } =
                    &mut rval
                {
                    self.transform_operand(ctx, ptr_metadata);
                }
                rval
            }
            ConstantExprKind::Adt(..) if val.ty().is_unit() => {
                // Keep unit constants to avoid adding countless unit locals.
                return Operand::Const(val);
            }
            ConstantExprKind::Adt(variant, fields) => {
                let fields = fields
                    .iter()
                    .cloned()
                    .map(|x| self.transform_constant_expr(ctx, x))
                    .collect();

                // Build an `Aggregate` rvalue.
                let tref = val.ty().kind().as_adt().unwrap();
                let aggregate_kind = AggregateKind::Adt(tref.clone(), *variant, None);
                Rvalue::Aggregate(aggregate_kind, fields)
            }
            ConstantExprKind::Array(fields)
                if let TyKind::Array(ty, _, ty_is_sized) = val.ty().kind() =>
            {
                let fields = fields
                    .iter()
                    .cloned()
                    .map(|x| self.transform_constant_expr(ctx, x))
                    .collect_vec();
                let len = ConstantExpr::mk_usize(fields.len() as u128);
                Rvalue::Aggregate(
                    AggregateKind::Array(ty.clone(), len, ty_is_sized.clone()),
                    fields,
                )
            }
            ConstantExprKind::Cast(value, kind) => {
                let value = self.transform_constant_expr(ctx, value.clone());
                if let TyKind::Ref(_, pointee, rk) = val.ty().kind() {
                    // Cast to the corresponding raw pointer, then reborrow it as a reference.
                    let raw_ty = TyKind::RawPtr(pointee.clone(), *rk).into_ty();
                    let mut kind = kind.clone();
                    match &mut kind {
                        CastKind::RawPtr(tgt) | CastKind::Unsize(tgt, ..) => *tgt = raw_ty.clone(),
                        _ => unreachable!("unexpected cast to a reference: {kind:?}"),
                    }
                    let raw_ptr =
                        ctx.rval_to_place(Rvalue::UnaryOp(UnOp::Cast(kind), value), raw_ty);
                    ctx.borrow(raw_ptr.deref(), (*rk).into())
                } else {
                    Rvalue::UnaryOp(UnOp::Cast(kind.clone()), value)
                }
            }
            ConstantExprKind::VTableRef(tref)
                if let Some(vtable_ref) = tref.vtable_ref(&ctx.ctx.translated)
                    && let TyKind::Ref(_, vtable_ty, _) = val.ty().kind() =>
            {
                let inner = GlobalPlace::new_global(vtable_ref.clone(), vtable_ty.clone());
                val.with_contents_mut(|kind, _| *kind = ConstantExprKind::Ref(inner, None));
                // Normalize further into a place access.
                return self.transform_constant_expr(ctx, val);
            }
            _ => return Operand::Const(val),
        };
        Operand::Move(ctx.rval_to_place(rval, val.ty().clone()))
    }

    fn transform_operand(&self, ctx: &mut UllbcStatementTransformCtx<'_>, op: &mut Operand) {
        // Transform the constant operands (otherwise do nothing)
        take_mut::take(op, |op| {
            if let Operand::Const(val) = op {
                self.transform_constant_expr(ctx, val)
            } else {
                op
            }
        })
    }
}

impl UllbcPass for Transform {
    fn should_run(&self, options: &crate::options::TranslateOptions) -> bool {
        !options.raw_consts
    }

    fn transform_function(&self, ctx: &mut TransformCtx, fun_decl: &mut FunDecl) {
        fun_decl.transform_ullbc_statements(ctx, |ctx, st| {
            let assigns_const = matches!(
                st.kind,
                StatementKind::Assign(_, Rvalue::Use(Operand::Const(_), _))
            );
            st.kind
                .dyn_visit_in_body_mut(|op: &mut Operand| self.transform_operand(ctx, op));
            // If we turned `x = const c` into `tmp = rval; x = move tmp`, assign `rval` directly.
            if assigns_const
                && let StatementKind::Assign(_, rval) = &mut st.kind
                && let Rvalue::Use(Operand::Move(tmp), _) = rval
                && let Some(last) = ctx.statements.last()
                && let StatementKind::Assign(last_dest, last_rval) = &last.kind
                && last_dest == tmp
            {
                *rval = last_rval.clone();
                ctx.statements.pop();
            }
        });
        fun_decl.transform_ullbc_terminators(ctx, |ctx, term| {
            term.kind
                .dyn_visit_in_body_mut(|op: &mut Operand| self.transform_operand(ctx, op));
        });
        if let Some(body) = fun_decl.body.as_unstructured_mut() {
            for block in body.body.iter_mut() {
                // Normalize unit constants into unit aggregates.
                block.dyn_visit_in_body_mut(|rvalue: &mut Rvalue| {
                    take_mut::take(rvalue, |rvalue| match rvalue {
                        Rvalue::Use(Operand::Const(e), _)
                            if e.kind().is_adt() && e.ty().is_unit() =>
                        {
                            Rvalue::unit_value()
                        }
                        _ => rvalue,
                    });
                });
            }
        }
    }
}
