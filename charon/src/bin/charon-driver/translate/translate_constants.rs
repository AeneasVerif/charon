//! Functions to translate constants to LLBC.
use crate::frontend as front;
use itertools::Itertools;
use rustc_middle::ty;

use super::translate_ctx::*;
use charon_lib::ast::*;

impl<'tcx, 'ctx> ItemTransCtx<'tcx, 'ctx> {
    fn translate_constant_literal_to_constant_expr_kind(
        &mut self,
        v: &front::ConstantLiteral,
    ) -> Result<ConstantExprKind, Error> {
        Ok(match v {
            front::ConstantLiteral::ByteStr(bs) => ConstantExprKind::ByteStr(bs.clone()),
            front::ConstantLiteral::Str(str) => ConstantExprKind::Str(str.clone()),
            front::ConstantLiteral::Char(c) => ConstantExprKind::Char(*c),
            front::ConstantLiteral::Bool(b) => ConstantExprKind::Bool(*b),
            front::ConstantLiteral::Int(i) => {
                use crate::frontend::ConstantInt;
                let scalar = match i {
                    ConstantInt::Int(v, int_type) => {
                        let ty = Self::translate_frontend_int_ty(int_type);
                        IntegerValue::Signed(ty, *v)
                    }
                    ConstantInt::Uint(v, uint_type) => {
                        let ty = Self::translate_frontend_uint_ty(uint_type);
                        IntegerValue::Unsigned(ty, *v)
                    }
                };
                ConstantExprKind::Integer(scalar)
            }
            front::ConstantLiteral::Float(value, bits, float_type) => {
                let value = value.clone();
                let bits = *bits;
                let ty = match float_type {
                    front::FloatTy::F16 => FloatTy::F16,
                    front::FloatTy::F32 => FloatTy::F32,
                    front::FloatTy::F64 => FloatTy::F64,
                    front::FloatTy::F128 => FloatTy::F128,
                };
                ConstantExprKind::Float(FloatValue { value, bits, ty })
            }
            front::ConstantLiteral::PtrNoProvenance(v) => {
                return Ok(ConstantExprKind::PtrNoProvenance(*v));
            }
        })
    }

    fn translate_constant_byte(
        &mut self,
        span: Span,
        b: &front::ConstantByte<'tcx>,
    ) -> Result<Byte, Error> {
        Ok(match b {
            front::ConstantByte::Uninit => Byte::Uninit,
            front::ConstantByte::Value(v) => Byte::Value(*v),
            front::ConstantByte::Provenance(prov, offset, i) => {
                Byte::Provenance(Box::new(PointerFragment {
                    provenance: self.translate_provenance(span, prov)?,
                    offset: IntegerValue::mk_usize(*offset as u128),
                    index: *i,
                }))
            }
        })
    }

    fn translate_provenance(
        &mut self,
        span: Span,
        prov: &front::ConstantByteProvenance<'tcx>,
    ) -> Result<GlobalProvenance, Error> {
        Ok(match prov {
            front::ConstantByteProvenance::Global(item) => {
                GlobalProvenance::Global(self.translate_global_decl_ref(span, item)?)
            }
            front::ConstantByteProvenance::Function(target, fn_ptr_ty) => {
                let fn_ptr = self.translate_bound_fn_ptr_target(span, target)?;
                GlobalProvenance::Function(
                    self.erase_region_binder(fn_ptr),
                    self.translate_ty(span, fn_ptr_ty)?,
                )
            }
            front::ConstantByteProvenance::TypeId(ty) => {
                GlobalProvenance::TypeId(self.translate_ty(span, ty)?)
            }
            front::ConstantByteProvenance::VTable(proof) => {
                match self.translate_vtable_instance_const(span, proof)?.kind() {
                    ConstantExprKind::Ref(vtable, None)
                        if let GlobalPlaceKind::Global(prov) = &vtable.kind =>
                    {
                        prov.clone()
                    }
                    _ => raise_error!(self, span, "vtable without a global"),
                }
            }
        })
    }

    /// The function pointed to by a function pointer.
    fn translate_bound_fn_ptr_target(
        &mut self,
        span: Span,
        target: &front::FnPtrTarget<'tcx>,
    ) -> Result<RegionBinder<FnPtr>, Error> {
        Ok(match target {
            front::FnPtrTarget::Fn { item, reified } => {
                if *reified && self.options.translate_track_caller {
                    let shim = item.make_derived(
                        self.frontend_state_with_id(),
                        front::DerivedItemKind::ReifyShim,
                    );
                    self.translate_bound_fn_ptr(span, &shim)?
                } else {
                    self.translate_bound_fn_ptr(span, item)?
                }
            }
            front::FnPtrTarget::ClosureAsFn(closure) => self
                .translate_stateless_closure_as_fn_ref(span, closure)?
                .map(FnPtr::from),
        })
    }

    /// Translate a constant expression.
    pub(crate) fn translate_constant_expr(
        &mut self,
        span: Span,
        v: &front::ConstantExpr<'tcx>,
    ) -> Result<ConstantExpr, Error> {
        let ty = self.translate_ty(span, &v.ty)?;
        let kind = match v.kind.as_ref() {
            front::ConstantExprKind::Literal(lit) => {
                self.translate_constant_literal_to_constant_expr_kind(lit)?
            }
            front::ConstantExprKind::Adt { kind, fields } => {
                let fields: IndexVec<FieldId, ConstantExpr> = fields
                    .iter()
                    .map(|f| self.translate_constant_expr(span, &f.value))
                    .try_collect()?;
                use crate::frontend::VariantKind;
                let vid = if let VariantKind::Enum { index, .. } = *kind {
                    Some(self.translate_variant_id(index))
                } else {
                    None
                };
                ConstantExprKind::Adt(vid, fields)
            }
            front::ConstantExprKind::Array { fields } => {
                let fields: Vec<ConstantExpr> = fields
                    .iter()
                    .map(|x| self.translate_constant_expr(span, x))
                    .try_collect()?;

                if let TyKind::Array(_, count, value_is_sized) = ty.kind()
                    && fields.len() >= 2
                    && let Ok(value) = fields.iter().dedup().exactly_one()
                {
                    ConstantExprKind::Repeat {
                        value: value.clone(),
                        count: count.clone(),
                        value_is_sized: value_is_sized.clone(),
                    }
                } else {
                    ConstantExprKind::Array(fields)
                }
            }
            front::ConstantExprKind::Repeat { value } => {
                let TyKind::Array(_, count, value_is_sized) = ty.kind() else {
                    unreachable!("Unexpected type for a repeat constant: {ty:?}")
                };
                ConstantExprKind::Repeat {
                    value: self.translate_constant_expr(span, value)?,
                    count: count.clone(),
                    value_is_sized: value_is_sized.clone(),
                }
            }
            front::ConstantExprKind::Tuple { fields } => {
                let fields: IndexVec<FieldId, ConstantExpr> = fields
                    .iter()
                    .map(|f| self.translate_constant_expr(span, f))
                    .try_collect()?;
                ConstantExprKind::Adt(None, fields)
            }
            front::ConstantExprKind::NamedGlobal(item) => match &item.in_trait {
                Some(trait_proof) => {
                    let trait_ref = self.translate_trait_proof(span, trait_proof)?.erase();
                    // Trait consts can't have their own generics.
                    assert!(item.generic_args.is_empty());
                    let const_id =
                        self.translate_assoc_const_id(trait_ref.trait_id(), &item.def_id)?;
                    ConstantExprKind::TraitConst(trait_ref, const_id)
                }
                None => {
                    let global_ref = self.translate_global_decl_ref(span, item)?;
                    ConstantExprKind::Global(global_ref)
                }
            },
            front::ConstantExprKind::Ptr {
                base,
                projections,
                metadata,
            } => {
                let mut place = match base {
                    front::ConstantPtrBase::Global(prov, base_ty) => GlobalPlace {
                        kind: GlobalPlaceKind::Global(self.translate_provenance(span, prov)?),
                        ty: self.translate_ty(span, base_ty)?,
                    },
                    front::ConstantPtrBase::Value(arg) => {
                        GlobalPlace::new_value(self.translate_constant_expr(span, arg)?)
                    }
                };
                for (proj, proj_ty) in projections {
                    let proj = match *proj {
                        front::ConstantProjectionElem::Field(variant, field) => {
                            ConstProjectionElem::Field(
                                variant.map(|v| self.translate_variant_id(v)),
                                self.translate_field_id(field),
                            )
                        }
                        front::ConstantProjectionElem::Index(i) => {
                            ConstProjectionElem::Index(IntegerValue::mk_usize(i as u128))
                        }
                        front::ConstantProjectionElem::Subslice { from, to } => {
                            ConstProjectionElem::Subslice {
                                from: IntegerValue::mk_usize(from as u128),
                                to: IntegerValue::mk_usize(to as u128),
                            }
                        }
                        front::ConstantProjectionElem::Offset {
                            count,
                            ref ty,
                            in_bounds,
                            ref pointee_is_sized,
                        } => ConstProjectionElem::Offset {
                            count: IntegerValue::Signed(IntTy::Isize, count as i128),
                            ty: ty
                                .as_ref()
                                .map(|ty| self.translate_ty(span, ty))
                                .transpose()?,
                            in_bounds,
                            pointee_is_sized: self
                                .options
                                .hide_marker_traits
                                .then_some(self.translate_trait_proof(span, pointee_is_sized))
                                .transpose()?
                                .map(|p| p.no_bound_vars()),
                        },
                    };
                    place = place.project(proj, self.translate_ty(span, proj_ty)?);
                }
                let metadata = metadata
                    .as_ref()
                    .map(|metadata| self.translate_unsizing_metadata(span, metadata))
                    .transpose()?;
                match ty.kind() {
                    TyKind::RawPtr(_, rk) => ConstantExprKind::Ptr(*rk, place, metadata),
                    _ => ConstantExprKind::Ref(place, metadata),
                }
            }
            front::ConstantExprKind::PtrCast(ptr, metadata) => {
                let ptr = self.translate_constant_expr(span, ptr)?;
                let kind = if let Some(metadata) = metadata {
                    let metadata = self.translate_unsizing_metadata(span, metadata)?;
                    CastKind::Unsize(ty.clone(), metadata, MetadataPath::new())
                } else {
                    CastKind::RawPtr(ty.clone())
                };
                ConstantExprKind::Cast(ptr, kind)
            }
            front::ConstantExprKind::ConstRef { id } => {
                match self.lookup_const_generic_var(span, id) {
                    Ok(var) => ConstantExprKind::Var(var),
                    Err(err) => ConstantExprKind::Opaque(err.msg),
                }
            }
            front::ConstantExprKind::FnDef(item) => {
                let fn_ptr = self.translate_fn_ptr(span, item)?;
                ConstantExprKind::FnDef(fn_ptr)
            }
            front::ConstantExprKind::FnPtr(target) => {
                let source_ty = match target {
                    front::FnPtrTarget::Fn { item, .. } => {
                        let sig = item.fn_sig(self.frontend_state_with_id());
                        TyKind::FnPtr(self.translate_poly_fun_sig(span, &sig)?).into_ty()
                    }
                    front::FnPtrTarget::ClosureAsFn(closure) => {
                        let args = closure.item.rustc_args(self.frontend_state_with_id());
                        let sig = front::closure_sig(self.tcx, args.as_closure());
                        let rustc_fn_ptr = ty::Ty::new_fn_ptr(self.tcx, sig);
                        self.translate_rustc_ty(span, &rustc_fn_ptr)?
                    }
                };
                let fn_ptr = self.translate_bound_fn_ptr_target(span, target)?;
                let fn_def = ConstantExpr::new(
                    ConstantExprKind::FnDef(self.erase_region_binder(fn_ptr.clone())),
                    TyKind::FnDef(fn_ptr).into_ty(),
                );
                let kind = ConstantExprKind::Cast(fn_def, CastKind::FnDefToFnPtr);
                let (TyKind::FnPtr(source), TyKind::FnPtr(target)) = (source_ty.kind(), ty.kind())
                else {
                    unreachable!("expected function pointer types")
                };
                if source.skip_binder.is_unsafe != target.skip_binder.is_unsafe {
                    ConstantExprKind::Cast(
                        ConstantExpr::new(kind, source_ty),
                        CastKind::FnPtrToUnsafe,
                    )
                } else {
                    kind
                }
            }
            front::ConstantExprKind::TypeId(ty) => {
                ConstantExprKind::TypeId(self.translate_ty(span, ty)?)
            }
            front::ConstantExprKind::Memory(bytes) => {
                let bytes: Vec<Byte> = bytes
                    .iter()
                    .map(|b| self.translate_constant_byte(span, b))
                    .try_collect()?;
                ConstantExprKind::RawMemory(bytes)
            }
            front::ConstantExprKind::Todo(msg) => {
                register_error!(self, span, "Unsupported constant: {:?}", msg);
                ConstantExprKind::Opaque(msg.into())
            }
        };

        Ok(ConstantExpr::new(kind, ty))
    }

    pub(crate) fn translate_ty_constant_expr(
        &mut self,
        span: Span,
        c: &ty::Const<'tcx>,
    ) -> Result<ConstantExpr, Error> {
        let c = self.catch_sinto(span, c)?;
        self.translate_constant_expr(span, &c)
    }
}
