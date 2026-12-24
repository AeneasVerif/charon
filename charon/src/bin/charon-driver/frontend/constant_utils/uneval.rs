//! Translate constants to the frontend: type-system constants, and the values read by `rustc_const_uneval`.
use super::*;
use annotate_snippets::Level;
use rustc_const_uneval::{AllocTarget, Byte, ConstReader, PtrTarget, ReadError};
use rustc_middle::ty;

#[tracing::instrument(level = "trace", skip(s))]
fn scalar_int_to_constant_literal<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    x: rustc_middle::ty::ScalarInt,
    ty: rustc_middle::ty::Ty<'tcx>,
) -> ConstantLiteral {
    match ty.kind() {
        ty::Char => ConstantLiteral::Char(
            char::try_from(x).expect("scalar_int_to_constant_literal: expected a char"),
        ),
        ty::Bool => ConstantLiteral::Bool(
            x.try_to_bool()
                .expect("scalar_int_to_constant_literal: expected a bool"),
        ),
        ty::Int(kind) => {
            let v = x.to_int(x.size());
            ConstantLiteral::Int(ConstantInt::Int(v, kind.sinto(s)))
        }
        ty::Uint(kind) => {
            let v = x.to_uint(x.size());
            ConstantLiteral::Int(ConstantInt::Uint(v, kind.sinto(s)))
        }
        ty::Float(kind) => {
            let v = x.to_bits_unchecked();
            bits_and_type_to_float_constant_literal(v, kind.sinto(s))
        }
        _ => unreachable!("not a literal type: {ty:?}"),
    }
}

/// Converts a bit-representation of a float of type `ty` to a constant literal
fn bits_and_type_to_float_constant_literal(bits: u128, ty: FloatTy) -> ConstantLiteral {
    use rustc_apfloat::{Float, ieee};
    let string = match &ty {
        FloatTy::F16 => ieee::Half::from_bits(bits).to_string(),
        FloatTy::F32 => ieee::Single::from_bits(bits).to_string(),
        FloatTy::F64 => ieee::Double::from_bits(bits).to_string(),
        FloatTy::F128 => ieee::Quad::from_bits(bits).to_string(),
    };
    ConstantLiteral::Float(string, bits, ty)
}

impl<'tcx, S: UnderOwnerState<'tcx>> SInto<S, ConstantExpr<'tcx>> for ty::Const<'tcx> {
    #[tracing::instrument(level = "trace", skip(s))]
    fn sinto(&self, s: &S) -> ConstantExpr<'tcx> {
        let tcx = s.base().tcx;
        let span = rustc_span::DUMMY_SP;
        match self.kind() {
            ty::ConstKind::Param(p) => {
                let ty = p.find_const_ty_from_env(s.param_env());
                let kind = ConstantExprKind::ConstRef { id: p.sinto(s) };
                ConstantExpr::new(kind, ty.sinto(s))
            }
            ty::ConstKind::Alias(_, ucv) => {
                let def = match ucv.kind {
                    ty::AliasConstKind::Projection { def_id: def }
                    | ty::AliasConstKind::InherentImpl { def_id: def }
                    | ty::AliasConstKind::Free { def_id: def }
                    | ty::AliasConstKind::Anon { def_id: def } => def,
                    ty::AliasConstKind::InherentSelf { .. } => {
                        // Normalization replaces `InherentSelf` with its value
                        let msg = format!("unnormalized constant: {self:?}");
                        s.raise(Level::ERROR, span, msg.clone());
                        let ty = Ty::new(s, TyKind::Error);
                        return ConstantExpr::new(ConstantExprKind::Todo(msg), ty);
                    }
                };
                let src = ConstSource::TyConst(ucv);
                if s.base().options.inline_anon_consts
                    // Rustc hoists inline `const {}` blocks and constant expressions into
                    // separate `AnonConst` items. This is internal to rustc, so we prefer inlining
                    // their value.
                    && matches!(tcx.def_kind(def), rustc_hir::def::DefKind::AnonConst)
                    && let Some(val) = read_const(s, tcx.def_span(def), src, ReadMode::Structured)
                {
                    val
                } else {
                    let item = translate_item_ref(s, def, ucv.args);
                    let kind = ConstantExprKind::NamedGlobal(item);
                    let ty = tcx.type_of(def).instantiate(tcx, ucv.args);
                    let ty = normalize(tcx, s.typing_env(), ty);
                    ConstantExpr::new(kind, ty.sinto(s))
                }
            }
            ty::ConstKind::Value(val) => val.sinto(s),
            _ => {
                let msg = format!("unexpected constant kind: {self:?}");
                s.raise(Level::ERROR, span, msg.clone());
                let ty = Ty::new(s, TyKind::Error);
                ConstantExpr::new(ConstantExprKind::Todo(msg), ty)
            }
        }
    }
}

impl<'tcx, S: UnderOwnerState<'tcx>> SInto<S, ConstantExpr<'tcx>> for ty::Value<'tcx> {
    #[tracing::instrument(level = "trace", skip(s))]
    fn sinto(&self, s: &S) -> ConstantExpr<'tcx> {
        let span = rustc_span::DUMMY_SP;
        read_const(s, span, ConstSource::ValTree(*self), ReadMode::Structured).unwrap_or_else(
            || {
                ConstantExpr::new(
                    ConstantExprKind::Todo("ConstValTree".into()),
                    self.ty.sinto(s),
                )
            },
        )
    }
}

/// The reader for constants evaluated in the current context.
fn const_reader<'tcx, S: UnderOwnerState<'tcx>>(s: &S) -> ConstReader<'tcx> {
    ConstReader {
        tcx: s.base().tcx,
        typing_env: s.typing_env(),
        config: s.base().options.consts,
        state: s.with_global_cache(|cache| cache.const_reader_state.clone()),
    }
}

/// The global standing for `self`.
impl<'tcx, S: UnderOwnerState<'tcx>> SInto<S, ItemRef<'tcx>> for GlobalRef {
    fn sinto(&self, s: &S) -> ItemRef<'tcx> {
        match *self {
            GlobalRef::Static(did) => translate_item_ref(s, did, Default::default()),
            GlobalRef::Alloc(alloc_id) => {
                let def_id = DefId::make_anon_alloc(s, alloc_id);
                ItemRef::dummy_without_generics(s, def_id)
            }
        }
    }
}

impl<'tcx, S: UnderOwnerState<'tcx>> SInto<S, FnPtrTarget<'tcx>>
    for rustc_const_uneval::FnTarget<'tcx>
{
    fn sinto(&self, s: &S) -> FnPtrTarget<'tcx> {
        use rustc_const_uneval::FnTarget;
        match *self {
            FnTarget::Instance(instance) => FnPtrTarget::Fn {
                item: translate_item_ref(s, instance.def_id(), instance.args),
                reified: matches!(
                    instance.def,
                    ty::InstanceKind::Shim(ty::ShimKind::Reify(..))
                ),
            },
            FnTarget::ClosureAsFn(def_id, args) => {
                FnPtrTarget::ClosureAsFn(ClosureTy::sfrom(s, def_id, args))
            }
        }
    }
}

/// The metadata of a pointer to a value of type `from` unsized to type `to`.
fn unsizing_metadata<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    from: ty::Ty<'tcx>,
    to: ty::Ty<'tcx>,
) -> UnsizingMetadata<'tcx> {
    let from = ty::Ty::new_imm_ptr(s.base().tcx, from);
    let to = ty::Ty::new_imm_ptr(s.base().tcx, to);
    let (path, metadata) = compute_unsizing_metadata(s, from, to);
    assert!(path.is_empty(), "Non-empty unsize path in const ptr");
    metadata
}

/// The provenance to give to the bytes of a pointer into the given allocation.
impl<'tcx, S: UnderOwnerState<'tcx>> SInto<S, ConstantByteProvenance<'tcx>> for AllocTarget<'tcx> {
    fn sinto(&self, s: &S) -> ConstantByteProvenance<'tcx> {
        match *self {
            AllocTarget::Fn(target) => {
                let fn_ptr_ty = target.fn_ptr_ty(s.base().tcx, s.typing_env());
                ConstantByteProvenance::Function(target.sinto(s), fn_ptr_ty.sinto(s))
            }
            AllocTarget::Global(global) => ConstantByteProvenance::Global(global.sinto(s)),
            AllocTarget::TypeId(ty) => ConstantByteProvenance::TypeId(ty.sinto(s)),
            AllocTarget::VTable(ty, preds) => {
                let tcx = s.base().tcx;
                let dyn_ty = ty::Ty::new_dynamic(tcx, preds, tcx.lifetimes.re_erased);
                match unsizing_metadata(s, ty, dyn_ty) {
                    UnsizingMetadata::DirectVTable(proof) => ConstantByteProvenance::VTable(proof),
                    metadata => unreachable!("unexpected vtable metadata {metadata:?}"),
                }
            }
        }
    }
}

impl<'tcx, S: UnderOwnerState<'tcx>> SInto<S, ConstantExpr<'tcx>>
    for rustc_const_uneval::Const<'tcx>
{
    fn sinto(&self, s: &S) -> ConstantExpr<'tcx> {
        use rustc_const_uneval::ConstKind;
        // The value of a pattern type is described at its base type.
        let ty = match self.ty.kind() {
            ty::Pat(base_ty, _) => *base_ty,
            _ => self.ty,
        };
        let unsizing_metadata = |unsize: &Option<rustc_const_uneval::Unsize<'tcx>>| {
            unsize.map(|unsize| unsizing_metadata(s, unsize.from, unsize.to))
        };
        let kind = match &self.kind {
            ConstKind::Scalar(scalar_int) => {
                ConstantExprKind::Literal(scalar_int_to_constant_literal(s, *scalar_int, ty))
            }
            ConstKind::PtrNoProvenance(addr) => {
                ConstantExprKind::Literal(ConstantLiteral::PtrNoProvenance(*addr))
            }
            ConstKind::Str(str) => ConstantExprKind::Literal(ConstantLiteral::Str(str.clone())),
            ConstKind::ByteStr(bytes) => {
                ConstantExprKind::Literal(ConstantLiteral::ByteStr(bytes.clone()))
            }
            ConstKind::Aggregate { variant, fields } => {
                let fields = fields.iter().map(|field| field.sinto(s));
                match ty.kind() {
                    ty::Adt(adt_def, _) => {
                        let variant = variant.unwrap();
                        ConstantExprKind::Adt {
                            kind: get_variant_kind(adt_def, variant, s),
                            fields: fields
                                .zip(&adt_def.variant(variant).fields)
                                .map(|(value, field)| ConstantFieldExpr {
                                    field: field.did.sinto(s),
                                    value,
                                })
                                .collect(),
                        }
                    }
                    ty::Closure(def_id, _) => {
                        let def_id: DefId = def_id.sinto(s);
                        ConstantExprKind::Adt {
                            kind: VariantKind::Struct,
                            fields: fields
                                .map(|value| ConstantFieldExpr {
                                    // HACK: Closure fields don't have their own def_id, but Charon
                                    // doesn't use field DefIds so we put a dummy one.
                                    field: def_id.clone(),
                                    value,
                                })
                                .collect(),
                        }
                    }
                    ty::Tuple(_) => ConstantExprKind::Tuple {
                        fields: fields.collect(),
                    },
                    ty::Array(..) | ty::Slice(..) => ConstantExprKind::Array {
                        fields: fields.collect(),
                    },
                    _ => unreachable!("unexpected aggregate type {ty:?}"),
                }
            }
            ConstKind::Repeat { value, .. } => ConstantExprKind::Repeat {
                value: value.sinto(s),
            },
            ConstKind::FnDef { def, args } => {
                ConstantExprKind::FnDef(translate_item_ref(s, *def, *args))
            }
            ConstKind::FnPtr(target) => ConstantExprKind::FnPtr(target.sinto(s)),
            ConstKind::Ptr { target, unsize } => {
                let metadata = unsizing_metadata(unsize);
                let (base, projections) = match target {
                    PtrTarget::Global {
                        target,
                        ty,
                        projections,
                    } => {
                        let prov = match *target {
                            // We name the globals we point into, even the ones that we otherwise
                            // inline.
                            AllocTarget::Global(global) => {
                                ConstantByteProvenance::Global(global.sinto(s))
                            }
                            _ => target.sinto(s),
                        };
                        let projections = projections
                            .iter()
                            .map(|(proj, ty)| {
                                use rustc_const_uneval::Projection;
                                let proj = match *proj {
                                    Projection::Field(variant, field) => {
                                        ConstantProjectionElem::Field(variant, field)
                                    }
                                    Projection::Index(i) => ConstantProjectionElem::Index(i),
                                    Projection::Subslice { from, to } => {
                                        ConstantProjectionElem::Subslice { from, to }
                                    }
                                    Projection::Offset {
                                        count,
                                        ty: elem_ty,
                                        in_bounds,
                                    } => ConstantProjectionElem::Offset {
                                        count,
                                        ty: elem_ty.sinto(s),
                                        in_bounds,
                                        pointee_is_sized: solve_sized(s, *ty),
                                    },
                                };
                                (proj, ty.sinto(s))
                            })
                            .collect();
                        (ConstantPtrBase::Global(prov, ty.sinto(s)), projections)
                    }
                    PtrTarget::Inline(val) => (ConstantPtrBase::Value(val.sinto(s)), vec![]),
                };
                ConstantExprKind::Ptr {
                    base,
                    projections,
                    metadata,
                }
            }
            ConstKind::PtrCast { ptr, unsize } => {
                ConstantExprKind::PtrCast(ptr.sinto(s), unsizing_metadata(unsize))
            }
            ConstKind::Memory(bytes) => {
                // The bytes of a pointer share their provenance; we convert it only once.
                let mut last_prov: Option<(AllocTarget, ConstantByteProvenance)> = None;
                let bytes = bytes.iter().map(|byte| match *byte {
                    Byte::Uninit => ConstantByte::Uninit,
                    Byte::Value(v) => ConstantByte::Value(v),
                    Byte::Ptr(target, offset, i) => {
                        if last_prov.as_ref().is_none_or(|(last, _)| *last != target) {
                            last_prov = Some((target, target.sinto(s)));
                        }
                        let prov = last_prov.as_ref().unwrap().1.clone();
                        ConstantByte::Provenance(prov, offset.bytes(), i)
                    }
                });
                ConstantExprKind::Memory(bytes.collect())
            }
            ConstKind::TypeId(ty) => ConstantExprKind::TypeId(ty.sinto(s)),
            ConstKind::Unsupported(msg) => ConstantExprKind::Todo(msg.to_string()),
        };
        ConstantExpr::new(kind, self.ty.sinto(s))
    }
}

/// Evaluate `src` and read it back as a `ConstantExpr`.
pub fn read_const<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    span: rustc_span::Span,
    src: ConstSource<'tcx>,
    mode: ReadMode,
) -> Option<ConstantExpr<'tcx>> {
    match const_reader(s).read(span, src, mode) {
        Ok(val) => Some(val.sinto(s)),
        Err(ReadError::NotEvaluable) => None,
        Err(err) => {
            s.raise(
                Level::WARNING,
                span,
                format!("Couldn't convert constant {src:?} back to an expression: {err:?}"),
            );
            None
        }
    }
}
