//! Guarantees about the layout of types, as given by the Rust Reference.
use crate::ast::*;
use derive_generic_visitor::*;
use enum_as_inner::EnumAsInner;
use serde_state::{DeserializeState, SerializeState};

/// The predecessor of a field in a struct or enum variant.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[derive(SerializeState, DeserializeState)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("Predecessor"))]
pub enum FieldPredecessor {
    Field(FieldId),
    Tag,
}

/// Guaranteed facts about a field offset.
#[derive(Debug, Clone, PartialEq)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub enum OffsetGuarantee {
    /// Guaranteed to be exactly at the given offset.
    AtOffset(SizeExpr),
    /// Guaranteed only to be aligned to the given expression.
    GuaranteedAlignment(SizeExpr),
    /// This offset is computed by the layout algorithm for C: take the previous field offset, add
    /// the previous field size, and align to the current field alignment (as capped by `packed`).
    ReprCField(FieldPredecessor),
}

/// Layout information given by the metadata of an unsized type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("LayoutValue"))]
pub enum MetadataValue {
    /// For a DST with `dyn Trait` metadata, this refers to the size found in the metadata.
    DynSize,
    /// For a DST with `dyn Trait` metadata, this refers to the alignment found in the metadata.
    DynAlign,
    /// For a DST with slice metadata, this refers to the length found in the metadata.
    SliceLength,
}

/// An expression that represents a size in bytes.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(state_implements = DedupSerializerState)]
pub struct SizeExpr(pub HashConsed<WithCachedTypeInfo<SizeExprKind>>);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("SizeExpr"))]
pub enum SizeExprKind {
    /// An arbitrary constant of type `usize`.
    Constant(ConstantExpr),
    /// Layout information stored in the pointer metadata to this object.
    FromMetadata(MetadataValue),
    Max(Vec<SizeExpr>),
    Min(Vec<SizeExpr>),
    Plus(SizeExpr, SizeExpr),
    /// Multiply by a constant.
    Scale(SizeExpr, ConstantExpr),
    /// The size is at least the value of this expression.
    AtLeast(SizeExpr),
    /// The next multiple of `target_align` from `base`.
    AlignTo {
        base: SizeExpr,
        target_align: SizeExpr,
    },
    /// A size expression that depens on whether the given type is inhabited.
    IfInhabited {
        ty: Ty,
        then_size: SizeExpr,
        else_size: SizeExpr,
    },
}

impl SizeExpr {
    pub fn new(kind: SizeExprKind) -> Self {
        Self(HashConsed::new(WithCachedTypeInfo::new(kind)))
    }

    pub fn kind(&self) -> &SizeExprKind {
        self.0.inner()
    }

    pub fn with_kind_mut<R>(&mut self, f: impl FnOnce(&mut SizeExprKind) -> R) -> R {
        self.0.with_inner_mut(|kind| kind.with_value_mut(f))
    }

    pub fn from_usize(value: u128) -> Self {
        SizeExprKind::from_usize(value).into_expr()
    }

    /// The symbolic constant `size_of::<ty>()`.
    pub fn size_of(ty: &Ty) -> Self {
        Self::constant(ConstantExprKind::SizeOf(ty.clone()))
    }

    /// The symbolic constant `align_of::<ty>()`.
    pub fn align_of(ty: &Ty) -> Self {
        Self::constant(ConstantExprKind::AlignOf(ty.clone()))
    }

    /// The symbolic constant `offset_of!(ty, variant.field)`.
    pub fn offset_of(ty: TypeDeclRef, variant: Option<VariantId>, field: FieldId) -> Self {
        Self::constant(ConstantExprKind::OffsetOf(ty, variant, field))
    }

    fn constant(kind: ConstantExprKind) -> Self {
        SizeExprKind::Constant(ConstantExpr::new(kind, Ty::mk_usize())).into_expr()
    }

    /// The maximum of the given values; or `default` if the list is empty.
    pub fn max_or(mut values: Vec<SizeExpr>, default: SizeExpr) -> SizeExpr {
        match values.len() {
            0 => default,
            1 => values.pop().unwrap(),
            _ => SizeExprKind::Max(values).into_expr(),
        }
    }

    /// The maximum of the given values; defaults to 1 if the list is empty.
    pub fn max_align(values: Vec<SizeExpr>) -> SizeExpr {
        Self::max_or(values, SizeExpr::from_usize(1))
    }

    /// The maximum of the given values; defaults to 0 if the list is empty.
    pub fn max_size(values: Vec<SizeExpr>) -> SizeExpr {
        Self::max_or(values, SizeExpr::from_usize(0))
    }

    pub fn align_to(base: SizeExpr, target_align: SizeExpr) -> SizeExpr {
        SizeExprKind::AlignTo { base, target_align }.into_expr()
    }

    pub fn at_least(value: SizeExpr) -> SizeExpr {
        SizeExprKind::AtLeast(value).into_expr()
    }

    pub fn if_inhabited(ty: &Ty, then_size: SizeExpr, else_size: SizeExpr) -> SizeExpr {
        SizeExprKind::IfInhabited {
            ty: ty.clone(),
            then_size,
            else_size,
        }
        .into_expr()
    }

    /// Recursively evaluate the parts of this expression that are known in `krate`.
    /// If `allow_precision_loss` is false, `SizeOf` and `AlignOf` are only replaced with a
    /// [`SizeExprKind::Constant`].
    pub fn normalize(
        mut self,
        krate: Option<&TranslatedCrate>,
        for_target: Option<&TargetTriple>,
        allow_precision_loss: bool,
    ) -> Self {
        #[derive(Visitor)]
        struct NormalizeSizeExpr<'a> {
            krate: Option<&'a TranslatedCrate>,
            for_target: Option<&'a TargetTriple>,
            allow_precision_loss: bool,
        }

        /// Take out the concrete values from the vec and fold them with the provided function.
        fn fold_concrete_values(
            values: &mut Vec<SizeExpr>,
            f: impl Fn(u128, u128) -> u128,
        ) -> Option<u128> {
            values
                .extract_if(.., |val| val.as_usize().is_some())
                .map(|val| val.as_usize().unwrap())
                .reduce(f)
        }

        fn peel_at_least(value: &SizeExpr) -> (SizeExpr, bool) {
            if let SizeExprKind::AtLeast(inner) = value.kind() {
                (inner.clone(), true)
            } else {
                (value.clone(), false)
            }
        }

        fn rewrap_at_least(kind: SizeExprKind, at_least: bool) -> SizeExprKind {
            if at_least {
                SizeExprKind::AtLeast(kind.into_expr())
            } else {
                kind
            }
        }

        fn as_usize_bound(value: &SizeExpr) -> Option<(u128, bool)> {
            match value.kind() {
                SizeExprKind::Constant(constant) => {
                    constant.as_usize_literal().map(|value| (value, true))
                }
                SizeExprKind::AtLeast(inner) => inner.as_usize().map(|value| (value, false)),
                _ => None,
            }
        }

        fn is_aligned_to(value: &SizeExpr, align: u128) -> bool {
            if align == 0 {
                return false;
            }
            match value.kind() {
                SizeExprKind::Constant(constant) => constant
                    .as_usize_literal()
                    .is_some_and(|value| value % align == 0),
                SizeExprKind::Scale(_, multiplier) => multiplier
                    .as_usize_literal()
                    .is_some_and(|multiplier| multiplier % align == 0),
                SizeExprKind::AlignTo { target_align, .. } => target_align
                    .as_usize()
                    .is_some_and(|target_align| target_align % align == 0),
                _ => false,
            }
        }

        impl VisitAstMut for NormalizeSizeExpr<'_> {
            fn visit_with_cached_type_info<T: AstVisitable + HashConsable>(
                &mut self,
                value: &mut HashConsed<WithCachedTypeInfo<T>>,
            ) -> ControlFlow<Self::Break> {
                if value.type_info().is_normalized() {
                    Continue(())
                } else {
                    self.visit_inner(value)
                }
            }

            fn exit_size_expr_kind(&mut self, expr: &mut SizeExprKind) {
                *expr = match expr {
                    SizeExprKind::Constant(constant) => {
                        debug_assert!(constant.ty().is_usize());
                        let mut guaranteed = match constant.kind() {
                            ConstantExprKind::SizeOf(ty) => match ty.kind() {
                                TyKind::Never => SizeExpr::from_usize(0),
                                TyKind::DynTrait(..) => {
                                    SizeExprKind::FromMetadata(MetadataValue::DynSize).into_expr()
                                }
                                TyKind::Scalar(scalar_ty) => {
                                    if let Some(krate) = self.krate
                                        && let Some(target) = self.for_target
                                        && let Some(target) = krate.target_information.get(target)
                                    {
                                        SizeExpr::from_usize(
                                            scalar_ty.target_size(target.target_pointer_size)
                                                as u128,
                                        )
                                    } else {
                                        return;
                                    }
                                }
                                _ => {
                                    if let Some(krate) = self.krate
                                        && let Some(ty_ref) = ty.as_adt()
                                        && let Some(decl) = krate.type_decls.get(ty_ref.id)
                                        && let Some(target) = self.for_target
                                        && let Some(layout) = decl.layout.get(target)
                                        && let Some(value) = layout.size.guarantee.clone()
                                    {
                                        value.substitute(&ty_ref.generics)
                                    } else {
                                        return;
                                    }
                                }
                            },
                            ConstantExprKind::AlignOf(ty) => match ty.kind() {
                                TyKind::Never => SizeExpr::from_usize(1),
                                TyKind::DynTrait(..) => {
                                    SizeExprKind::FromMetadata(MetadataValue::DynAlign).into_expr()
                                }
                                TyKind::Scalar(scalar_ty) => {
                                    if let Some(krate) = self.krate
                                        && let Some(target) = self.for_target
                                        && let Some(target) = krate.target_information.get(target)
                                        && let Some(value) =
                                            target.primitive_alignments.get(scalar_ty)
                                    {
                                        SizeExpr::from_usize(u128::from(*value))
                                    } else {
                                        return;
                                    }
                                }
                                _ => {
                                    if let Some(krate) = self.krate
                                        && let Some(ty_ref) = ty.as_adt()
                                        && let Some(decl) = krate.type_decls.get(ty_ref.id)
                                        && let Some(target) = self.for_target
                                        && let Some(layout) = decl.layout.get(target)
                                        && let Some(value) = layout.align.guarantee.clone()
                                    {
                                        value.substitute(&ty_ref.generics)
                                    } else {
                                        return;
                                    }
                                }
                            },
                            _ => return,
                        };
                        self.visit(&mut guaranteed);
                        if !self.allow_precision_loss
                            && !matches!(
                                guaranteed.kind(),
                                SizeExprKind::Constant(_) | SizeExprKind::FromMetadata(_)
                            )
                        {
                            return;
                        }
                        guaranteed.kind().clone()
                    }
                    SizeExprKind::Max(values) => {
                        let mut at_least = false;
                        // Flatten nested operations.
                        for val in std::mem::take(values) {
                            let (val, val_at_least) = peel_at_least(&val);
                            at_least |= val_at_least;
                            match val.kind() {
                                SizeExprKind::Max(nested) => values.extend(nested.iter().cloned()),
                                _ => values.push(val),
                            }
                        }
                        // Get the max of the concrete values.
                        if let Some(value) = fold_concrete_values(values, std::cmp::max)
                            && value != 0
                        {
                            // Zero is the identity of `Max` so we don't push in that case.
                            values.push(SizeExpr::from_usize(value));
                        }
                        let kind = if values.len() == 1 {
                            values.pop().unwrap().kind().clone()
                        } else if values.is_empty() {
                            SizeExprKind::zero()
                        } else if at_least {
                            SizeExprKind::Max(std::mem::take(values))
                        } else {
                            return;
                        };
                        rewrap_at_least(kind, at_least)
                    }
                    SizeExprKind::Min(values) => {
                        // Flatten nested operations.
                        for val in std::mem::take(values) {
                            match val.kind() {
                                SizeExprKind::Min(nested) => values.extend(nested.iter().cloned()),
                                _ => values.push(val),
                            }
                        }
                        // Get the min of the concrete values. If the smallest value is an exact
                        // value, it makes the whole `min` exact. Otherwise, we only get an
                        // `AtLeast` lower bound.
                        if let Some((value, exact)) = values
                            .extract_if(.., |value| as_usize_bound(value).is_some())
                            .map(|value| as_usize_bound(&value).unwrap())
                            .reduce(|(left, left_exact), (right, right_exact)| {
                                match left.cmp(&right) {
                                    std::cmp::Ordering::Less => (left, left_exact),
                                    std::cmp::Ordering::Greater => (right, right_exact),
                                    std::cmp::Ordering::Equal => (left, left_exact || right_exact),
                                }
                            })
                        {
                            // Zero is absorbing for `Min`.
                            if value == 0 {
                                values.clear();
                            }
                            let value = SizeExprKind::from_usize(value);
                            values.push(rewrap_at_least(value, !exact).into_expr());
                        }
                        if values.len() == 1 {
                            values.pop().unwrap().kind().clone()
                        } else {
                            return;
                        }
                    }
                    SizeExprKind::Plus(left, right) => {
                        // Flatten nested sums.
                        fn flatten_addition(
                            value: &SizeExpr,
                            values: &mut Vec<SizeExpr>,
                            at_least: &mut bool,
                        ) {
                            match value.kind() {
                                SizeExprKind::Plus(left, right) => {
                                    flatten_addition(left, values, at_least);
                                    flatten_addition(right, values, at_least);
                                }
                                SizeExprKind::AtLeast(inner) => {
                                    *at_least = true;
                                    flatten_addition(inner, values, at_least);
                                }
                                _ => values.push(value.clone()),
                            }
                        }
                        let mut values = Vec::new();
                        let mut at_least = false;
                        flatten_addition(left, &mut values, &mut at_least);
                        flatten_addition(right, &mut values, &mut at_least);

                        // Sum all the constants and leave the sum at the start.
                        if let Some(constant) = fold_concrete_values(&mut values, u128::strict_add)
                            && constant != 0
                        {
                            values.insert(0, SizeExpr::from_usize(constant));
                        }
                        let kind = if values.len() == 1 {
                            values.pop().unwrap().kind().clone()
                        } else if values.is_empty() {
                            SizeExprKind::zero()
                        } else {
                            values
                                .into_iter()
                                .reduce(|left, right| SizeExprKind::Plus(left, right).into_expr())
                                .unwrap()
                                .kind()
                                .clone()
                        };
                        rewrap_at_least(kind, at_least)
                    }
                    SizeExprKind::Scale(base, multiplier) => {
                        match (base.as_usize(), multiplier.as_usize_literal()) {
                            (_, Some(0)) | (Some(0), _) => SizeExprKind::zero(),
                            (_, Some(1)) => base.kind().clone(),
                            (Some(base), Some(multiplier)) => {
                                SizeExprKind::from_usize(base.strict_mul(multiplier))
                            }
                            _ if let (base, true) = peel_at_least(base) => {
                                let mut kind = SizeExprKind::Scale(base, multiplier.clone());
                                self.visit(&mut kind);
                                rewrap_at_least(kind, true)
                            }
                            _ => return,
                        }
                    }
                    SizeExprKind::AlignTo { base, target_align } => {
                        match (base.as_usize(), target_align.as_usize()) {
                            (_, Some(1)) => base.kind().clone(),
                            (Some(base), Some(align)) if align != 0 => {
                                let remainder = base % align;
                                SizeExprKind::from_usize(if remainder == 0 {
                                    base
                                } else {
                                    base.strict_add(align - remainder)
                                })
                            }
                            (_, Some(align)) if is_aligned_to(base, align) => base.kind().clone(),
                            (_, Some(align))
                                if let SizeExprKind::Plus(left, right) = base.kind()
                                    && is_aligned_to(left, align) =>
                            {
                                // If `left` is a multiple of `align`, then
                                // `align_to(left + right, align) = left + align_to(right, align)`.
                                let right = SizeExprKind::AlignTo {
                                    base: right.clone(),
                                    target_align: target_align.clone(),
                                }
                                .into_expr();
                                let mut new = SizeExprKind::Plus(left.clone(), right);
                                self.visit(&mut new);
                                new
                            }
                            _ if let (base, base_at_least) = peel_at_least(base)
                                && let (target_align, align_at_least) =
                                    peel_at_least(target_align)
                                && (base_at_least || align_at_least) =>
                            {
                                let mut kind = SizeExprKind::AlignTo { base, target_align };
                                self.visit(&mut kind);
                                rewrap_at_least(kind, true)
                            }
                            _ => return,
                        }
                    }
                    SizeExprKind::IfInhabited {
                        ty,
                        then_size,
                        else_size,
                    } => {
                        if then_size == else_size {
                            then_size.kind().clone()
                        } else if let Some(krate) = self.krate
                            && let Some(inhabited) = ty
                                .inhabited_predicate(krate, self.for_target)
                                .normalize(krate, self.for_target)
                                .as_bool()
                        {
                            if inhabited { then_size } else { else_size }.kind().clone()
                        } else {
                            return;
                        }
                    }
                    SizeExprKind::AtLeast(inner) => {
                        if inner.kind().is_at_least() {
                            inner.kind().clone()
                        } else {
                            return;
                        }
                    }
                    SizeExprKind::FromMetadata(_) => return,
                };
            }
        }

        NormalizeSizeExpr {
            krate,
            for_target,
            allow_precision_loss,
        }
        .visit(&mut self);
        self
    }

    fn as_usize(&self) -> Option<u128> {
        if let SizeExprKind::Constant(constant) = self.kind() {
            constant.as_usize_literal()
        } else {
            None
        }
    }
}

impl SizeExprKind {
    pub fn zero() -> Self {
        Self::from_usize(0)
    }

    pub fn from_usize(value: u128) -> Self {
        Self::Constant(ConstantExpr::mk_usize(value))
    }

    pub fn into_expr(self) -> SizeExpr {
        SizeExpr::new(self)
    }
}

impl From<SizeExprKind> for SizeExpr {
    fn from(kind: SizeExprKind) -> Self {
        kind.into_expr()
    }
}

impl std::ops::Deref for SizeExpr {
    type Target = WithCachedTypeInfo<SizeExprKind>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_krate() -> (TranslatedCrate, TargetTriple) {
        let mut krate = TranslatedCrate::default();
        let target = "test-target".to_owned();
        krate.target_information.insert(
            target.clone(),
            TargetInfo {
                arch: from_rustc::Arch::Other("test".into()),
                vendor: "unknown".to_owned(),
                os: from_rustc::Os::Unknown,
                env: from_rustc::Env::Unspecified,
                cfg_abi: from_rustc::CfgAbi::Unspecified,
                families: Vec::new(),
                binary_format: from_rustc::BinaryFormat::Elf,
                panic_strategy: from_rustc::PanicStrategy::Unwind,
                target_pointer_size: 8,
                allocation_size_bound: 1 << 61,
                is_little_endian: true,
                c_enum_smallest_repr_ty: IntTy::I32,
                primitive_alignments: SeqHashMap::default(),
                canon_abis: SeqHashMap::default(),
            },
        );
        (krate, target)
    }

    #[test]
    fn normalize_arithmetic() {
        let (krate, target) = test_krate();
        let expr = SizeExprKind::AlignTo {
            base: SizeExprKind::Plus(
                SizeExpr::from_usize(2),
                SizeExprKind::Scale(SizeExpr::from_usize(3), ConstantExpr::mk_usize(4)).into_expr(),
            )
            .into_expr(),
            target_align: SizeExpr::from_usize(8),
        }
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);

        assert_eq!(expr.as_usize(), Some(16));
    }

    #[test]
    fn normalize_additions() {
        let (krate, target) = test_krate();
        let dyn_size = SizeExprKind::FromMetadata(MetadataValue::DynSize).into_expr();
        let dyn_align = SizeExprKind::FromMetadata(MetadataValue::DynAlign).into_expr();
        let expr = SizeExprKind::Plus(
            dyn_size.clone(),
            SizeExprKind::Plus(
                SizeExpr::from_usize(2),
                SizeExprKind::Plus(dyn_align.clone(), SizeExpr::from_usize(3)).into_expr(),
            )
            .into_expr(),
        )
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);

        assert_eq!(
            expr,
            SizeExprKind::Plus(
                SizeExprKind::Plus(SizeExpr::from_usize(5), dyn_size).into_expr(),
                dyn_align,
            )
            .into_expr()
        );
    }

    #[test]
    fn normalize_align_to_with_aligned_prefix() {
        let (krate, target) = test_krate();
        let dyn_size = SizeExprKind::FromMetadata(MetadataValue::DynSize).into_expr();
        let dyn_align = SizeExprKind::FromMetadata(MetadataValue::DynAlign).into_expr();
        let target_align = SizeExpr::from_usize(4);

        let with_constant = SizeExprKind::AlignTo {
            base: SizeExprKind::Plus(SizeExpr::from_usize(8), dyn_size.clone()).into_expr(),
            target_align: target_align.clone(),
        }
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);
        assert_eq!(
            with_constant,
            SizeExprKind::Plus(
                SizeExpr::from_usize(8),
                SizeExprKind::AlignTo {
                    base: dyn_size.clone(),
                    target_align: target_align.clone(),
                }
                .into_expr(),
            )
            .into_expr()
        );

        let scaled = SizeExprKind::Scale(dyn_size, ConstantExpr::mk_usize(8)).into_expr();
        let aligned_scale = SizeExprKind::AlignTo {
            base: scaled.clone(),
            target_align: target_align.clone(),
        }
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);
        assert_eq!(aligned_scale, scaled);

        let inner_align_to = SizeExprKind::AlignTo {
            base: dyn_align.clone(),
            target_align: SizeExpr::from_usize(8),
        }
        .into_expr();
        let nested_align_to = SizeExprKind::AlignTo {
            base: inner_align_to.clone(),
            target_align: target_align.clone(),
        }
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);
        assert_eq!(nested_align_to, inner_align_to);

        let insufficient_inner_align = SizeExprKind::AlignTo {
            base: SizeExprKind::AlignTo {
                base: dyn_align.clone(),
                target_align: SizeExpr::from_usize(4),
            }
            .into_expr(),
            target_align: SizeExpr::from_usize(8),
        }
        .into_expr();
        assert_eq!(
            insufficient_inner_align
                .clone()
                .normalize(Some(&krate), Some(&target), false),
            insufficient_inner_align
        );

        let with_scale = SizeExprKind::AlignTo {
            base: SizeExprKind::Plus(scaled.clone(), dyn_align.clone()).into_expr(),
            target_align: target_align.clone(),
        }
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);
        assert_eq!(
            with_scale,
            SizeExprKind::Plus(
                scaled,
                SizeExprKind::AlignTo {
                    base: dyn_align,
                    target_align,
                }
                .into_expr(),
            )
            .into_expr()
        );

        let unaligned_scale = SizeExprKind::AlignTo {
            base: SizeExprKind::Plus(
                SizeExprKind::Scale(
                    SizeExprKind::FromMetadata(MetadataValue::DynSize).into_expr(),
                    ConstantExpr::mk_usize(6),
                )
                .into_expr(),
                SizeExprKind::FromMetadata(MetadataValue::DynAlign).into_expr(),
            )
            .into_expr(),
            target_align: SizeExpr::from_usize(4),
        }
        .into_expr();
        assert_eq!(
            unaligned_scale
                .clone()
                .normalize(Some(&krate), Some(&target), false),
            unaligned_scale
        );
    }

    #[test]
    fn normalize_extrema_partially() {
        let (krate, target) = test_krate();
        let expr = SizeExprKind::Max(vec![
            SizeExpr::from_usize(2),
            SizeExprKind::Max(vec![
                SizeExpr::from_usize(5),
                SizeExprKind::FromMetadata(MetadataValue::DynSize).into_expr(),
            ])
            .into_expr(),
            SizeExpr::from_usize(3),
        ])
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);

        let SizeExprKind::Max(contenders) = expr.kind() else {
            panic!("expected a partially normalized maximum")
        };
        assert_eq!(contenders.len(), 2);
        assert_eq!(contenders[1].as_usize(), Some(5));
        assert!(matches!(
            contenders[0].kind(),
            SizeExprKind::FromMetadata(MetadataValue::DynSize)
        ));

        let empty =
            SizeExprKind::Max(Vec::new())
                .into_expr()
                .normalize(Some(&krate), Some(&target), false);
        assert_eq!(empty.as_usize(), Some(0));
    }

    #[test]
    fn normalize_extrema_identities() {
        let (krate, target) = test_krate();
        let max = SizeExprKind::Max(vec![
            SizeExpr::from_usize(0),
            SizeExprKind::FromMetadata(MetadataValue::DynSize).into_expr(),
        ])
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);
        let min = SizeExprKind::Min(vec![
            SizeExpr::from_usize(7),
            SizeExprKind::FromMetadata(MetadataValue::DynSize).into_expr(),
            SizeExpr::from_usize(0),
        ])
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);

        assert!(matches!(
            max.kind(),
            SizeExprKind::FromMetadata(MetadataValue::DynSize)
        ));
        assert_eq!(min.as_usize(), Some(0));
    }

    #[test]
    fn normalize_lower_bounds() {
        let normalize = |kind: SizeExprKind| kind.into_expr().normalize(None, None, false);
        let at_least = |value| SizeExprKind::AtLeast(SizeExpr::from_usize(value)).into_expr();
        let dyn_size = SizeExprKind::FromMetadata(MetadataValue::DynSize).into_expr();

        assert_eq!(
            normalize(SizeExprKind::Max(vec![at_least(2), dyn_size.clone()])),
            SizeExprKind::AtLeast(
                SizeExprKind::Max(vec![dyn_size.clone(), SizeExpr::from_usize(2)]).into_expr()
            )
            .into_expr()
        );
        assert_eq!(
            normalize(SizeExprKind::Plus(at_least(2), SizeExpr::from_usize(3))),
            at_least(5)
        );
        assert_eq!(
            normalize(SizeExprKind::Scale(at_least(2), ConstantExpr::mk_usize(3))),
            at_least(6)
        );
        assert_eq!(
            normalize(SizeExprKind::AlignTo {
                base: at_least(5),
                target_align: SizeExpr::from_usize(4),
            }),
            at_least(8)
        );
        assert_eq!(
            normalize(SizeExprKind::Min(vec![
                at_least(5),
                SizeExpr::from_usize(3)
            ])),
            SizeExpr::from_usize(3)
        );
        assert_eq!(
            normalize(SizeExprKind::Min(vec![
                at_least(3),
                SizeExpr::from_usize(5)
            ])),
            at_least(3)
        );
    }

    #[test]
    fn normalize_if_inhabited() {
        let (krate, target) = test_krate();
        let expr = SizeExprKind::IfInhabited {
            ty: TyKind::Never.into_ty(),
            then_size: SizeExpr::from_usize(10),
            else_size: SizeExprKind::Plus(SizeExpr::from_usize(2), SizeExpr::from_usize(3))
                .into_expr(),
        }
        .into_expr()
        .normalize(Some(&krate), Some(&target), false);

        assert_eq!(expr.as_usize(), Some(5));
    }

    #[test]
    fn normalize_for_the_selected_target() {
        let mut krate = TranslatedCrate::default();
        let scalar_ty = ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U64));
        for (triple, pointer_size, alignment) in [("a", 4, 4), ("b", 8, 8)] {
            let mut primitive_alignments = SeqHashMap::default();
            primitive_alignments.insert(scalar_ty, alignment);
            krate.target_information.insert(
                triple.to_owned(),
                TargetInfo {
                    arch: from_rustc::Arch::Other("test".into()),
                    vendor: "unknown".to_owned(),
                    os: from_rustc::Os::Unknown,
                    env: from_rustc::Env::Unspecified,
                    cfg_abi: from_rustc::CfgAbi::Unspecified,
                    families: Vec::new(),
                    binary_format: from_rustc::BinaryFormat::Elf,
                    panic_strategy: from_rustc::PanicStrategy::Unwind,
                    target_pointer_size: pointer_size,
                    allocation_size_bound: if pointer_size == 4 { 1 << 31 } else { 1 << 61 },
                    is_little_endian: true,
                    c_enum_smallest_repr_ty: IntTy::I32,
                    primitive_alignments,
                    canon_abis: SeqHashMap::default(),
                },
            );
        }
        let target_a = "a".to_owned();
        let target_b = "b".to_owned();

        let size = SizeExprKind::Constant(ConstantExpr::new(
            ConstantExprKind::SizeOf(TyKind::Scalar(scalar_ty).into_ty()),
            Ty::mk_usize(),
        ))
        .into_expr()
        .normalize(Some(&krate), Some(&target_a), false);
        let align = SizeExprKind::Constant(ConstantExpr::new(
            ConstantExprKind::AlignOf(TyKind::Scalar(scalar_ty).into_ty()),
            Ty::mk_usize(),
        ))
        .into_expr()
        .normalize(Some(&krate), Some(&target_a), false);
        let pointer_size = SizeExprKind::Constant(ConstantExpr::new(
            ConstantExprKind::SizeOf(Ty::mk_usize()),
            Ty::mk_usize(),
        ))
        .into_expr();
        let pointer_size_a = pointer_size
            .clone()
            .normalize(Some(&krate), Some(&target_a), false);
        let pointer_size_b = pointer_size.normalize(Some(&krate), Some(&target_b), false);

        assert_eq!(size.as_usize(), Some(8));
        assert_eq!(align.as_usize(), Some(4));
        assert_eq!(pointer_size_a.as_usize(), Some(4));
        assert_eq!(pointer_size_b.as_usize(), Some(8));
    }

    #[test]
    fn normalize_without_a_crate_or_target() {
        let size_of_usize = SizeExprKind::Constant(ConstantExpr::new(
            ConstantExprKind::SizeOf(Ty::mk_usize()),
            Ty::mk_usize(),
        ))
        .into_expr();
        let align_of_u16 = SizeExprKind::Constant(ConstantExpr::new(
            ConstantExprKind::AlignOf(
                TyKind::Scalar(ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U16))).into_ty(),
            ),
            Ty::mk_usize(),
        ))
        .into_expr();

        assert_eq!(
            size_of_usize.clone().normalize(None, None, false),
            size_of_usize
        );
        assert_eq!(
            align_of_u16.clone().normalize(None, None, false),
            align_of_u16
        );

        let target_independent = SizeExprKind::Plus(
            SizeExprKind::Constant(ConstantExpr::new(
                ConstantExprKind::SizeOf(TyKind::Never.into_ty()),
                Ty::mk_usize(),
            ))
            .into_expr(),
            SizeExpr::from_usize(4),
        )
        .into_expr()
        .normalize(None, None, false);
        assert_eq!(target_independent.as_usize(), Some(4));
    }

    #[test]
    fn normalize_uses_guarantees_not_chosen_values() {
        let (mut krate, target) = test_krate();
        let id = TypeDeclId::ZERO;
        let mut generics = GenericParams::empty();
        generics
            .types
            .push_with(|id| TypeParam::new(id, "T".to_owned(), Variance::Invariant));
        let generic_ty = generics.identity_args().types[TypeVarId::ZERO].clone();
        let mut layouts = SeqHashMap::default();
        layouts.insert(
            target.clone(),
            Layout {
                size: Size {
                    chosen: Some(SizeExpr::from_usize(99)),
                    guarantee: None,
                },
                align: Size::new(1),
                discriminator: None,
                inhabited: InhabitedPredicate::mk_true(),
                variant_layouts: Default::default(),
                union_chunks: None,
                unsafe_cells: None,
                repr: Default::default(),
            },
        );
        krate.type_decls.push_with(|id| TypeDecl {
            def_id: id,
            item_meta: ItemMeta::dummy_public(
                Span::default(),
                Name::from_path(&["T"]),
                true,
                ItemOpacity::Transparent,
            ),
            generics,
            src: TypeSource::Normal,
            kind: TypeDeclKind::Opaque,
            layout: TargetMap(layouts),
            monomorphic_layouts: Default::default(),
            ptr_metadata: PtrMetadata::None,
            marker_traits: None,
        });
        let ty = TyKind::Adt(TypeDeclRef::new(
            id,
            GenericArgs::new_types(
                [TyKind::Scalar(ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U16))).into_ty()]
                    .into_iter()
                    .collect(),
            ),
            None,
        ))
        .into_ty();
        let size_of = || {
            SizeExprKind::Constant(ConstantExpr::new(
                ConstantExprKind::SizeOf(ty.clone()),
                Ty::mk_usize(),
            ))
            .into_expr()
        };
        let align_of = || {
            SizeExprKind::Constant(ConstantExpr::new(
                ConstantExprKind::AlignOf(ty.clone()),
                Ty::mk_usize(),
            ))
            .into_expr()
        };

        let without_guarantee = size_of().normalize(Some(&krate), Some(&target), false);
        assert!(matches!(
            without_guarantee.kind(),
            SizeExprKind::Constant(constant)
                if matches!(constant.kind(), ConstantExprKind::SizeOf(_))
        ));

        {
            let layout = &mut krate.type_decls.get_mut(id).unwrap().layout[&target];
            layout.size.guarantee =
                Some(SizeExprKind::AtLeast(SizeExpr::from_usize(2)).into_expr());
            layout.align.guarantee =
                Some(SizeExprKind::AtLeast(SizeExpr::from_usize(1)).into_expr());
        }

        let size_without_precision_loss = size_of().normalize(Some(&krate), Some(&target), false);
        assert!(matches!(
            size_without_precision_loss.kind(),
            SizeExprKind::Constant(constant)
                if matches!(constant.kind(), ConstantExprKind::SizeOf(_))
        ));
        let align_without_precision_loss = align_of().normalize(Some(&krate), Some(&target), false);
        assert!(matches!(
            align_without_precision_loss.kind(),
            SizeExprKind::Constant(constant)
                if matches!(constant.kind(), ConstantExprKind::AlignOf(_))
        ));

        let size_with_precision_loss = size_of().normalize(Some(&krate), Some(&target), true);
        assert!(matches!(
            size_with_precision_loss.kind(),
            SizeExprKind::AtLeast(value) if value.as_usize() == Some(2)
        ));
        let align_with_precision_loss = align_of().normalize(Some(&krate), Some(&target), true);
        assert!(matches!(
            align_with_precision_loss.kind(),
            SizeExprKind::AtLeast(value) if value.as_usize() == Some(1)
        ));

        let size = &mut krate.type_decls.get_mut(id).unwrap().layout[&target].size;
        size.guarantee = Some(
            SizeExprKind::Plus(
                SizeExprKind::Constant(ConstantExpr::new(
                    ConstantExprKind::SizeOf(generic_ty),
                    Ty::mk_usize(),
                ))
                .into_expr(),
                SizeExpr::from_usize(5),
            )
            .into_expr(),
        );
        let with_guarantee = size_of().normalize(Some(&krate), Some(&target), false);
        assert_eq!(with_guarantee.as_usize(), Some(7));
    }
}
