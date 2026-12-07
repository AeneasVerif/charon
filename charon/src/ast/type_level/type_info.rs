use derive_generic_visitor::*;
use serde::de::Deserializer;
use serde::ser::Serializer;
use serde_state::{DeserializeState, SerializeState};

use crate::ast::*;

bitflags::bitflags! {
    #[derive(Debug, Default, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct TypeFlags: u16 {
        const HAS_ERASED_OR_BODY_REGIONS = 1 << 0;
        const MENTIONS_SELF_CLAUSE = 1 << 1;
        const USES_SIZE_METADATA = 1 << 2;
        const POTENTIALLY_NORMALIZABLE = 1 << 3;
        const MENTIONS_FREE_VAR = 1 << 4;
        const HAS_STATIC_REGION = 1 << 5;
        const HAS_REGION_VAR = 1 << 6;
        const HAS_REGIONS = 1 << 7;
        const HAS_NON_EMPTY_BINDER = 1 << 8;
        const MENTIONS_UNKNOWN_TRAIT_REF = 1 << 9;
        const MENTIONS_FN_PTR = 1 << 10;
        const MENTIONS_CONSTANT_REPEAT = 1 << 11;
        const HAS_ERASED_CLAUSE_ARGS = 1 << 12;
    }
}

/// Various bits of information about the contents of a type-level value.
#[derive(Debug, Default, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeInfo {
    pub max_de_bruijn_id: Option<DeBruijnId>,
    pub flags: TypeFlags,
}

impl TypeInfo {
    pub fn compute(value: &impl TyVisitable) -> Self {
        #[derive(Visitor)]
        struct TypeInfoVisitor {
            info: TypeInfo,
            binder_depth: DeBruijnId,
        }

        impl VisitorWithBinderDepth for TypeInfoVisitor {
            fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
                &mut self.binder_depth
            }
        }
        impl VisitAst for TypeInfoVisitor {
            fn visit<T: AstVisitable>(&mut self, value: &T) -> ControlFlow<Self::Break> {
                VisitWithBinderDepth::new(self).visit(value)
            }

            fn visit_with_cached_type_info<T: AstVisitable + HashConsable>(
                &mut self,
                value: &HashConsed<WithCachedTypeInfo<T>>,
            ) -> ControlFlow<Self::Break> {
                let TypeInfo {
                    max_de_bruijn_id,
                    flags,
                } = value.type_info();
                self.info.flags |= flags;
                if let Some(id) = max_de_bruijn_id {
                    self.visit_de_bruijn_id(&id);
                }
                Continue(())
            }

            fn visit_de_bruijn_id(&mut self, &id: &DeBruijnId) -> ControlFlow<Self::Break> {
                if let Some(id) = id.sub(self.binder_depth) {
                    self.info.max_de_bruijn_id = Some(
                        self.info
                            .max_de_bruijn_id
                            .unwrap_or(DeBruijnId::ZERO)
                            .max(id),
                    );
                }
                Continue(())
            }

            fn enter_de_bruijn_var<T: AstVisitable + Idx>(&mut self, var: &DeBruijnVar<T>) {
                if matches!(var, DeBruijnVar::Free(_)) {
                    self.info.flags.insert(TypeFlags::MENTIONS_FREE_VAR);
                }
            }

            fn enter_region_binder<T: AstVisitable>(&mut self, binder: &RegionBinder<T>) {
                if !binder.is_empty() {
                    self.info.flags.insert(TypeFlags::HAS_NON_EMPTY_BINDER);
                }
            }

            fn enter_binder<T: AstVisitable>(&mut self, binder: &Binder<T>) {
                if !binder.params.is_empty() {
                    self.info.flags.insert(TypeFlags::HAS_NON_EMPTY_BINDER);
                }
            }

            fn enter_fn_ptr(&mut self, _: &FnPtr) {
                self.info.flags.insert(TypeFlags::MENTIONS_FN_PTR);
            }

            fn enter_region(&mut self, region: &Region) {
                self.info.flags.insert(TypeFlags::HAS_REGIONS);
                match region {
                    Region::Body(..) | Region::Erased => self
                        .info
                        .flags
                        .insert(TypeFlags::HAS_ERASED_OR_BODY_REGIONS),
                    Region::Static => self.info.flags.insert(TypeFlags::HAS_STATIC_REGION),
                    Region::Var(..) => self.info.flags.insert(TypeFlags::HAS_REGION_VAR),
                    Region::Llo(..) | Region::Intersection(..) => {}
                }
            }

            fn enter_ty_kind(&mut self, kind: &TyKind) {
                match kind {
                    TyKind::TraitType(..) | TyKind::PtrMetadata(..) => {
                        self.info.flags.insert(TypeFlags::POTENTIALLY_NORMALIZABLE);
                    }
                    TyKind::TypeVar(..)
                    | TyKind::Scalar(..)
                    | TyKind::Array(..)
                    | TyKind::Slice(..)
                    | TyKind::Adt(..)
                    | TyKind::Ref(..)
                    | TyKind::RawPtr(..)
                    | TyKind::FnDef(..)
                    | TyKind::FnPtr(..)
                    | TyKind::DynTrait(..)
                    | TyKind::Pattern(..)
                    | TyKind::Never
                    | TyKind::Error(..) => {}
                }
            }

            fn enter_trait_ref_kind(&mut self, kind: &TraitRefKind) {
                if let TraitRefKind::Clause(_, args)
                | TraitRefKind::ParentClause(_, _, args)
                | TraitRefKind::ItemClause {
                    clause_args: args, ..
                } = kind
                    && args.regions.iter().any(Region::is_erased)
                {
                    self.info.flags.insert(TypeFlags::HAS_ERASED_CLAUSE_ARGS);
                }
                match kind {
                    TraitRefKind::ParentClause(..) | TraitRefKind::ItemClause { .. } => {
                        self.info.flags.insert(TypeFlags::POTENTIALLY_NORMALIZABLE)
                    }
                    TraitRefKind::SelfId => self.info.flags.insert(TypeFlags::MENTIONS_SELF_CLAUSE),
                    TraitRefKind::Unknown(_) => self
                        .info
                        .flags
                        .insert(TypeFlags::MENTIONS_UNKNOWN_TRAIT_REF),
                    TraitRefKind::TraitImpl(..)
                    | TraitRefKind::Clause(..)
                    | TraitRefKind::BuiltinOrAuto { .. }
                    | TraitRefKind::Dyn => {}
                }
            }

            fn enter_constant_expr_kind(&mut self, kind: &ConstantExprKind) {
                match kind {
                    ConstantExprKind::Global(..)
                    | ConstantExprKind::TraitConst(..)
                    | ConstantExprKind::Call(..)
                    | ConstantExprKind::Discriminant(..)
                    | ConstantExprKind::VTableRef(..)
                    | ConstantExprKind::SizeOf(..)
                    | ConstantExprKind::AlignOf(..)
                    | ConstantExprKind::OffsetOf(..) => {
                        self.info.flags.insert(TypeFlags::POTENTIALLY_NORMALIZABLE);
                    }
                    ConstantExprKind::Repeat { .. } => {
                        self.info.flags.insert(TypeFlags::MENTIONS_CONSTANT_REPEAT);
                    }
                    ConstantExprKind::Var(..)
                    | ConstantExprKind::Bool(..)
                    | ConstantExprKind::Integer(..)
                    | ConstantExprKind::Char(..)
                    | ConstantExprKind::Float(..)
                    | ConstantExprKind::Adt(..)
                    | ConstantExprKind::Array(..)
                    | ConstantExprKind::Ref(..)
                    | ConstantExprKind::Ptr(..)
                    | ConstantExprKind::Str(..)
                    | ConstantExprKind::ByteStr(..)
                    | ConstantExprKind::FnDef(..)
                    | ConstantExprKind::FnPtr(..)
                    | ConstantExprKind::Cast(..)
                    | ConstantExprKind::PtrNoProvenance(..)
                    | ConstantExprKind::ExternSymbol(..)
                    | ConstantExprKind::TypeId(..)
                    | ConstantExprKind::RawMemory(..)
                    | ConstantExprKind::Opaque(..) => {}
                }
            }

            fn enter_size_expr_kind(&mut self, kind: &SizeExprKind) {
                match kind {
                    SizeExprKind::Constant(_) => {}
                    SizeExprKind::FromMetadata(_) => {
                        self.info.flags.insert(TypeFlags::USES_SIZE_METADATA);
                    }
                    SizeExprKind::Max(..)
                    | SizeExprKind::Min(..)
                    | SizeExprKind::Plus(..)
                    | SizeExprKind::Scale(..)
                    | SizeExprKind::AtLeast(..)
                    | SizeExprKind::AlignTo { .. }
                    | SizeExprKind::IfInhabited { .. } => {
                        self.info.flags.insert(TypeFlags::POTENTIALLY_NORMALIZABLE);
                    }
                }
            }
        }

        let mut visitor = TypeInfoVisitor {
            info: Self::default(),
            binder_depth: DeBruijnId::zero(),
        };
        let Continue(()) = visitor.visit(value);
        visitor.info
    }

    /// Whether this value contains an erased or body-local region.
    pub fn has_erased_or_body_regions(&self) -> bool {
        self.flags.contains(TypeFlags::HAS_ERASED_OR_BODY_REGIONS)
    }

    pub fn has_static_region(&self) -> bool {
        self.flags.contains(TypeFlags::HAS_STATIC_REGION)
    }

    pub fn has_region_var(&self) -> bool {
        self.flags.contains(TypeFlags::HAS_REGION_VAR)
    }

    pub fn has_region(&self) -> bool {
        self.flags.contains(TypeFlags::HAS_REGIONS)
    }

    /// Whether this value contains a binder that binds variables or has predicates.
    pub fn has_non_empty_binder(&self) -> bool {
        self.flags.contains(TypeFlags::HAS_NON_EMPTY_BINDER)
    }

    /// Whether this value contains a `TraitRefKind::Unknown`.
    pub fn mentions_unknown_trait_ref(&self) -> bool {
        self.flags.contains(TypeFlags::MENTIONS_UNKNOWN_TRAIT_REF)
    }

    /// Whether this value contains a `FnPtr`.
    pub fn mentions_fn_ptr(&self) -> bool {
        self.flags.contains(TypeFlags::MENTIONS_FN_PTR)
    }

    /// Whether this value contains a `ConstantExprKind::Repeat`.
    pub fn mentions_constant_repeat(&self) -> bool {
        self.flags.contains(TypeFlags::MENTIONS_CONSTANT_REPEAT)
    }

    /// Whether this value contains a clause-based trait ref (`Clause`, `ParentClause` or
    /// `ItemClause`) with an erased region argument.
    pub fn has_erased_clause_args(&self) -> bool {
        self.flags.contains(TypeFlags::HAS_ERASED_CLAUSE_ARGS)
    }

    /// The largest `DeBruijnId` mentioned by this item, if any.
    pub fn max_de_bruijn_id(&self) -> Option<DeBruijnId> {
        self.max_de_bruijn_id
    }

    /// Whether this value mentions a type-level variable (region, type, constant, trait).
    pub fn mentions_var(&self) -> bool {
        self.max_de_bruijn_id.is_some() || self.flags.contains(TypeFlags::MENTIONS_FREE_VAR)
    }

    /// Whether this value mentions `TraitRef::SelfClause`.
    pub fn mentions_self_clause(&self) -> bool {
        self.flags.contains(TypeFlags::MENTIONS_SELF_CLAUSE)
    }

    /// Whether this value mentions `SizeExpr::Metadata`.
    pub fn uses_size_metadata(&self) -> bool {
        self.flags.contains(TypeFlags::USES_SIZE_METADATA)
    }

    /// Whether this value mentions nothing from its environment.
    pub fn is_closed(&self) -> bool {
        !self.mentions_var() && !self.mentions_self_clause() && !self.uses_size_metadata()
    }

    /// Whether this value is in normal form. `true` for e.g. the constant `1` or the type
    /// `SomeStruct<T>`; `false` for e.g. `<T as Trait>::Type` or `SizeOf<T>`.
    pub fn is_normalized(&self) -> bool {
        !self.flags.contains(TypeFlags::POTENTIALLY_NORMALIZABLE)
    }
}

/// A wrapper that caches type-specific information about the contained value.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(Drive, DriveTwo)]
pub struct WithCachedTypeInfo<T> {
    value: T,
    info: TypeInfo,
}

impl<T: TyVisitable> WithCachedTypeInfo<T> {
    pub fn new(value: T) -> Self {
        let info = value.type_info();
        Self { value, info }
    }

    pub fn type_info(&self) -> TypeInfo {
        self.info
    }

    /// The caller must ensure [`Self::recompute_type_info`] is called after mutation.
    pub(super) fn value_mut(&mut self) -> &mut T {
        &mut self.value
    }
    pub(super) fn recompute_type_info(&mut self) {
        self.info = self.value.type_info();
    }

    pub fn with_value_mut<R>(&mut self, f: impl FnOnce(&mut T) -> R) -> R {
        let ret = f(&mut self.value);
        // Recompute the cached values.
        self.recompute_type_info();
        ret
    }
}

impl<T> HashConsed<WithCachedTypeInfo<T>> {
    /// Shadow `TyVisitable::type_info` to avoid recomputing the info.
    pub fn type_info(&self) -> TypeInfo {
        self.inner().info
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for WithCachedTypeInfo<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.value.fmt(f)
    }
}

impl<T> std::ops::Deref for WithCachedTypeInfo<T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        &self.value
    }
}

impl<'s, T: TyVisitable, V> DriveMut<'s, V> for WithCachedTypeInfo<T>
where
    V: Visitor + for<'a> VisitMut<'a, T>,
{
    fn drive_inner_mut(&'s mut self, v: &mut V) -> ControlFlow<V::Break> {
        self.with_value_mut(|value| v.visit(value))
    }
}

impl<T, State> SerializeState<State> for WithCachedTypeInfo<T>
where
    T: SerializeState<State>,
{
    fn serialize_state<S>(&self, state: &State, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        self.value.serialize_state(state, serializer)
    }
}

impl<'de, T, State> DeserializeState<'de, State> for WithCachedTypeInfo<T>
where
    T: DeserializeState<'de, State> + TyVisitable,
{
    fn deserialize_state<D>(state: &State, deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        T::deserialize_state(state, deserializer).map(Self::new)
    }
}
