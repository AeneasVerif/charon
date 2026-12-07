use derive_generic_visitor::*;
use itertools::Itertools;
use rustc_hash::FxHashSet as HashSet;
use serde_state::{DeserializeState, SerializeState};
use std::mem;

use crate::ast::*;

pub mod regions;
pub mod substitute;
pub mod trait_proofs;
pub mod type_info;
pub mod types;
pub mod vars;

pub use regions::*;
pub use substitute::*;
pub use trait_proofs::*;
pub use type_info::*;
pub use types::*;
pub use vars::*;

/// A set of generic arguments.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct GenericArgs {
    pub regions: IndexVec<RegionId, Region>,
    pub types: IndexVec<TypeVarId, Ty>,
    pub const_generics: IndexVec<ConstGenericVarId, ConstantExpr>,
    pub trait_refs: IndexVec<TraitClauseId, PolyTraitRef>,
}

/// Region arguments used to instantiate a [`RegionBinder`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct RegionArgs {
    pub regions: IndexVec<RegionId, Region>,
}

/// A quantified trait predicate, e.g. `for<'a> Type<'a>: Trait<'a, Args>`.
pub type PolyTraitDeclRef = RegionBinder<TraitDeclRef>;

/// The predicate that the left region outlives the right region, i.e. `'l: 'r`. The left one is
/// longer, and also contains fewer loans.
///
/// This can also represent `T: 'r`, by using `Region::Llo` for the left region. The right region
/// may not be `Region::Llo`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct OutlivesPred(pub Region, pub Region);

pub type PolyOutlivesPred = RegionBinder<OutlivesPred>;

/// A constraint over a trait associated type.
///
/// Example:
/// ```text
/// T : Foo<S = String>
///         ^^^^^^^^^^
/// ```
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct TraitTypeConstraint {
    pub trait_ref: TraitRef,
    pub type_id: AssocTypeId,
    pub ty: Ty,
}

pub type BoxedArgs = Box<GenericArgs>;

/// Generic parameters for a declaration, including predicates.
#[derive(Default, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct GenericParams {
    #[serde_state(stateless)]
    pub regions: IndexVec<RegionId, RegionParam>,
    #[serde_state(stateless)]
    pub types: IndexVec<TypeVarId, TypeParam>,
    pub const_generics: IndexVec<ConstGenericVarId, ConstGenericParam>,
    // TODO: rename to match [GenericArgs]?
    pub trait_clauses: IndexVec<TraitClauseId, TraitParam>,
    /// The first region in the pair outlives the second region
    pub outlives: Vec<PolyOutlivesPred>,
    /// Constraints over trait associated types
    pub trait_type_constraints: IndexVec<TraitTypeConstraintId, RegionBinder<TraitTypeConstraint>>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("BK"))]
pub enum BinderKind {
    /// The parameters of a generic associated type.
    TraitType(TraitDeclId, AssocTypeId),
    /// The parameters of a trait method. Used in the `methods` lists in trait decls and trait
    /// impls.
    TraitMethod(TraitDeclId, TraitMethodId),
    /// The parameters bound in a non-trait `impl` block. Used in the `Name`s of inherent methods.
    InherentImplBlock,
    /// The parameters bound in a trait `impl` block. Used in the `Name`s of impls and impl items.
    TraitImplBlock,
    /// Binder used for `dyn Trait` existential predicates.
    Dyn,
    /// Some other use of a binder outside the main Charon ast.
    Other,
}

/// A value of type `T` bound by generic parameters. Used in any context where we're adding generic
/// parameters that aren't on the top-level item, e.g. `for<'a>` clauses (uses `RegionBinder` for
/// now), trait methods, GATs (TODO).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct Binder<T> {
    #[cfg_attr(feature = "charon_on_charon", charon::rename("binder_params"))]
    pub params: GenericParams,
    /// Named this way to highlight accesses to the inner value that might be handling parameters
    /// incorrectly. Prefer using helper methods.
    #[cfg_attr(feature = "charon_on_charon", charon::rename("binder_value"))]
    pub skip_binder: T,
    /// The kind of binder this is.
    #[cfg_attr(feature = "charon_on_charon", charon::opaque)]
    pub kind: BinderKind,
}

/// A value of type `T` bound by regions. We should use `binder` instead but this causes name clash
/// issues in the derived ocaml visitors.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(state_implements = DedupSerializerState)] // Avoid corecursive impls due to perfect derive
pub struct RegionBinder<T> {
    #[cfg_attr(feature = "charon_on_charon", charon::rename("binder_regions"))]
    #[serde_state(stateless)]
    pub regions: IndexVec<RegionId, RegionParam>,
    /// Outlives relations involving the bound regions.
    pub outlives: Vec<PolyOutlivesPred>,
    /// Named this way to highlight accesses to the inner value that might be handling parameters
    /// incorrectly. Prefer using helper methods.
    #[cfg_attr(feature = "charon_on_charon", charon::rename("binder_value"))]
    pub skip_binder: T,
}

impl GenericArgs {
    pub fn len(&self) -> usize {
        let GenericArgs {
            regions,
            types,
            const_generics,
            trait_refs,
        } = self;
        regions.len() + types.len() + const_generics.len() + trait_refs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Whether this has any explicit arguments (types, regions or const generics).
    pub fn has_explicits(&self) -> bool {
        !self.regions.is_empty() || !self.types.is_empty() || !self.const_generics.is_empty()
    }
    /// Whether this has any explicit arguments other than regions (types or const generics).
    pub fn has_non_lt_explicits(&self) -> bool {
        !self.types.is_empty() || !self.const_generics.is_empty()
    }
    /// Whether this has any implicit arguments (trait refs).
    pub fn has_implicits(&self) -> bool {
        !self.trait_refs.is_empty()
    }

    pub fn empty() -> Self {
        GenericArgs {
            regions: Default::default(),
            types: Default::default(),
            const_generics: Default::default(),
            trait_refs: Default::default(),
        }
    }

    pub fn new(
        regions: IndexVec<RegionId, Region>,
        types: IndexVec<TypeVarId, Ty>,
        const_generics: IndexVec<ConstGenericVarId, ConstantExpr>,
        trait_refs: IndexVec<TraitClauseId, PolyTraitRef>,
    ) -> Self {
        Self {
            regions,
            types,
            const_generics,
            trait_refs,
        }
    }
    pub fn new_types(types: IndexVec<TypeVarId, Ty>) -> Self {
        Self {
            types,
            ..Self::empty()
        }
    }
    pub fn new_lifetimes(regions: IndexVec<RegionId, Region>) -> Self {
        Self {
            regions,
            ..Self::empty()
        }
    }

    /// Check whether this matches the given `GenericParams`.
    /// TODO: check more things, e.g. that the trait refs use the correct trait and generics.
    pub fn matches(&self, params: &GenericParams) -> bool {
        params.regions.len() == self.regions.len()
            && params.types.len() == self.types.len()
            && params.const_generics.len() == self.const_generics.len()
            && params.trait_clauses.len() == self.trait_refs.len()
    }

    /// Return the same generics, but where we pop the first type arguments.
    /// This is useful for trait references (for pretty printing for instance),
    /// because the first type argument is the type for which the trait is
    /// implemented.
    pub fn pop_first_type_arg(&self) -> (Ty, Self) {
        let mut generics = self.clone();
        let mut it = mem::take(&mut generics.types).into_iter();
        let ty = it.next().unwrap();
        generics.types = it.collect();
        (ty, generics)
    }

    /// Concatenate this set of arguments with another one. Use with care, you must manage the
    /// order of arguments correctly.
    pub fn concat(mut self, other: &Self) -> Self {
        let Self {
            regions,
            types,
            const_generics,
            trait_refs,
        } = other;
        self.regions.clone_extend_from_other(regions);
        self.types.clone_extend_from_other(types);
        self.const_generics.clone_extend_from_other(const_generics);
        self.trait_refs.clone_extend_from_other(trait_refs);
        self
    }

    /// Replace the last regions with the identity regions of `params`. Useful for
    /// items whose trailing regions are bound by an enclosing binder.
    pub fn set_trailing_regions_to_identity(&mut self, params: &GenericParams) {
        assert!(self.regions.len() >= params.regions.len());
        let identity = params
            .regions
            .indices()
            .map(|id| Region::Var(DeBruijnVar::new_at_zero(id)));
        for (a, b) in self.regions.iter_mut().rev().zip(identity.rev()) {
            *a = b;
        }
    }
}

impl RegionArgs {
    pub fn empty() -> Self {
        Self {
            regions: Default::default(),
        }
    }

    pub fn erased(len: usize) -> Self {
        Self::new(std::iter::repeat_n(Region::Erased, len).collect())
    }

    pub fn new(regions: IndexVec<RegionId, Region>) -> Self {
        Self { regions }
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Region> + ExactSizeIterator {
        self.regions.iter()
    }

    pub fn is_empty(&self) -> bool {
        self.regions.is_empty()
    }
}

impl OutlivesPred {
    /// Normalize an outlives bound if it can be (e.g. `&'a T: 'b` becomes `'a: 'b` and `T: 'b`).
    pub fn normalize(&self) -> impl Iterator<Item = Self> + use<'_> {
        let Self(longer, shorter) = self;
        let longers: SeqHashSet<_> = if matches!(longer, Region::Intersection(_))
            || matches!(longer, Region::Llo(ty) if !matches!(ty.kind(), TyKind::TypeVar(_) | TyKind::TraitType(..)))
        {
            // Collect the regions and param types visible from the outside of this type.
            #[derive(Visitor, Default)]
            struct RequireTypeOutlives {
                regions: SeqHashSet<Region>,
                binder_depth: DeBruijnId,
            }

            impl VisitorWithBinderDepth for RequireTypeOutlives {
                fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
                    &mut self.binder_depth
                }
            }

            impl VisitAst for RequireTypeOutlives {
                fn visit<U: AstVisitable>(&mut self, value: &U) -> ControlFlow<Self::Break> {
                    VisitWithBinderDepth::new(self).visit(value)
                }

                fn visit_region(&mut self, region: &Region) -> ControlFlow<Self::Break> {
                    match region {
                        Region::Intersection(_) => self.visit_inner(region),
                        Region::Llo(ty) => self.visit(ty),
                        _ => {
                            if let Some(region) =
                                region.clone().move_from_under_binders(self.binder_depth)
                            {
                                self.regions.insert(region);
                            }
                            ControlFlow::Continue(())
                        }
                    }
                }

                fn visit_ty(&mut self, ty: &Ty) -> ControlFlow<Self::Break> {
                    if matches!(ty.kind(), TyKind::TypeVar(_) | TyKind::TraitType(..)) {
                        if let Some(ty) = ty.clone().move_from_under_binders(self.binder_depth) {
                            self.regions.insert(Region::Llo(ty));
                        }
                        // `T::Assoc: 'a` does not imply `T: 'a`.
                        return ControlFlow::Continue(());
                    }
                    self.visit_inner(ty)
                }
            }

            RequireTypeOutlives::default()
                .visit_by_val_infallible(longer)
                .regions
        } else {
            SeqHashSet::from_iter([longer.clone()])
        };
        longers
            .into_iter()
            .map(move |longer| OutlivesPred(longer, shorter.clone()))
    }
}

impl GenericParams {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Whether this has any explicit arguments (types, regions or const generics).
    pub fn has_explicits(&self) -> bool {
        !self.regions.is_empty() || !self.types.is_empty() || !self.const_generics.is_empty()
    }
    /// Whether this has any implicit arguments (trait clauses, outlives relations, associated type
    /// equality constraints).
    pub fn has_predicates(&self) -> bool {
        !self.trait_clauses.is_empty()
            || !self.outlives.is_empty()
            || !self.trait_type_constraints.is_empty()
    }

    /// Run some sanity checks.
    pub fn check_consistency(&self) {
        // Sanity check: check the clause ids are consistent.
        assert!(
            self.trait_clauses
                .iter()
                .enumerate()
                .all(|(i, c)| c.clause_id.index() == i)
        );

        // Sanity check: region names are pairwise distinct (this caused trouble when generating
        // names for the backward functions in Aeneas): at some point, Rustc introduced names equal
        // to `Some("'_")` for the anonymous regions, instead of using `None` (we now check in
        // [translate_region_name] and ignore names equal to "'_").
        let mut s = HashSet::default();
        for r in &self.regions {
            if let Some(name) = &r.name {
                assert!(
                    !s.contains(name),
                    "Name \"{}\" reused for two different lifetimes",
                    name
                );
                s.insert(name);
            }
        }
    }

    pub fn len(&self) -> usize {
        let GenericParams {
            regions,
            types,
            const_generics,
            trait_clauses,
            outlives,
            trait_type_constraints,
        } = self;
        regions.len()
            + types.len()
            + const_generics.len()
            + trait_clauses.len()
            + outlives.len()
            + trait_type_constraints.len()
    }

    /// Construct a set of generic arguments in the scope of `self` that matches `self` and feeds
    /// each required parameter with itself. E.g. given parameters for `<T, U> where U:
    /// PartialEq<T>`, the arguments would be `<T, U>[TraitClause0]`.
    pub fn identity_args(&self) -> GenericArgs {
        self.identity_args_at_depth(DeBruijnId::zero())
    }

    /// Like `identity_args` but uses variables bound at the given depth.
    pub fn identity_args_at_depth(&self, depth: DeBruijnId) -> GenericArgs {
        GenericArgs {
            regions: self
                .regions
                .map_ref_indexed(|id, _| Region::Var(DeBruijnVar::bound(depth, id))),
            types: self
                .types
                .map_ref_indexed(|id, _| TyKind::TypeVar(DeBruijnVar::bound(depth, id)).into_ty()),
            const_generics: self.const_generics.map_ref_indexed(|id, c| {
                ConstantExpr::new(
                    ConstantExprKind::Var(DeBruijnVar::bound(depth, id)),
                    c.ty.clone(),
                )
            }),
            trait_refs: self
                .trait_clauses
                .map_ref(|clause| clause.identity_tref_at_depth(depth)),
        }
    }

    /// Take the predicates from the another `GenericParams`. This assumes the clause ids etc are
    /// already consistent.
    pub fn take_predicates_from(&mut self, other: GenericParams) {
        assert!(!other.has_explicits());
        let num_clauses = self.trait_clauses.len();
        let GenericParams {
            regions: _,
            types: _,
            const_generics: _,
            trait_clauses,
            outlives,
            trait_type_constraints,
        } = other;
        self.trait_clauses
            .extend(trait_clauses.into_iter().update(|clause| {
                clause.clause_id += num_clauses;
            }));
        self.outlives.extend(outlives);
        self.trait_type_constraints.extend(trait_type_constraints);
    }

    /// Take the predicates from the another `GenericParams`. This assumes that the two
    /// `GenericParams` are independent, hence will shift clause ids if `other` has any
    /// trait refs that reference its own clauses.
    pub fn merge_predicates_from(&mut self, mut other: GenericParams) {
        // Drop the explicits params.
        other.types.clear();
        other.regions.clear();
        other.const_generics.clear();
        // The contents of `other` may refer to its own trait clauses, so we must shift clause ids.
        struct ShiftClausesVisitor(usize);
        impl VarsVisitor for ShiftClausesVisitor {
            fn visit_clause_var(&mut self, v: ClauseDbVar) -> Option<ClauseReplacement> {
                if let DeBruijnVar::Bound(DeBruijnId::ZERO, clause_id) = v {
                    // Replace clause 0 and decrement the others.
                    Some(ClauseReplacement::Var(DeBruijnVar::Bound(
                        DeBruijnId::ZERO,
                        clause_id + self.0,
                    )))
                } else {
                    None
                }
            }
        }
        let num_clauses = self.trait_clauses.len();
        other.visit_vars(&mut ShiftClausesVisitor(num_clauses));
        self.take_predicates_from(other);
    }
}

impl<T> Binder<T> {
    /// Wrap the value in an empty binder, shifting variables appropriately.
    pub fn empty(kind: BinderKind, x: T) -> Self
    where
        T: TyVisitable,
    {
        Binder {
            params: Default::default(),
            skip_binder: x.move_under_binder(),
            kind,
        }
    }
    pub fn new(kind: BinderKind, params: GenericParams, skip_binder: T) -> Self {
        Self {
            params,
            skip_binder,
            kind,
        }
    }

    /// Whether this binder binds any variables.
    pub fn binds_anything(&self) -> bool {
        !self.params.is_empty()
    }

    /// Retreive the contents of this binder if the binder binds no variables. This is the invers
    /// of `Binder::empty`.
    pub fn get_if_binds_nothing(&self) -> Option<T>
    where
        T: TyVisitable + Clone,
    {
        self.params
            .is_empty()
            .then(|| self.skip_binder.clone().move_from_under_binder().unwrap())
    }

    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> Binder<U> {
        Binder {
            params: self.params,
            skip_binder: f(self.skip_binder),
            kind: self.kind,
        }
    }

    pub fn map_ref<U>(&self, f: impl FnOnce(&T) -> U) -> Binder<U> {
        Binder {
            params: self.params.clone(),
            skip_binder: f(&self.skip_binder),
            kind: self.kind.clone(),
        }
    }

    /// Substitute the provided arguments for the variables bound in this binder and return the
    /// substituted inner value.
    pub fn apply(self, args: &GenericArgs) -> T
    where
        T: TyVisitable,
    {
        self.skip_binder.substitute(args)
    }

    /// Like `apply`, but also keep the parameters: predicates mention them and therefore need to
    /// be substituted before use too.
    pub fn apply_keep_params(self, args: &GenericArgs) -> (GenericParams, T)
    where
        T: TyVisitable,
    {
        (
            self.params.substitute(args),
            self.skip_binder.substitute(args),
        )
    }
}

impl<T: AstVisitable> Binder<Binder<T>> {
    /// Flatten two levels of binders into a single one.
    pub fn flatten(self) -> Binder<T> {
        #[derive(Visitor)]
        struct FlattenVisitor<'a> {
            shift_by: &'a GenericParams,
            binder_depth: DeBruijnId,
        }
        impl VisitorWithBinderDepth for FlattenVisitor<'_> {
            fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
                &mut self.binder_depth
            }
        }
        impl VisitAstMut for FlattenVisitor<'_> {
            fn visit<T: AstVisitable>(&mut self, x: &mut T) -> ControlFlow<Self::Break> {
                VisitWithBinderDepth::new(self).visit(x)
            }

            fn enter_de_bruijn_id(&mut self, db_id: &mut DeBruijnId) {
                if *db_id > self.binder_depth {
                    // We started visiting at the inner binder, so in this branch we're either
                    // mentioning the outer binder or a binder further beyond. Either way we
                    // decrease the depth; variables that point to the outer binder don't have to
                    // be shifted.
                    *db_id = db_id.decr();
                }
            }
            fn enter_region(&mut self, x: &mut Region) {
                if let Region::Var(var) = x
                    && let Some(id) = var.bound_at_depth_mut(self.binder_depth)
                {
                    *id += self.shift_by.regions.len();
                }
            }
            fn enter_ty_kind(&mut self, x: &mut TyKind) {
                if let TyKind::TypeVar(var) = x
                    && let Some(id) = var.bound_at_depth_mut(self.binder_depth)
                {
                    *id += self.shift_by.types.len();
                }
            }
            fn enter_constant_expr_kind(&mut self, kind: &mut ConstantExprKind) {
                if let ConstantExprKind::Var(var) = kind
                    && let Some(id) = var.bound_at_depth_mut(self.binder_depth)
                {
                    *id += self.shift_by.const_generics.len();
                }
            }
            fn enter_trait_ref_kind(&mut self, x: &mut TraitRefKind) {
                if let TraitRefKind::Clause(var, _) = x
                    && let Some(id) = var.bound_at_depth_mut(self.binder_depth)
                {
                    *id += self.shift_by.trait_clauses.len();
                }
            }
        }

        // We will concatenate both sets of params.
        let mut outer_params = self.params;

        // The inner value needs to change:
        // - at binder level 0 we shift all variable ids to match the concatenated params;
        // - at binder level > 0 we decrease binding level because there's one fewer binder.
        let mut bound_value = self.skip_binder.skip_binder;
        let _ = bound_value.drive_mut(&mut FlattenVisitor {
            shift_by: &outer_params,
            binder_depth: Default::default(),
        });

        // The inner params must also be updated, as they can refer to themselves and the outer
        // one.
        let mut inner_params = self.skip_binder.params;
        let _ = inner_params.drive_mut(&mut FlattenVisitor {
            shift_by: &outer_params,
            binder_depth: Default::default(),
        });
        inner_params
            .regions
            .iter_mut()
            .for_each(|v| v.index += outer_params.regions.len());
        inner_params
            .types
            .iter_mut()
            .for_each(|v| v.index += outer_params.types.len());
        inner_params
            .const_generics
            .iter_mut()
            .for_each(|v| v.index += outer_params.const_generics.len());
        inner_params
            .trait_clauses
            .iter_mut()
            .for_each(|v| v.clause_id += outer_params.trait_clauses.len());

        let GenericParams {
            regions,
            types,
            const_generics,
            trait_clauses,
            outlives,
            trait_type_constraints,
        } = &inner_params;
        outer_params.regions.clone_extend_from_other(regions);
        outer_params.types.clone_extend_from_other(types);
        outer_params
            .const_generics
            .clone_extend_from_other(const_generics);
        outer_params
            .trait_clauses
            .clone_extend_from_other(trait_clauses);
        outer_params.outlives.extend_from_slice(outlives);
        outer_params
            .trait_type_constraints
            .clone_extend_from_other(trait_type_constraints);

        Binder {
            params: outer_params,
            skip_binder: bound_value,
            kind: BinderKind::Other,
        }
    }
}

impl<T> RegionBinder<T> {
    /// Wrap the value in an empty region binder, shifting variables appropriately.
    pub fn empty(x: T) -> Self
    where
        T: TyVisitable,
    {
        RegionBinder {
            regions: Default::default(),
            outlives: Default::default(),
            skip_binder: x.move_under_binder(),
        }
    }

    /// Whether this binder binds no regions and has no predicates.
    pub fn is_empty(&self) -> bool {
        self.regions.is_empty() && self.outlives.is_empty()
    }

    /// The parameters and predicates introduced by this binder.
    pub fn to_params(&self) -> GenericParams {
        GenericParams {
            regions: self.regions.clone(),
            outlives: self.outlives.clone(),
            ..GenericParams::default()
        }
    }

    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> RegionBinder<U> {
        RegionBinder {
            regions: self.regions,
            outlives: self.outlives,
            skip_binder: f(self.skip_binder),
        }
    }

    pub fn map_ref<U>(&self, f: impl FnOnce(&T) -> U) -> RegionBinder<U> {
        RegionBinder {
            regions: self.regions.clone(),
            outlives: self.outlives.clone(),
            skip_binder: f(&self.skip_binder),
        }
    }

    pub fn map_ref_opt<U>(&self, f: impl FnOnce(&T) -> Option<U>) -> Option<RegionBinder<U>> {
        Some(RegionBinder {
            regions: self.regions.clone(),
            outlives: self.outlives.clone(),
            skip_binder: f(&self.skip_binder)?,
        })
    }

    /// Substitute the bound variables with the given lifetimes.
    pub fn apply(self, args: RegionArgs) -> T
    where
        T: TyVisitable,
    {
        assert_eq!(args.regions.len(), self.regions.len());
        let args = GenericArgs::new_lifetimes(args.regions);
        self.skip_binder.substitute_inner_binder(&args)
    }

    /// Like `apply`, but also keep the predicates: they mention the bound regions and therefore
    /// need to be substituted before use too.
    pub fn apply_keep_params(self, args: RegionArgs) -> (T, Vec<PolyOutlivesPred>)
    where
        T: TyVisitable,
    {
        assert_eq!(args.regions.len(), self.regions.len());
        let args = GenericArgs::new_lifetimes(args.regions);
        (
            self.skip_binder.substitute_inner_binder(&args),
            self.outlives.substitute_inner_binder(&args),
        )
    }

    /// Extract the contents when we now the binder binds nothing.
    #[track_caller]
    pub fn no_bound_vars(self) -> T
    where
        T: TyVisitable,
    {
        assert!(self.regions.is_empty());
        self.skip_binder.move_from_under_binder().unwrap()
    }

    /// Substitute the bound variables with erased lifetimes.
    pub fn erase(self) -> T
    where
        T: TyVisitable,
    {
        let args = RegionArgs::erased(self.regions.len());
        self.apply(args)
    }

    /// Infer how the bound regions of `self` appear in `target`. The returned binder binds the
    /// same regions as `target`; other lifetimes may differ.
    pub fn infer_region_mapping(&self, target: &Self) -> Option<RegionBinder<RegionArgs>>
    where
        T: TyVisitable,
    {
        struct RegionMapping {
            regions: IndexVec<RegionId, Option<Region>>,
            depth: DeBruijnId,
        }

        impl Visitor for RegionMapping {
            type Break = ();
        }

        impl ZipAst for RegionMapping {
            fn visit_region_param(
                &mut self,
                _source: &RegionParam,
                _target: &RegionParam,
            ) -> ControlFlow<()> {
                // Binder positions identify regions; names and metadata need not match.
                ControlFlow::Continue(())
            }

            fn visit_region(&mut self, source: &Region, target: &Region) -> ControlFlow<()> {
                if let (Region::Llo(source), Region::Llo(target)) = (source, target) {
                    return self.visit(source, target);
                }
                if let (Region::Intersection(source), Region::Intersection(target)) =
                    (source, target)
                {
                    return self.visit(source, target);
                }
                // We're only concerned with mapping bound variables.
                if let Region::Var(var @ DeBruijnVar::Bound(depth, _)) = source
                    && *depth <= self.depth
                {
                    if let Some(id) = var.bound_at_depth(self.depth) {
                        let Some(target) = target.clone().move_from_under_binders(self.depth)
                        else {
                            return ControlFlow::Break(());
                        };
                        let mapped = &mut self.regions[id];
                        if let Some(previous) = mapped
                            && *previous != target
                        {
                            return ControlFlow::Break(());
                        }
                        *mapped = Some(target);
                        ControlFlow::Continue(())
                    } else if source != target {
                        ControlFlow::Break(())
                    } else {
                        ControlFlow::Continue(())
                    }
                } else {
                    ControlFlow::Continue(())
                }
            }

            fn visit_region_binder<T: AstVisitable>(
                &mut self,
                source: &RegionBinder<T>,
                target: &RegionBinder<T>,
            ) -> ControlFlow<()> {
                self.depth = self.depth.incr();
                let result = self.visit_inner(source, target);
                self.depth = self.depth.decr();
                result
            }
        }

        let mut mapping = RegionMapping {
            regions: self.regions.map_ref_indexed(|_, _| None),
            depth: DeBruijnId::zero(),
        };
        if ZipAst::visit(&mut mapping, &self.skip_binder, &target.skip_binder).is_break() {
            return None;
        }
        let regions = RegionArgs::new(mapping.regions.into_iter().collect::<Option<_>>()?);
        Some(RegionBinder {
            regions: target.regions.clone(),
            outlives: target.outlives.clone(),
            skip_binder: regions,
        })
    }
}

impl<Id: TypeLevelVar> std::ops::Index<Id> for GenericArgs {
    type Output = Id::Arg;
    fn index(&self, index: Id) -> &Self::Output {
        &Id::get_arg_vec(self)[index]
    }
}
impl<Id: TypeLevelVar> std::ops::IndexMut<Id> for GenericArgs {
    fn index_mut(&mut self, index: Id) -> &mut Self::Output {
        &mut Id::get_arg_vec_mut(self)[index]
    }
}
impl<Id: TypeLevelVar> std::ops::Index<Id> for GenericParams {
    type Output = Id::Param;
    fn index(&self, index: Id) -> &Self::Output {
        &Id::get_param_vec(self)[index]
    }
}
impl<Id: TypeLevelVar> std::ops::IndexMut<Id> for GenericParams {
    fn index_mut(&mut self, index: Id) -> &mut Self::Output {
        &mut Id::get_param_vec_mut(self)[index]
    }
}

impl FromIterator<Region> for RegionArgs {
    fn from_iter<T: IntoIterator<Item = Region>>(iter: T) -> Self {
        Self::new(iter.into_iter().collect())
    }
}
