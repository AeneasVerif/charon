use crate::ast::*;
use derive_generic_visitor::*;
use std::convert::Infallible;
use std::fmt::Debug;
use std::iter::Iterator;

/// Visitor for type-level variables. Used to visit the variables contained in a value, as seen
/// from the outside of the value. This means that any variable bound inside the value will be
/// skipped, and all the seen De Bruijn indices will count from the outside of the value. The
/// returned value, if any, will be put in place of the variable.
pub trait VarsVisitor {
    fn visit_erased_region(&mut self) -> Option<Region> {
        None
    }
    fn visit_region_var(&mut self, _v: RegionDbVar) -> Option<Region> {
        None
    }
    fn visit_type_var(&mut self, _v: TypeDbVar) -> Option<Ty> {
        None
    }
    fn visit_const_generic_var(&mut self, _v: ConstGenericDbVar) -> Option<ConstantExprKind> {
        None
    }
    fn visit_clause_var(&mut self, _v: ClauseDbVar) -> Option<ClauseReplacement> {
        None
    }
    fn visit_self_clause(&mut self) -> Option<TraitRefKind> {
        None
    }
    fn visit_metadata_value(&mut self, _value: &MetadataValue) {}
}

/// A replacement for a clause variable, expressed as seen from the outside of the value being
/// visited.
pub enum ClauseReplacement {
    /// Replace this clause variable with another, which must be for the same predicate. This is
    /// distinct from `Proof` to avoid infinite recursion when calling `apply`.
    Var(ClauseDbVar),
    /// Replace this clause variable with the given proof kind. The proof kind will be instantiated
    /// with the clause regions then used as replacement.
    Proof(RegionBinder<TraitRefKind>),
}

impl From<ClauseDbVar> for ClauseReplacement {
    fn from(var: ClauseDbVar) -> Self {
        Self::Var(var)
    }
}

/// Visitor for the [TyVisitable::substitute] function.
/// This substitutes variables bound at the level where we start to substitute (level 0).
#[derive(Visitor)]
pub(crate) struct SubstVisitor<'a> {
    generics: &'a GenericArgs,
    self_ref: Option<&'a TraitRefKind>,
    /// Whether to substitute explicit variables only (types, regions, const generics).
    explicits_only: bool,
    had_error: bool,
}
impl<'a> SubstVisitor<'a> {
    pub(crate) fn new(
        generics: &'a GenericArgs,
        self_ref: Option<&'a TraitRefKind>,
        explicits_only: bool,
    ) -> Self {
        Self {
            generics,
            self_ref,
            explicits_only,
            had_error: false,
        }
    }

    pub fn visit<T: TyVisitable>(mut self, mut x: T) -> Result<T, GenericsMismatch> {
        if x.type_info().is_closed() {
            return Ok(x);
        }
        x.visit_vars(&mut self);
        if self.had_error {
            Err(GenericsMismatch)
        } else {
            Ok(x)
        }
    }

    /// Returns the value for this variable, if any.
    fn process_var<Id, T>(
        &mut self,
        var: DeBruijnVar<Id>,
        get: impl Fn(Id) -> Option<T>,
    ) -> Option<T>
    where
        Id: Copy,
        DeBruijnVar<Id>: Into<T>,
    {
        match var {
            DeBruijnVar::Bound(dbid, varid) => {
                Some(if let Some(dbid) = dbid.sub(DeBruijnId::one()) {
                    // This is bound outside the binder we're substituting for.
                    DeBruijnVar::Bound(dbid, varid).into()
                } else {
                    match get(varid) {
                        Some(v) => v,
                        None => {
                            self.had_error = true;
                            return None;
                        }
                    }
                })
            }
            DeBruijnVar::Free(..) => None,
        }
    }
}
impl VarsVisitor for SubstVisitor<'_> {
    fn visit_region_var(&mut self, v: RegionDbVar) -> Option<Region> {
        self.process_var(v, |id| self.generics.regions.get(id).cloned())
    }
    fn visit_type_var(&mut self, v: TypeDbVar) -> Option<Ty> {
        self.process_var(v, |id| self.generics.types.get(id).cloned())
    }
    fn visit_const_generic_var(&mut self, v: ConstGenericDbVar) -> Option<ConstantExprKind> {
        self.process_var(v, |id| {
            self.generics
                .const_generics
                .get(id)
                .map(|c| c.kind().clone())
        })
    }
    fn visit_clause_var(&mut self, v: ClauseDbVar) -> Option<ClauseReplacement> {
        if self.explicits_only {
            None
        } else {
            self.process_var(v, |id| {
                let tref = self.generics.trait_refs.get(id)?;
                let bound_kind = tref.0.map_ref(|tref| tref.kind.clone());
                Some(ClauseReplacement::Proof(bound_kind))
            })
        }
    }
    fn visit_self_clause(&mut self) -> Option<TraitRefKind> {
        if self.explicits_only {
            return None;
        }
        Some(self.self_ref.cloned().expect(
            "used `substitute` on an item coming from a trait; \
            use `substitute_with_self` or `substitute_inner_binder` instead.",
        ))
    }
    fn visit_metadata_value(&mut self, _value: &MetadataValue) {
        self.had_error = true;
    }
}

#[derive(Debug)]
pub struct GenericsMismatch;

/// Types that are involved at the type-level and may be substituted around.
pub trait TyVisitable: Sized + AstVisitable {
    /// Compute various bits of information about the contents of this value. See methods on
    /// [`TypeInfo`].
    fn type_info(&self) -> TypeInfo {
        TypeInfo::compute(self)
    }

    /// Visit the variables contained in `self`, as seen from the outside of `self`. This means
    /// that any variable bound inside `self` will be skipped, and all the seen De Bruijn indices
    /// will count from the outside of `self`.
    fn visit_vars(&mut self, v: &mut impl VarsVisitor) {
        #[derive(Visitor)]
        struct Wrap<'v, V> {
            v: &'v mut V,
            depth: DeBruijnId,
        }
        impl<V> VisitorWithBinderDepth for Wrap<'_, V> {
            fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
                &mut self.depth
            }
        }
        impl<V: VarsVisitor> VisitAstMut for Wrap<'_, V> {
            fn visit<T: AstVisitable>(&mut self, x: &mut T) -> ControlFlow<Self::Break> {
                VisitWithBinderDepth::new(self).visit(x)
            }

            fn visit_with_cached_type_info<T: AstVisitable + HashConsable>(
                &mut self,
                value: &mut HashConsed<WithCachedTypeInfo<T>>,
            ) -> ControlFlow<Self::Break> {
                let info = value.type_info();
                if info.max_de_bruijn_id().is_some_and(|max| max >= self.depth)
                    || info.flags.intersects(
                        TypeFlags::MENTIONS_FREE_VAR
                            | TypeFlags::MENTIONS_SELF_CLAUSE
                            | TypeFlags::HAS_ERASED_OR_BODY_REGIONS
                            | TypeFlags::USES_SIZE_METADATA,
                    )
                {
                    self.visit_inner(value)
                } else {
                    Continue(())
                }
            }

            fn exit_region(&mut self, r: &mut Region) {
                match r {
                    Region::Var(var)
                        if let Some(var) = var.move_out_from_depth(self.depth)
                            && let Some(new_r) = self.v.visit_region_var(var) =>
                    {
                        *r = new_r.move_under_binders(self.depth);
                    }
                    Region::Erased | Region::Body(..)
                        if let Some(new_r) = self.v.visit_erased_region() =>
                    {
                        *r = new_r.move_under_binders(self.depth);
                    }
                    _ => (),
                }
            }
            fn exit_ty(&mut self, ty: &mut Ty) {
                if let TyKind::TypeVar(var) = ty.kind()
                    && let Some(var) = var.move_out_from_depth(self.depth)
                    && let Some(new_ty) = self.v.visit_type_var(var)
                {
                    *ty = new_ty.move_under_binders(self.depth);
                }
            }
            fn exit_constant_expr_kind(&mut self, kind: &mut ConstantExprKind) {
                if let ConstantExprKind::Var(var) = kind
                    && let Some(var) = var.move_out_from_depth(self.depth)
                    && let Some(new_cg) = self.v.visit_const_generic_var(var)
                {
                    *kind = new_cg.move_under_binders(self.depth);
                }
            }
            fn exit_trait_ref_kind(&mut self, kind: &mut TraitRefKind) {
                match kind {
                    TraitRefKind::SelfId => {
                        if let Some(new_kind) = self.v.visit_self_clause() {
                            *kind = new_kind.move_under_binders(self.depth);
                        }
                    }
                    TraitRefKind::Clause(var, regions) => {
                        if let Some(var) = var.move_out_from_depth(self.depth)
                            && let Some(replacement) = self.v.visit_clause_var(var)
                        {
                            *kind = match replacement {
                                ClauseReplacement::Var(new_var) => TraitRefKind::Clause(
                                    new_var.move_under_binders(self.depth),
                                    regions.clone(),
                                ),
                                ClauseReplacement::Proof(proof) => {
                                    proof.move_under_binders(self.depth).apply(regions.clone())
                                }
                            };
                        }
                    }
                    _ => {}
                }
            }
            fn enter_metadata_value(&mut self, value: &mut MetadataValue) {
                self.v.visit_metadata_value(value);
            }
        }
        Wrap {
            v,
            depth: DeBruijnId::zero(),
        }
        .visit(self);
    }

    /// Substitute the generic variables inside `self` by replacing them with the provided values.
    /// Note: if `self` is an item that comes from a `TraitDecl`, you must use
    /// `substitute_with_self` or `substitute_inner_binder`, otherwise you'll get panics.
    fn substitute(self, generics: &GenericArgs) -> Self {
        SubstVisitor::new(generics, None, false)
            .visit(self)
            .unwrap()
    }
    /// Substitute the generic variables inside `self` by replacing them with the provided values.
    /// This is appropriate when substituting an inner binder.
    fn substitute_inner_binder(self, generics: &GenericArgs) -> Self {
        self.substitute_with_self(generics, &TraitRefKind::SelfId)
    }
    /// Substitute only the type, region and const generic args.
    fn substitute_explicits(self, generics: &GenericArgs) -> Self {
        SubstVisitor::new(generics, None, true).visit(self).unwrap()
    }
    /// Substitute the generic variables as well as the `TraitRefKind::SelfId` trait ref.
    fn substitute_with_self(self, generics: &GenericArgs, self_ref: &TraitRefKind) -> Self {
        self.try_substitute_with_self(generics, self_ref).unwrap()
    }
    /// Substitute the generic variables as well as the `TraitRefKind::SelfId` trait ref.
    fn substitute_with_tref(self, tref: &TraitRef) -> Self {
        self.substitute_with_self(&tref.trait_decl_ref.generics, &tref.kind)
    }
    /// Substitute the generic variables as well as the `TraitRefKind::SelfId` trait ref.
    fn try_substitute_with_tref(self, tref: &TraitRef) -> Result<Self, GenericsMismatch> {
        self.try_substitute_with_self(&tref.trait_decl_ref.generics, &tref.kind)
    }

    fn try_substitute(self, generics: &GenericArgs) -> Result<Self, GenericsMismatch> {
        SubstVisitor::new(generics, None, false).visit(self)
    }
    fn try_substitute_with_self(
        self,
        generics: &GenericArgs,
        self_ref: &TraitRefKind,
    ) -> Result<Self, GenericsMismatch> {
        SubstVisitor::new(generics, Some(self_ref), false).visit(self)
    }

    /// Move under one binder.
    fn move_under_binder(self) -> Self {
        self.move_under_binders(DeBruijnId::one())
    }

    /// Move under `depth` binders.
    fn move_under_binders(mut self, depth: DeBruijnId) -> Self {
        if !depth.is_zero() {
            let Continue(()) = self.visit_db_id::<Infallible>(|id| {
                *id = id.plus(depth);
                Continue(())
            });
        }
        self
    }

    /// Move from under one binder.
    fn move_from_under_binder(self) -> Option<Self> {
        self.move_from_under_binders(DeBruijnId::one())
    }

    /// Move the value out of `depth` binders. Returns `None` if it contains a variable bound in
    /// one of these `depth` binders.
    fn move_from_under_binders(mut self, depth: DeBruijnId) -> Option<Self> {
        match self.type_info().max_de_bruijn_id() {
            None => return Some(self),
            Some(max) if max < depth => return None,
            Some(_) => {}
        }
        self.visit_db_id::<()>(|id| match id.sub(depth) {
            Some(sub) => {
                *id = sub;
                Continue(())
            }
            None => Break(()),
        })
        .is_continue()
        .then_some(self)
    }

    /// Visit the de Bruijn ids contained in `self`, as seen from the outside of `self`. This means
    /// that any variable bound inside `self` will be skipped, and all the seen indices will count
    /// from the outside of self.
    fn visit_db_id<B>(
        &mut self,
        f: impl FnMut(&mut DeBruijnId) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        if self.type_info().max_de_bruijn_id().is_none() {
            return Continue(());
        }

        struct Wrap<F> {
            f: F,
            depth: DeBruijnId,
        }
        impl<B, F> Visitor for Wrap<F>
        where
            F: FnMut(&mut DeBruijnId) -> ControlFlow<B>,
        {
            type Break = B;
        }
        impl<F> VisitorWithBinderDepth for Wrap<F> {
            fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
                &mut self.depth
            }
        }
        impl<B, F> VisitAstMut for Wrap<F>
        where
            F: FnMut(&mut DeBruijnId) -> ControlFlow<B>,
        {
            fn visit<T: AstVisitable>(&mut self, x: &mut T) -> ControlFlow<Self::Break> {
                VisitWithBinderDepth::new(self).visit(x)
            }

            fn visit_with_cached_type_info<T: AstVisitable + HashConsable>(
                &mut self,
                value: &mut HashConsed<WithCachedTypeInfo<T>>,
            ) -> ControlFlow<Self::Break> {
                if value
                    .type_info()
                    .max_de_bruijn_id()
                    .is_none_or(|max| max < self.depth)
                {
                    Continue(())
                } else {
                    self.visit_inner(value)
                }
            }

            fn visit_de_bruijn_id(&mut self, x: &mut DeBruijnId) -> ControlFlow<Self::Break> {
                if let Some(mut shifted) = x.sub(self.depth) {
                    (self.f)(&mut shifted)?;
                    *x = shifted.plus(self.depth)
                }
                Continue(())
            }
        }
        Wrap {
            f,
            depth: DeBruijnId::zero(),
        }
        .visit(self)
    }

    /// Whether this value mentions any region var of its environment.
    fn has_escaping_region_var(&self) -> bool {
        struct HasEscapingRegionVar {
            binder_depth: DeBruijnId,
        }

        impl Visitor for HasEscapingRegionVar {
            type Break = ();
        }

        impl VisitorWithBinderDepth for HasEscapingRegionVar {
            fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
                &mut self.binder_depth
            }
        }

        impl VisitAst for HasEscapingRegionVar {
            fn visit<T: AstVisitable>(&mut self, x: &T) -> ControlFlow<Self::Break> {
                VisitWithBinderDepth::new(self).visit(x)
            }

            fn visit_region(&mut self, region: &Region) -> ControlFlow<Self::Break> {
                match region {
                    Region::Var(DeBruijnVar::Bound(dbid, _)) if *dbid >= self.binder_depth => {
                        ControlFlow::Break(())
                    }
                    _ => self.visit_inner(region),
                }
            }
        }

        HasEscapingRegionVar {
            binder_depth: DeBruijnId::ZERO,
        }
        .visit(self)
        .is_break()
    }

    /// Collect the regions contained in `self`.
    fn collect_regions(&self) -> SeqHashSet<Region> {
        #[derive(Default, Visitor)]
        struct CollectRegions {
            depth: DeBruijnId,
            regions: SeqHashSet<Region>,
        }
        impl VisitorWithBinderDepth for CollectRegions {
            fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
                &mut self.depth
            }
        }
        impl VisitAst for CollectRegions {
            fn visit<U: AstVisitable>(&mut self, value: &U) -> ControlFlow<Self::Break> {
                VisitWithBinderDepth::new(self).visit(value)
            }
            fn enter_region(&mut self, region: &Region) {
                if let Some(region) = region.clone().move_from_under_binders(self.depth)
                    && !region.is_erased()
                {
                    self.regions.insert(region);
                }
            }
        }
        CollectRegions::default()
            .visit_by_val_infallible(self)
            .regions
    }

    /// Replace all the regions by the output of the provided function. Binders levels are handled
    /// automatically.
    fn replace_regions(mut self, f: impl FnMut() -> Region) -> Self {
        if !self.type_info().has_region() {
            return self;
        }

        #[derive(Visitor)]
        struct RefreshRegions<F>(F);
        impl<F: FnMut() -> Region> VarsVisitor for RefreshRegions<F> {
            fn visit_region_var(&mut self, _v: RegionDbVar) -> Option<Region> {
                Some((self.0)())
            }
            fn visit_erased_region(&mut self) -> Option<Region> {
                Some((self.0)())
            }
        }
        self.visit_vars(&mut RefreshRegions(f));
        self
    }

    /// Replace all the erased regions by the output of the provided function. Binders levels are
    /// handled automatically.
    fn replace_erased_regions(mut self, f: impl FnMut() -> Region) -> Self {
        if !self.type_info().has_erased_or_body_regions() {
            return self;
        }

        #[derive(Visitor)]
        struct RefreshErasedRegions<F>(F);
        impl<F: FnMut() -> Region> VarsVisitor for RefreshErasedRegions<F> {
            fn visit_erased_region(&mut self) -> Option<Region> {
                Some((self.0)())
            }
        }
        self.visit_vars(&mut RefreshErasedRegions(f));
        self
    }

    /// Compare two values, ignoring regions mismatches.
    fn eq_modulo_regions(&self, other: &Self) -> bool {
        struct EqModuloRegions;
        impl Visitor for EqModuloRegions {
            type Break = ();
        }
        impl ZipAst for EqModuloRegions {
            fn visit_region(&mut self, _: &Region, _: &Region) -> ControlFlow<Self::Break> {
                ControlFlow::Continue(())
            }
        }
        EqModuloRegions.visit(self, other).is_continue()
    }
}

impl<T: AstVisitable> TyVisitable for T {}

/// A value of type `T` applied to some `GenericArgs`, except we havent applied them yet to avoid a
/// deep clone.
#[derive(Debug, Clone)]
pub struct Substituted<'a, T> {
    pub val: &'a T,
    pub generics: &'a GenericArgs,
    pub trait_self: Option<&'a TraitRefKind>,
}

impl<'a, T> Substituted<'a, T> {
    pub fn new(val: &'a T, generics: &'a GenericArgs) -> Self {
        Self {
            val,
            generics,
            trait_self: None,
        }
    }
    pub fn new_for_trait(
        val: &'a T,
        generics: &'a GenericArgs,
        trait_self: &'a TraitRefKind,
    ) -> Self {
        Self {
            val,
            generics,
            trait_self: Some(trait_self),
        }
    }
    pub fn new_for_trait_ref(val: &'a T, tref: &'a TraitRef) -> Self {
        Self {
            val,
            generics: &tref.trait_decl_ref.generics,
            trait_self: Some(&tref.kind),
        }
    }

    pub fn rebind<U>(&self, val: &'a U) -> Substituted<'a, U> {
        Substituted {
            val,
            generics: self.generics,
            trait_self: self.trait_self,
        }
    }

    pub fn substitute(&self) -> T
    where
        T: TyVisitable + Clone,
    {
        self.try_substitute().unwrap()
    }
    pub fn try_substitute(&self) -> Result<T, GenericsMismatch>
    where
        T: TyVisitable + Clone,
    {
        match self.trait_self {
            None => self.val.clone().try_substitute(self.generics),
            Some(trait_self) => self
                .val
                .clone()
                .try_substitute_with_self(self.generics, trait_self),
        }
    }

    pub fn iter<Item: 'a>(&self) -> impl Iterator<Item = Substituted<'a, Item>>
    where
        &'a T: IntoIterator<Item = &'a Item>,
    {
        self.val.into_iter().map(move |x| self.rebind(x))
    }
}

/// A value of type `T` bound by the generic parameters of item
/// `item`. Used when dealing with multiple items at a time, to
/// ensure we don't mix up generics.
///
/// To get the value, use `under_binder_of` or `subst_for`.
#[derive(Debug, Copy, Clone)]
pub struct ItemBinder<ItemId, T> {
    pub item_id: ItemId,
    val: T,
}

impl<ItemId, T> ItemBinder<ItemId, T>
where
    ItemId: Debug + Copy + PartialEq,
{
    pub fn new(item_id: ItemId, val: T) -> Self {
        Self { item_id, val }
    }

    pub fn as_ref(&self) -> ItemBinder<ItemId, &T> {
        ItemBinder {
            item_id: self.item_id,
            val: &self.val,
        }
    }

    pub fn map_bound<U>(self, f: impl FnOnce(T) -> U) -> ItemBinder<ItemId, U> {
        ItemBinder {
            item_id: self.item_id,
            val: f(self.val),
        }
    }

    fn assert_item_id(&self, item_id: ItemId) {
        assert_eq!(
            self.item_id, item_id,
            "Trying to use item bound for {:?} as if it belonged to {:?}",
            self.item_id, item_id
        );
    }

    /// Assert that the value is bound for item `item_id`, and returns it. This is used when we
    /// plan to store the returned value inside that item.
    pub fn under_binder_of(self, item_id: ItemId) -> T {
        self.assert_item_id(item_id);
        self.val
    }

    /// Given generic args for `item_id`, assert that the value is bound for `item_id` and
    /// substitute it with the provided generic arguments. Because the arguments are bound in the
    /// context of another item, so it the resulting substituted value.
    pub fn substitute<OtherItem: Debug + Copy + PartialEq>(
        self,
        args: ItemBinder<OtherItem, &GenericArgs>,
    ) -> ItemBinder<OtherItem, T>
    where
        ItemId: Into<ItemId>,
        T: TyVisitable,
    {
        args.map_bound(|args| self.val.substitute(args))
    }
}

/// Dummy item identifier that represents the current item when not ambiguous.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct CurrentItem;

impl<T> ItemBinder<CurrentItem, T> {
    pub fn under_current_binder(self) -> T {
        self.val
    }
}
