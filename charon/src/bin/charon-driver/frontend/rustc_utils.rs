use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use rustc_hir::def::DefKind as RDefKind;
use rustc_middle::infer::canonical::QueryRegionConstraints;
use rustc_middle::ty::relate::{
    Relate, RelateResult, TypeRelation, relate_args_with_variances, structurally_relate_consts,
    structurally_relate_tys,
};
use rustc_middle::{mir, ty};
use rustc_span::kw;

use crate::frontend::prelude::*;

/// Collects the trait clauses needed to make a type alias well-formed, as Rust itself does not
/// require type aliases to declare the clauses they use.
pub fn type_alias_trait_clauses<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    alias_ty: ty::Ty<'tcx>,
) -> Vec<ty::Clause<'tcx>> {
    use ty::{TypeSuperVisitable, TypeVisitable, Upcast};

    struct Collector<'tcx> {
        tcx: ty::TyCtxt<'tcx>,
        clauses: Vec<ty::Clause<'tcx>>,
        seen: HashSet<ty::Clause<'tcx>>,
        visited: HashSet<ty::Ty<'tcx>>,
    }

    impl<'tcx> Collector<'tcx> {
        fn collect(&mut self, clause: ty::TraitClause<'tcx>) {
            // Make a `for<...>` clause that binds all the regions that escape the clause.
            let mut regions = HashMap::default();
            let mut bound_vars = Vec::new();
            let clause = ty::fold_regions(self.tcx, clause, |region, depth| {
                let ty::ReBound(ty::BoundVarIndexKind::Bound(db), mut br) = region.kind() else {
                    return region;
                };
                br.var = *regions
                    .entry((db.shifted_out(depth.as_u32()), br))
                    .or_insert_with(|| {
                        let var = ty::BoundVar::from_usize(bound_vars.len());
                        bound_vars.push(ty::BoundVariableKind::Region(br.kind));
                        var
                    });
                ty::Region::new_bound(self.tcx, depth, br)
            });
            let clause =
                ty::Binder::bind_with_vars(clause, self.tcx.mk_bound_variable_kinds(&bound_vars));
            let key = self.tcx.anonymize_bound_vars(clause).upcast(self.tcx);
            if self.seen.insert(key) {
                self.clauses.push(clause.upcast(self.tcx));
            }
        }
    }

    impl<'tcx> ty::TypeVisitor<ty::TyCtxt<'tcx>> for Collector<'tcx> {
        fn visit_ty(&mut self, ty: ty::Ty<'tcx>) {
            if !self.visited.insert(ty) {
                return;
            }
            ty.super_visit_with(self);
            let (def_id, args) = match ty.kind() {
                ty::Adt(adt, args) => (adt.did(), *args),
                ty::Alias(_, alias) if matches!(alias.kind, ty::AliasTyKind::Projection { .. }) => {
                    self.collect(ty::TraitClause {
                        trait_ref: alias.trait_ref(self.tcx),
                        polarity: ty::ClausePolarity::Positive,
                    });
                    (alias_ty_kind_def_id(alias.kind), alias.args)
                }
                _ => return,
            };
            // ADTs and associated types can have their own required trait clauses.
            for (clause, _) in self.tcx.clauses_of(def_id).instantiate_own(self.tcx, args) {
                if let Some(clause) = clause.skip_normalization().as_trait_clause() {
                    self.collect(clause.skip_binder());
                }
            }
        }
    }

    let mut collector = Collector {
        tcx,
        clauses: Vec::new(),
        seen: HashSet::default(),
        visited: HashSet::default(),
    };
    alias_ty.visit_with(&mut collector);
    collector.clauses
}

/// The data of a user annotation, bound in an existentially-quantified binder.
pub type UserAnnotation<'tcx> = ty::Binder<'tcx, UserAnnotationData<'tcx>>;
/// The data of a user annotation: for each used projection we get the type of the corresponding
/// place, and we record outlives predicates that must hold. The first vec matches the input list
/// of projections, the second is free-form.
pub type UserAnnotationData<'tcx> = (Vec<ty::Ty<'tcx>>, Vec<ty::Clause<'tcx>>);
/// Denotes a subplace of a user annotation, e.g. in `let Foo { x, .. }: Self = ...;` the
/// annotation will have a projection for `x`.
pub type UserAnnotationProj = Vec<mir::ProjectionKind>;

/// Convert a type annotation into data we can use, by fetching the types that rustc inferred and
/// gathering the predicates that still need to be checked at borrowck time.
pub fn translate_user_annotation<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    owner: RDefId,
    annotation: &ty::CanonicalUserTypeAnnotation<'tcx>,
    projections: &[UserAnnotationProj],
) -> Result<UserAnnotation<'tcx>, String> {
    use rustc_trait_selection::infer::{RegionVariableOrigin, TyCtxtInferExt};
    use rustc_trait_selection::traits::query::type_op::{AscribeUserType, Normalize, TypeOp};
    use ty::{TypeVisitableExt, Upcast};

    let span = annotation.span;
    let owner = tcx.typeck_root_def_id(owner).as_local().unwrap();
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(typing_env);

    let (user_ty, _) = infcx.instantiate_canonical(span, &annotation.user_ty);
    let user_ty = ty::fold_regions(tcx, user_ty, |r, _| {
        if r.is_erased() {
            infcx.next_region_var(RegionVariableOrigin::Misc(span))
        } else {
            r
        }
    });
    let inferred_ty = ty::fold_regions(tcx, annotation.inferred_ty, |_, _| {
        infcx.next_region_var(RegionVariableOrigin::Misc(span))
    });

    // Compute the inferred type of the place, and constraints needed to match it with the
    // user-provided type.
    let (projected_tys, constraints): (Vec<ty::Ty<'tcx>>, QueryRegionConstraints<'tcx>) = {
        let mut all_constraints: Vec<Option<&'tcx QueryRegionConstraints<'tcx>>> = Vec::new();

        // `AscribeUserType` needs a normalized type.
        let normalized = param_env
            .and(Normalize {
                value: ty::set_opaques_to_non_rigid(tcx, inferred_ty),
            })
            .fully_perform(&infcx, owner, span)
            .map_err(|_| "could not normalize inferred annotation type".to_owned())?;
        let inferred_ty = normalized.output;
        all_constraints.push(normalized.constraints);

        let ascribe_result = param_env
            .and(AscribeUserType {
                mir_ty: inferred_ty,
                user_ty,
            })
            .fully_perform(&infcx, owner, span)
            .map_err(|_| "could not recover user type ascription".to_owned())?;
        all_constraints.push(ascribe_result.constraints);

        let mut projected_tys = Vec::new();
        for projections in projections {
            let mut projected_ty = mir::PlaceTy::from_ty(inferred_ty);
            let mut iter = projections.iter();
            loop {
                let resolved = param_env
                    .and(Normalize {
                        value: ty::Unnormalized::new_wip(projected_ty.ty),
                    })
                    .fully_perform(&infcx, owner, span)
                    .map_err(|_| "could not normalize user type projection".to_owned())?;
                projected_ty.ty = resolved.output;
                all_constraints.push(resolved.constraints);
                let Some(projection) = iter.next() else { break };
                if matches!(
                    projection,
                    mir::ProjectionElem::OpaqueCast(())
                        | mir::ProjectionElem::UnwrapUnsafeBinder(())
                ) {
                    return Err("unsupported cast in user type projection".into());
                }
                projected_ty = projected_ty.projection_ty_core(
                    tcx,
                    projection,
                    |ty, variant, field, ()| {
                        mir::PlaceTy::field_ty(tcx, ty, variant, field).skip_normalization()
                    },
                    |()| unreachable!(),
                );
            }
            projected_tys.push(projected_ty.ty);
        }

        // Merge the constraints we got from normalizing, relating and projecting.
        let mut constraints: QueryRegionConstraints<'tcx> = Default::default();
        for c in all_constraints.into_iter().flatten() {
            constraints
                .constraints
                .extend(c.constraints.iter().copied());
            constraints
                .assumptions
                .extend(c.assumptions.iter().copied());
        }

        (projected_tys, constraints)
    };

    // Apply the region equality constraints to remove redundant regions.
    let (projected_tys, constraints) = {
        let cause = rustc_middle::traits::ObligationCause::dummy_with_span(span);
        for constraint in &constraints.constraints {
            if let ty::RegionConstraint::Eq(eq @ ty::RegionEqPredicate(lhs, rhs)) =
                constraint.constraint
                && [lhs, rhs]
                    .into_iter()
                    .all(|r| infcx.universe_of_region(r) == ty::UniverseIndex::ROOT)
            {
                infcx.register_region_eq_constraint(eq, constraint.visible_for_leak_check, &cause);
            }
        }
        infcx.deeply_resolve_via_unification_table((projected_tys, constraints))
    };

    // Turn the constraints into clauses.
    let clauses: Vec<ty::Clause<'tcx>> = {
        if !constraints.assumptions.is_empty() {
            return Err("unsupported assumptions in user type ascription constraints".into());
        }
        let mut clauses = Vec::new();
        let mut push_clause = |kind| clauses.push(ty::Binder::dummy(kind).upcast(tcx));
        for constraint in constraints.constraints {
            match constraint.constraint {
                ty::RegionConstraint::Outlives(ty::OutlivesClause(lhs, rhs)) => {
                    let clause = match lhs.kind() {
                        ty::GenericArgKind::Lifetime(lhs) => {
                            ty::ClauseKind::RegionOutlives(ty::OutlivesClause(lhs, rhs))
                        }
                        ty::GenericArgKind::Type(lhs) => {
                            ty::ClauseKind::TypeOutlives(ty::OutlivesClause(lhs, rhs))
                        }
                        ty::GenericArgKind::Const(_) => {
                            return Err("const outlives constraint in user type ascription".into());
                        }
                    };
                    push_clause(clause);
                }
                ty::RegionConstraint::Eq(ty::RegionEqPredicate(lhs, rhs)) => {
                    if lhs != rhs {
                        // Equality is the conjunction of the two outlives relations.
                        for (lhs, rhs) in [(lhs, rhs), (rhs, lhs)] {
                            push_clause(ty::ClauseKind::RegionOutlives(ty::OutlivesClause(
                                lhs, rhs,
                            )));
                        }
                    }
                }
            }
        }
        clauses
    };

    // Bind all the inferred regions in a binder.
    let bound = {
        let value = (projected_tys, clauses);
        if value.has_non_region_infer() || value.has_non_region_placeholders() {
            return Err("unresolved type or const in user type ascription".into());
        }
        let mut regions = HashMap::default();
        let mut bound_vars = Vec::new();
        let mut unsupported_region = false;
        let value = ty::fold_regions(tcx, value, |region, depth| match region.kind() {
            ty::ReVar(_) if infcx.universe_of_region(region) == ty::UniverseIndex::ROOT => {
                let var = *regions.entry(region).or_insert_with(|| {
                    let var = ty::BoundVar::from_usize(bound_vars.len());
                    bound_vars.push(ty::BoundVariableKind::Region(ty::BoundRegionKind::Anon));
                    var
                });
                ty::Region::new_bound(
                    tcx,
                    depth,
                    ty::BoundRegion {
                        var,
                        kind: ty::BoundRegionKind::Anon,
                    },
                )
            }
            ty::ReVar(_) | ty::RePlaceholder(_) | ty::ReErased => {
                unsupported_region = true;
                region
            }
            _ => region,
        });
        if unsupported_region {
            return Err("unsupported region in user type ascription constraints".into());
        }
        ty::Binder::bind_with_vars(value, tcx.mk_bound_variable_kinds(&bound_vars))
    };

    Ok(bound)
}

/// Computes the variance of each region bound by `sig`.
///
/// This follows rustc's `FunctionalVariances` helper from the `impl_trait_overcaptures` lint.
pub fn fn_sig_bound_region_variances<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    sig: ty::PolyFnSig<'tcx>,
) -> HashMap<ty::BoundVar, ty::Variance> {
    struct FunctionalVariances<'tcx> {
        tcx: ty::TyCtxt<'tcx>,
        variances: HashMap<ty::BoundVar, ty::Variance>,
        ambient_variance: ty::Variance,
        target_binder: ty::DebruijnIndex,
    }

    impl<'tcx> TypeRelation<ty::TyCtxt<'tcx>> for FunctionalVariances<'tcx> {
        fn cx(&self) -> ty::TyCtxt<'tcx> {
            self.tcx
        }

        fn relate_ty_args(
            &mut self,
            a_ty: ty::Ty<'tcx>,
            _: ty::Ty<'tcx>,
            def_id: rustc_hir::def_id::DefId,
            a_args: ty::GenericArgs<'tcx>,
            b_args: ty::GenericArgs<'tcx>,
            _: impl FnOnce(ty::GenericArgs<'tcx>) -> ty::Ty<'tcx>,
        ) -> RelateResult<'tcx, ty::Ty<'tcx>> {
            relate_args_with_variances(self, self.tcx.variances_of(def_id), a_args, b_args)?;
            Ok(a_ty)
        }

        fn relate_with_variance<T: Relate<ty::TyCtxt<'tcx>>>(
            &mut self,
            variance: ty::Variance,
            _: ty::VarianceDiagInfo<ty::TyCtxt<'tcx>>,
            a: T,
            b: T,
        ) -> RelateResult<'tcx, T> {
            let old_variance = self.ambient_variance;
            self.ambient_variance = self.ambient_variance.xform(variance);
            let result = self.relate(a, b);
            self.ambient_variance = old_variance;
            result
        }

        fn tys(&mut self, a: ty::Ty<'tcx>, b: ty::Ty<'tcx>) -> RelateResult<'tcx, ty::Ty<'tcx>> {
            structurally_relate_tys(self, a, b)
        }

        fn regions(
            &mut self,
            a: ty::Region<'tcx>,
            _: ty::Region<'tcx>,
        ) -> RelateResult<'tcx, ty::Region<'tcx>> {
            if let ty::ReBound(ty::BoundVarIndexKind::Bound(binder), ty::BoundRegion { var, .. }) =
                a.kind()
                && binder == self.target_binder
            {
                self.variances
                    .entry(var)
                    .and_modify(|old| *old = unify_variances(*old, self.ambient_variance))
                    .or_insert(self.ambient_variance);
            }
            Ok(a)
        }

        fn consts(
            &mut self,
            a: ty::Const<'tcx>,
            b: ty::Const<'tcx>,
        ) -> RelateResult<'tcx, ty::Const<'tcx>> {
            structurally_relate_consts(self, a, b)
        }

        fn binders<T>(
            &mut self,
            a: ty::Binder<'tcx, T>,
            b: ty::Binder<'tcx, T>,
        ) -> RelateResult<'tcx, ty::Binder<'tcx, T>>
        where
            T: Relate<ty::TyCtxt<'tcx>>,
        {
            let old_target_binder = self.target_binder;
            self.target_binder = self.target_binder.shifted_in(1);
            let result = self.relate(a.skip_binder(), b.skip_binder());
            self.target_binder = old_target_binder;
            result?;
            Ok(a)
        }
    }

    fn unify_variances(a: ty::Variance, b: ty::Variance) -> ty::Variance {
        match (a, b) {
            (ty::Bivariant, other) | (other, ty::Bivariant) => other,
            (ty::Invariant, _) | (_, ty::Invariant) => ty::Invariant,
            (ty::Contravariant, ty::Covariant) | (ty::Covariant, ty::Contravariant) => {
                ty::Invariant
            }
            (ty::Contravariant, ty::Contravariant) => ty::Contravariant,
            (ty::Covariant, ty::Covariant) => ty::Covariant,
        }
    }

    let mut relation = FunctionalVariances {
        tcx,
        variances: HashMap::default(),
        // `Relate for FnSig` makes inputs contravariant. We are computing the variance of the
        // signature's own bound parameters, so cancel that outer function-type variance. Nested
        // function types still introduce their own contravariance as usual.
        ambient_variance: ty::Contravariant,
        target_binder: ty::INNERMOST,
    };
    relation
        .relate(sig.skip_binder(), sig.skip_binder())
        .expect("a signature must relate to itself");

    // A bound region that does not occur in the signature is bivariant.
    for (index, var) in sig.bound_vars().iter().enumerate() {
        if matches!(var, ty::BoundVariableKind::Region(_)) {
            relation
                .variances
                .entry(ty::BoundVar::from_usize(index))
                .or_insert(ty::Bivariant);
        }
    }
    relation.variances
}

/// Instantiate this binder with the provided args. Use `None` if the args are known to be the
/// identity args.
pub fn inst_binder<'tcx, T>(
    tcx: ty::TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    args: Option<ty::GenericArgs<'tcx>>,
    x: ty::EarlyBinder<'tcx, T>,
) -> T
where
    T: ty::TypeFoldable<ty::TyCtxt<'tcx>> + Clone,
{
    match args {
        None => x.instantiate_identity().skip_normalization(),
        Some(args) => {
            let x = x.instantiate(tcx, args).skip_normalization();
            normalize(tcx, typing_env, ty::set_aliases_to_non_rigid(tcx, x))
        }
    }
}

/// Instantiate this value with the provided args. Use `None` if the args are known to be the
/// identity args.
pub fn substitute<'tcx, T>(
    tcx: ty::TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    args: Option<ty::GenericArgs<'tcx>>,
    x: T,
) -> T
where
    T: ty::TypeFoldable<ty::TyCtxt<'tcx>>,
{
    inst_binder(tcx, typing_env, args, ty::EarlyBinder::bind(tcx, x))
}

/// Closures and inline consts have special type params that are used as inference variables. After
/// analysis, they can be computed from the rest of the args (modulo some erased regions). This
/// computes the identity args for this `def_id` with the inference ars properly inferred.
pub fn identity_args_with_inferred<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    def_id: RDefId,
) -> ty::GenericArgs<'tcx> {
    match tcx.def_kind(def_id) {
        RDefKind::Closure | RDefKind::SyntheticCoroutineBody => {
            let type_of = tcx
                .type_of(def_id)
                .instantiate_identity()
                .skip_normalization();
            let args = match *type_of.kind() {
                ty::Closure(_, args) | ty::Coroutine(_, args) => args,
                _ => unreachable!(),
            };
            // `type_of` erases too much; use the parent args as a base.
            let parent = tcx.generics_of(def_id).parent.unwrap();
            args.rebase_onto(tcx, parent, ty::GenericArgs::identity_for_item(tcx, parent))
        }
        RDefKind::AnonConst
            if tcx.anon_const_kind(def_id) == ty::AnonConstKind::NonTypeSystemInline =>
        {
            // `tcx.type_of` fetches its result from the provided arguments, which circularly can't
            // help us. We get the real type from the MIR body which is sad but works.
            let get_ret_ty = |body: &mir::Body<'tcx>| body.local_decls[mir::Local::ZERO].ty;
            let ret_ty = mir_kinds::CTFE::get_mir(tcx, def_id, get_ret_ty)
                .or_else(|| mir_kinds::Optimized::get_mir(tcx, def_id, get_ret_ty))
                .expect("could not compute the type of this inline const: {def_id:?}");
            let mut args = ty::GenericArgs::identity_for_item(tcx, def_id)
                .as_slice()
                .to_vec();
            *args
                .last_mut()
                .expect("inline const has a return type parameter") = ret_ty.into();
            tcx.mk_args_from_iter(args.into_iter())
        }
        _ => ty::GenericArgs::identity_for_item(tcx, def_id),
    }
}

/// Replace each erased region in this value with a fresh placeholder region.
pub fn unerase_lifetimes<'tcx, T>(
    s: &impl BaseState<'tcx>,
    val: T,
    new_region_name: Symbol,
) -> (T, Vec<ty::PlaceholderRegion<'tcx>>)
where
    T: ty::TypeFoldable<ty::TyCtxt<'tcx>>,
{
    let tcx = s.base().tcx;
    let mut extra_regions = Vec::new();
    let val = ty::fold_regions(tcx, val, |region, _| {
        if region.is_erased() {
            let placeholder = ty::PlaceholderRegion::new(
                ty::UniverseIndex::ROOT,
                ty::BoundRegion {
                    var: ty::BoundVar::from_usize(extra_regions.len()),
                    kind: ty::BoundRegionKind::NamedForPrinting(new_region_name),
                },
            );
            extra_regions.push(placeholder);
            ty::Region::new_placeholder(tcx, placeholder)
        } else {
            region
        }
    });
    (val, extra_regions)
}

/// Takes two values that differ only in their regions, where `template` has placeholder regions
/// used each once in the places that they differ. Returns a mapping from those placeholders to the
/// corresponding regions in `actual`.
pub fn match_region_args<'tcx, T: Relate<ty::TyCtxt<'tcx>>>(
    tcx: ty::TyCtxt<'tcx>,
    template: T,
    actual: T,
) -> Result<HashMap<ty::PlaceholderRegion<'tcx>, ty::Region<'tcx>>, ty::error::TypeError<'tcx>> {
    struct RegionMapping<'tcx> {
        tcx: ty::TyCtxt<'tcx>,
        args: HashMap<ty::PlaceholderRegion<'tcx>, ty::Region<'tcx>>,
        depth: u32,
    }

    impl<'tcx> TypeRelation<ty::TyCtxt<'tcx>> for RegionMapping<'tcx> {
        fn cx(&self) -> ty::TyCtxt<'tcx> {
            self.tcx
        }

        fn regions(
            &mut self,
            source: ty::Region<'tcx>,
            target: ty::Region<'tcx>,
        ) -> RelateResult<'tcx, ty::Region<'tcx>> {
            if let ty::RePlaceholder(placeholder) = source.kind() {
                let target =
                    if let ty::ReBound(ty::BoundVarIndexKind::Bound(db), br) = target.kind() {
                        if db.as_u32() < self.depth {
                            return Err(ty::error::TypeError::RegionsPlaceholderMismatch);
                        }
                        ty::Region::new_bound(self.tcx, db.shifted_out(self.depth), br)
                    } else {
                        target
                    };
                let slot = self
                    .args
                    .entry(placeholder)
                    .or_insert(self.tcx.lifetimes.re_erased);
                if slot.is_erased() || *slot == target {
                    *slot = target;
                } else {
                    return Err(ty::error::TypeError::RegionsPlaceholderMismatch);
                }
            }
            Ok(source)
        }

        fn relate_with_variance<T: Relate<ty::TyCtxt<'tcx>>>(
            &mut self,
            _: ty::Variance,
            _: ty::VarianceDiagInfo<ty::TyCtxt<'tcx>>,
            a: T,
            b: T,
        ) -> RelateResult<'tcx, T> {
            self.relate(a, b)
        }

        fn relate_ty_args(
            &mut self,
            a_ty: ty::Ty<'tcx>,
            _: ty::Ty<'tcx>,
            _: rustc_span::def_id::DefId,
            a_args: ty::GenericArgs<'tcx>,
            b_args: ty::GenericArgs<'tcx>,
            _: impl FnOnce(ty::GenericArgs<'tcx>) -> ty::Ty<'tcx>,
        ) -> RelateResult<'tcx, ty::Ty<'tcx>> {
            self.relate(a_args, b_args)?;
            Ok(a_ty)
        }

        fn tys(&mut self, a: ty::Ty<'tcx>, b: ty::Ty<'tcx>) -> RelateResult<'tcx, ty::Ty<'tcx>> {
            structurally_relate_tys(self, a, b)
        }

        fn consts(
            &mut self,
            a: ty::Const<'tcx>,
            b: ty::Const<'tcx>,
        ) -> RelateResult<'tcx, ty::Const<'tcx>> {
            structurally_relate_consts(self, a, b)
        }

        fn binders<T>(
            &mut self,
            a: ty::Binder<'tcx, T>,
            b: ty::Binder<'tcx, T>,
        ) -> RelateResult<'tcx, ty::Binder<'tcx, T>>
        where
            T: Relate<ty::TyCtxt<'tcx>>,
        {
            if a.bound_vars().len() != b.bound_vars().len() {
                return Err(ty::error::TypeError::Mismatch);
            }
            self.depth += 1;
            let result = self.relate(a.skip_binder(), b.skip_binder());
            self.depth -= 1;
            result?;
            Ok(a)
        }
    }

    let mut mapping = RegionMapping {
        tcx,
        args: HashMap::default(),
        depth: 0,
    };
    mapping.relate(template, actual)?;
    Ok(mapping.args)
}

#[extension_traits::extension(pub trait SubstBinder)]
impl<'tcx, T: ty::TypeFoldable<ty::TyCtxt<'tcx>>> ty::Binder<'tcx, T> {
    fn subst(
        self,
        tcx: ty::TyCtxt<'tcx>,
        generics: &[ty::GenericArg<'tcx>],
    ) -> ty::Binder<'tcx, T> {
        ty::EarlyBinder::bind(tcx, self)
            .instantiate(tcx, generics)
            .skip_normalization()
    }
}

/// Whether the item can have generic parameters.
pub(crate) fn can_have_generics(kind: &DefKind) -> bool {
    use DefKind::*;
    !matches!(
        kind,
        Param(_) | ExternCrate | GlobalAsm | Macro | Mod { .. } | Use
    )
}

pub(crate) fn get_variant_kind<'s, S: UnderOwnerState<'s>>(
    adt_def: &ty::AdtDef<'s>,
    variant_index: rustc_abi::VariantIdx,
    _s: &S,
) -> VariantKind {
    if adt_def.is_struct() {
        VariantKind::Struct
    } else if adt_def.is_union() {
        VariantKind::Union
    } else {
        let index = variant_index;
        VariantKind::Enum { index }
    }
}

/// Gets the children of a module.
pub fn get_mod_children<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    def_id: RDefId,
) -> Vec<(Option<rustc_span::Ident>, RDefId)> {
    match def_id.as_local() {
        Some(ldid) => match tcx.hir_node_by_def_id(ldid) {
            rustc_hir::Node::Crate(m)
            | rustc_hir::Node::Item(&rustc_hir::Item {
                kind: rustc_hir::ItemKind::Mod(_, m),
                ..
            }) => m
                .item_ids
                .iter()
                .map(|&item_id| {
                    let opt_ident = tcx.hir_item(item_id).kind.ident();
                    let def_id = item_id.owner_id.to_def_id();
                    (opt_ident, def_id)
                })
                .collect(),
            node => panic!("DefKind::Module is an unexpected node: {node:?}"),
        },
        None => tcx
            .module_children(def_id)
            .iter()
            .filter_map(|child| Some((Some(child.ident), child.res.opt_def_id()?)))
            .collect(),
    }
}

/// Gets the children of an `extern` block. Empty if the block is not defined in the current crate.
pub fn get_foreign_mod_children<'tcx>(tcx: ty::TyCtxt<'tcx>, def_id: RDefId) -> Vec<RDefId> {
    match def_id.as_local() {
        Some(ldid) => tcx
            .hir_node_by_def_id(ldid)
            .expect_item()
            .expect_foreign_mod()
            .1
            .iter()
            .map(|foreign_item_ref| foreign_item_ref.owner_id.to_def_id())
            .collect(),
        None => vec![],
    }
}

/// The signature of a method impl may be a subtype of the one expected from the trait decl, as in
/// the example below. For correctness, we must be able to map from the method generics declared in
/// the trait to the actual method generics. Because this would require type inference, we instead
/// simply return the declared signature. This will cause issues if it is possible to use such a
/// more-specific implementation with its more-specific type, but we have a few other issues with
/// lifetime-generic function pointers anyway so this is unlikely to cause problems.
///
/// ```ignore
/// trait MyCompare<Other>: Sized {
///     fn compare(self, other: Other) -> bool;
/// }
/// impl<'a> MyCompare<&'a ()> for &'a () {
///     // This implementation is more general because it works for non-`'a` refs. Note that only
///     // late-bound vars may differ in this way.
///     // `<&'a () as MyCompare<&'a ()>>::compare` has type `fn<'b>(&'a (), &'b ()) -> bool`,
///     // but type `fn(&'a (), &'a ()) -> bool` was expected from the trait declaration.
///     fn compare<'b>(self, _other: &'b ()) -> bool {
///         true
///     }
/// }
/// ```
pub fn get_method_sig<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    def_id: RDefId,
    method_args: Option<ty::GenericArgs<'tcx>>,
) -> ty::PolyFnSig<'tcx> {
    let item = tcx.associated_item(def_id);
    let ty::AssocContainer::TraitImpl(Ok(decl_method_id)) = item.container else {
        return inst_binder(tcx, typing_env, method_args, tcx.fn_sig(def_id));
    };
    let declared_sig = tcx.fn_sig(decl_method_id);

    let impl_def_id = item.container_id(tcx);
    let method_args =
        method_args.unwrap_or_else(|| ty::GenericArgs::identity_for_item(tcx, def_id));
    // The trait predicate that is implemented by the surrounding impl block.
    let implemented_trait_ref = tcx
        .impl_trait_ref(impl_def_id)
        .instantiate(tcx, method_args);
    let implemented_trait_ref = normalize(tcx, typing_env, implemented_trait_ref);
    // Construct arguments for the declared method generics in the context of the implemented
    // method generics.
    let decl_args = method_args.rebase_onto(tcx, impl_def_id, implemented_trait_ref.args);
    let sig = declared_sig.instantiate(tcx, decl_args);
    let sig = normalize(tcx, typing_env, sig);

    if let container_named_lts = tcx
        .generics_of(impl_def_id)
        .own_params
        .iter()
        .filter(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
        .filter(|p| p.name != kw::UnderscoreLifetime)
        .map(|p| p.name)
        .collect::<HashSet<_>>()
        && sig
            .bound_vars()
            .iter()
            .map(|v| v.expect_region())
            .filter_map(|v| v.get_name(tcx))
            .any(|lt| container_named_lts.contains(&lt))
    {
        // Avoids using the same lifetime name twice in the same scope (once in impl parameters,
        // second in the method declaration late-bound vars).
        tcx.anonymize_bound_vars(sig)
    } else {
        sig
    }
}

/// Generates a list of `<trait_ref>::Ty` type aliases for each non-gat associated type of the
/// given trait and its parents, in the order rustc uses for the projections of `dyn` types.
pub fn assoc_tys_for_trait<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    tref: ty::TraitRef<'tcx>,
) -> impl IntoIterator<Item = ty::AliasTy<'tcx>> {
    // `tref` may mention regions bound outside of it, which can't go under a binder. We erase all
    // the regions of the result anyway.
    let tref = erase_free_regions(tcx, tref);
    supertraits_for_dyn(tcx, ty::Binder::dummy(tref)).flat_map(move |tref| {
        let tref = erase_and_norm(
            tcx,
            typing_env,
            ty::Unnormalized::new_wip(tref.skip_binder()),
        );
        tcx.associated_items(tref.def_id)
            .in_definition_order()
            .filter(|assoc| matches!(assoc.kind, ty::AssocKind::Type { .. }))
            .filter(move |assoc| {
                tcx.generics_of(assoc.def_id).own_params.is_empty()
                    && tcx.clauses_of(assoc.def_id).clauses.is_empty()
            })
            .map(move |assoc| {
                let alias_ty = ty::AliasTyKind::Projection {
                    def_id: assoc.def_id,
                };
                ty::AliasTy::new(tcx, alias_ty, tref.args)
            })
    })
}

/// Returns the given trait ref followed by all of its supertraits, in the order rustc uses when it
/// lists the projections of a `dyn` type.
pub fn supertraits_for_dyn<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    tref: ty::PolyTraitRef<'tcx>,
) -> impl Iterator<Item = ty::PolyTraitRef<'tcx>> {
    // rustc elaborates the supertraits of the trait with its own generic params, and only then
    // substitutes the actual args. This means if a trait appears twice as a supertrait, it remains
    // as two different clauses, even if the substitution renders them equal. For instance in
    // `trait Foo<T, U>: Bar<T> + Bar<U>`, the supertraits of `Foo<u8, u8>` include `Bar<u8>` twice,
    // and `dyn Foo<u8, u8>` has one `Item` projection for each.
    // It's important we keep this duplication and exact ordering in sync, to be able to map
    // projections back to supertraits later (e.g. when making vtables).
    // See https://github.com/rust-lang/rust/blob/739adecd444342128b4ef32cbbd8352856cb1651/compiler/rustc_hir_analysis/src/hir_ty_lowering/dyn_trait.rs#L200-L222
    use ty::Upcast;
    let identity = ty::Binder::dummy(ty::TraitRef::identity(tcx, tref.def_id()));
    ty::elaborate::supertraits(tcx, identity).map(move |supertrait| {
        let supertrait: ty::Clause<'tcx> = supertrait.skip_normalization().upcast(tcx);
        supertrait
            .instantiate_supertrait(tcx, tref)
            .as_trait_clause()
            .unwrap()
            .map_bound(|pred| pred.trait_ref)
    })
}

/// Generates a `dyn Trait<Args.., Ty = <Self as Trait>::Ty..>` type for the given trait ref.
pub fn dyn_self_ty<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    tref: ty::TraitRef<'tcx>,
) -> Option<ty::Ty<'tcx>> {
    let re_erased = tcx.lifetimes.re_erased;
    if !tcx.is_dyn_compatible(tref.def_id) {
        return None;
    }

    // The main `Trait<Args>` predicate.
    let main_pred = ty::Binder::dummy(ty::ExistentialPredicate::Trait(
        ty::ExistentialTraitRef::erase_self_ty(tcx, tref),
    ));

    let ty_constraints = assoc_tys_for_trait(tcx, typing_env, tref)
        .into_iter()
        .map(|alias_ty| {
            let proj = ty::ProjectionClause {
                projection_term: alias_ty.into(),
                term: ty::Ty::new_alias(tcx, ty::IsRigid::No, alias_ty).into(),
            };
            let proj = ty::ExistentialProjection::erase_self_ty(tcx, proj);
            ty::Binder::dummy(ty::ExistentialPredicate::Projection(proj))
        });

    let preds = {
        // Stable sort predicates to prevent platform-specific ordering issues
        let mut preds: Vec<_> = [main_pred].into_iter().chain(ty_constraints).collect();
        preds.sort_by(|a, b| {
            use rustc_middle::ty::ExistentialPredicateStableCmpExt;
            a.skip_binder().stable_cmp(tcx, &b.skip_binder())
        });
        tcx.mk_poly_existential_predicates(&preds)
    };
    let ty = tcx.mk_ty_from_kind(ty::Dynamic(preds, re_erased));
    let ty = normalize(tcx, typing_env, ty::Unnormalized::new_wip(ty));
    Some(ty)
}

pub fn drop_glue_shim<'tcx>(
    s: &impl UnderOwnerState<'tcx>,
    def_id: &DefId,
    instantiate: Option<ty::GenericArgs<'tcx>>,
) -> mir::Body<'tcx> {
    let tcx = s.base().tcx;
    let drop_glue = tcx.require_lang_item(rustc_attr_ir::LangItem::DropGlue, rustc_span::DUMMY_SP);
    let ty = inst_binder(tcx, s.typing_env(), instantiate, def_id.type_of(s));
    let mut body = rustc_mir_transform::build_drop_shim(tcx, drop_glue, Some(ty), s.typing_env());
    // Set the mir phase so that charon knows the contained drops are precise.
    body.phase = mir::MirPhase::Runtime(mir::RuntimePhase::Optimized);
    body
}
