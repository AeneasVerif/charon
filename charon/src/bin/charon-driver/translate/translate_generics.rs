use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::fmt::Debug;
use std::mem;

use crate::frontend as front;
use crate::frontend::{BaseState, SInto, Symbol};
use rustc_middle::ty;

use super::translate_ctx::ItemTransCtx;
use charon_lib::ast::*;

/// A level of binding for type-level variables. Each item has a top-level binding level
/// corresponding to the parameters and clauses to the items. We may then encounter inner binding
/// levels in the following cases:
/// - `for<..>` binders in predicates;
/// - `fn<..>` function pointer types;
/// - `dyn Trait` types, represented as `dyn<T: Trait>`;
/// - types in a trait declaration or implementation block;
/// - methods in a trait declaration or implementation block.
///
/// At each level, we store two things: a `GenericParams` that contains the parameters bound at
/// this level, and various maps from the rustc-internal indices to our indices.
#[derive(Debug, Default)]
pub(crate) struct BindingLevel<'tcx> {
    /// The parameters and predicates bound at this level.
    pub params: GenericParams,
    /// Whether this binding level exists in the frontend's De Bruijn indices. `dyn Trait` introduces an
    /// existential binder in Charon that has no corresponding binder in rustc/frontend.
    pub counts_for_de_bruijn: bool,

    /// Rust makes the distinction between early and late-bound region parameters. We do not make
    /// this distinction, and merge early and late bound regions. For details, see:
    /// <https://smallcultfollowing.com/babysteps/blog/2013/10/29/intermingled-parameter-lists/>
    /// <https://smallcultfollowing.com/babysteps/blog/2013/11/04/intermingled-parameter-lists/>
    ///
    /// The map of early regions bound at this binder.
    pub early_region_vars: HashMap<front::EarlyParamRegion, RegionId>,
    /// Extra early regions recovered by unerasing some regions that rustc keeps erased in args.
    /// Relevant for closures and inline consts. The frontend represents these regions with placeholder
    /// regions.
    pub extra_early_region_vars: HashMap<front::PlaceholderRegion<'tcx>, RegionId>,
    /// The map of named `ReLateParam` regions bound at this binder.
    pub late_named_region_vars: HashMap<front::DefId, RegionId>,
    /// The map of anon `ReLateParam` regions bound at this binder, indexed by the scope `DefId`
    /// and variable index.
    pub late_anon_region_vars: HashMap<front::DefId, Vec<RegionId>>,
    /// The map of `ReBound` regions bound at this binder, indexed by their bound variable index.
    pub bound_region_vars: Vec<RegionId>,
    /// RPITIT can cause region names to be reused. To avoid clashes in our output, we rename
    /// duplicate names.
    pub used_region_names: HashSet<Symbol>,

    /// The map from rust type variable indices to translated type variable indices. `None` marks
    /// inference-only parameters, which the frontend should normally never give us.
    pub type_vars: HashMap<u32, Option<TypeVarId>>,
    /// The map from rust const generic variables to translated const generic variable indices.
    pub const_generic_vars: HashMap<u32, ConstGenericVarId>,
    /// The map from trait predicates to the translated trait clause indices, and the number of
    /// bound higher-kinded regions.
    pub trait_preds: HashMap<front::GenericPredicateId, (TraitClauseId, usize)>,

    /// Cache the translation of types. This harnesses the deduplication of `Ty` that the frontend does.
    // Important: we can't reuse type caches from earlier binders as the new binder may change what
    // a given variable resolves to.
    pub type_trans_cache: HashMap<front::Ty<'tcx>, Ty>,
}

/// Small helper: we ignore some region names (when they are equal to "'_")
fn translate_region_name(s: front::Symbol) -> Option<String> {
    let s = s.to_string();
    if s == "'_" { None } else { Some(s) }
}

fn translate_variance(variance: Option<&front::Variance>) -> Variance {
    match variance {
        Some(front::Variance::Covariant) => Variance::Covariant,
        Some(front::Variance::Invariant) => Variance::Invariant,
        Some(front::Variance::Contravariant) => Variance::Contravariant,
        Some(front::Variance::Bivariant) => Variance::Bivariant,
        None => Variance::Unknown,
    }
}

impl<'tcx> BindingLevel<'tcx> {
    pub(crate) fn new() -> Self {
        Self {
            counts_for_de_bruijn: true,
            ..Default::default()
        }
    }

    pub(crate) fn new_dyn() -> Self {
        let mut level = Self::new();
        level.counts_for_de_bruijn = false;
        level
    }

    /// Important: we must push all the early-bound regions before pushing any other region.
    pub(crate) fn push_early_region(
        &mut self,
        region: front::EarlyParamRegion,
        def_id: front::DefId,
        variance: Variance,
        mutability: LifetimeMutability,
    ) -> RegionId {
        let name = if self.used_region_names.insert(region.name) {
            translate_region_name(region.name)
        } else {
            None
        };
        // Check that there are no late-bound regions
        assert!(
            self.bound_region_vars.is_empty(),
            "Early regions must be translated before late ones"
        );
        let rid = self.params.regions.push_with(|index| RegionParam {
            index,
            name,
            variance,
            mutability,
            late_bound: false,
        });
        self.early_region_vars.insert(region, rid);
        // FIXME: is that used?
        self.late_named_region_vars.insert(def_id, rid);
        rid
    }

    /// Important: we must push all the early-bound regions before pushing any other region.
    pub(crate) fn push_bound_region(
        &mut self,
        region: front::BoundRegionKind,
        variance: Variance,
        late_param_def_id: Option<&front::DefId>,
    ) -> RegionId {
        use crate::frontend::BoundRegionKind::*;
        let (name, def_id) = match region {
            Anon => (None, None),
            NamedForPrinting(symbol) => (translate_region_name(symbol), None),
            Named(def_id, symbol) => (translate_region_name(symbol), Some(def_id)),
            ClosureEnv => (Some("env".to_owned()), None),
        };
        let rid = self
            .params
            .regions
            .push_with(|index| RegionParam::new(index, name, variance));
        if let Some(def_id) = def_id {
            self.late_named_region_vars.insert(def_id, rid);
        }
        if let Some(def_id) = late_param_def_id {
            self.late_anon_region_vars
                .entry(def_id.clone())
                .or_default()
                .push(rid);
        } else {
            self.bound_region_vars.push(rid);
        }
        rid
    }

    /// Extra lifetimes unerased from the closure arguments. The frontend represents them with placeholder
    /// regions; they are parameters of the closure struct.
    pub fn push_unerased_region(&mut self, region: front::PlaceholderRegion<'tcx>) {
        let region_id = self
            .params
            .regions
            .push_with(|index| RegionParam::new(index, None, Variance::Unknown));
        self.extra_early_region_vars.insert(region, region_id);
    }

    pub(crate) fn push_type_var(
        &mut self,
        rid: u32,
        name: front::Symbol,
        variance: Variance,
    ) -> TypeVarId {
        // Type vars comping from `impl Trait` arguments have as their name the whole `impl Trait`
        // expression. We turn it into an identifier.
        let mut name = name.to_string();
        if name
            .chars()
            .any(|c| !(c.is_ascii_alphanumeric() || c == '_'))
        {
            name = format!("T{rid}")
        }
        let var_id = self.params.types.push_with(|index| TypeParam {
            index,
            name,
            variance,
        });
        self.type_vars.insert(rid, Some(var_id));
        var_id
    }

    pub(crate) fn push_const_generic_var(&mut self, rid: u32, ty: Ty, name: front::Symbol) {
        let var_id = self
            .params
            .const_generics
            .push_with(|index| ConstGenericParam {
                index,
                name: name.to_string(),
                ty,
            });
        self.const_generic_vars.insert(rid, var_id);
    }

    /// Add the binder's regions to this binding level. If `late_param_def_id` is `Some`, register
    /// them for `ReLateParam` lookup; otherwise, register them as this level's `ReBound`
    /// variables.
    pub(crate) fn push_bound_params(
        &mut self,
        binder: &front::Binder<()>,
        late_param_def_id: Option<&front::DefId>,
    ) {
        if late_param_def_id.is_none() {
            assert!(
                self.bound_region_vars.is_empty(),
                "Trying to use two binders at the same binding level"
            );
        }
        use crate::frontend::BoundVariableKind::*;
        for p in &binder.bound_vars {
            match p {
                Region(region, variance) => {
                    let variance = translate_variance(variance.as_ref());
                    self.push_bound_region(region.clone(), variance, late_param_def_id);
                }
                Ty(_) => {
                    panic!("Unexpected locally bound type variable");
                }
                Const => {
                    panic!("Unexpected locally bound const generic variable");
                }
            }
        }
    }
}

impl<'tcx, 'ctx> ItemTransCtx<'tcx, 'ctx> {
    /// Get the only binding level. Panics if there are other binding levels.
    pub(crate) fn the_only_binder(&self) -> &BindingLevel<'tcx> {
        assert_eq!(self.binding_levels.len(), 1);
        self.innermost_binder()
    }
    /// Get the only binding level. Panics if there are other binding levels.
    pub(crate) fn the_only_binder_mut(&mut self) -> &mut BindingLevel<'tcx> {
        assert_eq!(self.binding_levels.len(), 1);
        self.innermost_binder_mut()
    }

    pub(crate) fn outermost_binder(&self) -> &BindingLevel<'tcx> {
        self.binding_levels.outermost()
    }
    pub(crate) fn outermost_binder_mut(&mut self) -> &mut BindingLevel<'tcx> {
        self.binding_levels.outermost_mut()
    }
    pub(crate) fn innermost_binder(&self) -> &BindingLevel<'tcx> {
        self.binding_levels.innermost()
    }
    pub(crate) fn innermost_binder_mut(&mut self) -> &mut BindingLevel<'tcx> {
        self.binding_levels.innermost_mut()
    }

    pub(crate) fn outermost_generics(&self) -> &GenericParams {
        &self.outermost_binder().params
    }
    #[expect(dead_code)]
    pub(crate) fn outermost_generics_mut(&mut self) -> &mut GenericParams {
        &mut self.outermost_binder_mut().params
    }
    #[expect(dead_code)]
    pub(crate) fn innermost_generics(&self) -> &GenericParams {
        &self.innermost_binder().params
    }
    pub(crate) fn innermost_generics_mut(&mut self) -> &mut GenericParams {
        &mut self.innermost_binder_mut().params
    }

    pub(crate) fn lookup_bound_region(
        &mut self,
        span: Span,
        frontend_dbid: front::DebruijnIndex,
        var: front::BoundVar,
    ) -> Result<RegionDbVar, Error> {
        if let Some((charon_dbid, level)) = self
            .binding_levels
            .iter_enumerated()
            .filter(|(_, l)| l.counts_for_de_bruijn)
            .nth(frontend_dbid.as_usize())
            && let Some(rid) = level.bound_region_vars.get(var.as_usize())
        {
            Ok(DeBruijnVar::bound(charon_dbid, *rid))
        } else {
            raise_error!(
                self,
                span,
                "Unexpected error: could not find region '{}_{}",
                frontend_dbid.as_usize(),
                var.as_usize()
            )
        }
    }

    pub(crate) fn lookup_param<T: TyVisitable>(
        &mut self,
        span: Span,
        f: impl for<'a> Fn(&'a BindingLevel) -> Option<T>,
        mk_err: impl FnOnce() -> String,
    ) -> Result<T, Error> {
        for (depth, bl) in self.binding_levels.iter_enumerated() {
            if let Some(x) = f(bl) {
                return Ok(x.move_under_binders(depth));
            }
        }
        let err = mk_err();
        raise_error!(self, span, "Unexpected error: could not find {}", err)
    }

    pub(crate) fn lookup_early_region(
        &mut self,
        span: Span,
        region: &front::EarlyParamRegion,
    ) -> Result<RegionDbVar, Error> {
        self.lookup_param(
            span,
            |bl| {
                bl.early_region_vars
                    .get(region)
                    .copied()
                    .map(DeBruijnVar::new_at_zero)
            },
            || format!("the region variable {region:?}"),
        )
    }

    pub(crate) fn lookup_late_param_region(
        &mut self,
        span: Span,
        region: &ty::LateParamRegion<'tcx>,
    ) -> Result<RegionDbVar, Error> {
        use ty::LateParamRegionKind::*;
        match &region.kind {
            Anon(index) | NamedAnon(index, _) => {
                let scope: front::DefId = region.scope.sinto(&self.frontend_state);
                let Some((dbid, regions)) =
                    self.binding_levels
                        .iter_enumerated()
                        .find_map(|(dbid, binder)| {
                            Some((dbid, binder.late_anon_region_vars.get(&scope)?))
                        })
                else {
                    raise_error!(
                        self,
                        span,
                        "Unexpected error: could not find the binder for late-bound region {region:?}"
                    )
                };
                let Some(region_id) = regions.get(*index as usize).copied() else {
                    raise_error!(
                        self,
                        span,
                        "Unexpected error: could not find the late-bound region variable {region:?}"
                    )
                };
                Ok(DeBruijnVar::bound(dbid, region_id))
            }
            Named(def_id) => {
                let def_id: front::DefId = def_id.sinto(&self.frontend_state);
                self.lookup_param(
                    span,
                    |bl| {
                        bl.late_named_region_vars
                            .get(&def_id)
                            .copied()
                            .map(DeBruijnVar::new_at_zero)
                    },
                    || format!("the late-bound region variable {region:?}"),
                )
            }
            ClosureEnv => {
                raise_error!(self, span, "Unexpected late-bound region: {region:?}")
            }
        }
    }

    pub(crate) fn lookup_type_var(
        &mut self,
        span: Span,
        param: &front::ParamTy,
    ) -> Result<TypeDbVar, Error> {
        let var = self.lookup_param(
            span,
            |bl| {
                let var = *bl.type_vars.get(&param.index)?;
                Some(var.map(DeBruijnVar::new_at_zero))
            },
            || format!("the type variable {}", param.name),
        )?;
        if let Some(var) = var {
            Ok(var)
        } else {
            raise_error!(
                self,
                span,
                "Inference parameter {param:?} should have been replaced \
                with its known type before translation"
            );
        }
    }

    pub(crate) fn lookup_const_generic_var(
        &mut self,
        span: Span,
        param: &front::ParamConst,
    ) -> Result<ConstGenericDbVar, Error> {
        self.lookup_param(
            span,
            |bl| {
                bl.const_generic_vars
                    .get(&param.index)
                    .copied()
                    .map(DeBruijnVar::new_at_zero)
            },
            || format!("the const generic variable {}", param.name),
        )
    }

    pub(crate) fn lookup_clause_var(
        &mut self,
        span: Span,
        id: &front::GenericPredicateId,
    ) -> Result<(ClauseDbVar, usize), Error> {
        self.lookup_param(
            span,
            |bl| {
                let (id, regions) = bl.trait_preds.get(id).copied()?;
                Some((DeBruijnVar::new_at_zero(id), regions))
            },
            || format!("the trait clause variable {id:?}"),
        )
    }

    pub(crate) fn self_borrow_generic_args(&mut self) -> GenericArgs {
        let mut generics = GenericArgs::empty();
        generics.regions.push(self.translate_erased_region());
        generics
    }

    pub(crate) fn self_borrow_params() -> GenericParams {
        let mut params = GenericParams::empty();
        params
            .regions
            .push_with(|index| RegionParam::new(index, None, Variance::Covariant));
        params
    }

    pub(crate) fn push_generic_params(
        &mut self,
        generics: &front::TyGenerics<'tcx>,
    ) -> Result<(), Error> {
        for param in &generics.params {
            self.push_generic_param(param)?;
        }
        Ok(())
    }

    pub(crate) fn push_generic_param(
        &mut self,
        param: &front::GenericParamDef<'tcx>,
    ) -> Result<(), Error> {
        let variance = translate_variance(param.variance.as_ref());
        match &param.kind {
            front::GenericParamDefKind::Lifetime => {
                let region = front::EarlyParamRegion {
                    index: param.index,
                    name: param.name,
                };
                let mutability = self
                    .t_ctx
                    .lt_mutability_computer
                    .compute_lifetime_mutability(
                        &self.frontend_state,
                        self.item_src.def_id(),
                        param.index,
                    );
                let _ = self.innermost_binder_mut().push_early_region(
                    region,
                    param.def_id.clone(),
                    variance,
                    mutability,
                );
            }
            front::GenericParamDefKind::Type {
                inference_value: Some(_),
                ..
            } => {
                // Inference-only type parameter, as used in closures and inline consts. We make
                // sure to get rid of them in the frontend, and error if found in Charon.
                self.innermost_binder_mut()
                    .type_vars
                    .insert(param.index, None);
            }
            front::GenericParamDefKind::Type {
                inference_value: None,
                ..
            } => {
                let _ =
                    self.innermost_binder_mut()
                        .push_type_var(param.index, param.name, variance);
            }
            front::GenericParamDefKind::Const { ty, .. } => {
                let span = self.def_span(&param.def_id);
                // The type should be primitive, meaning it shouldn't contain variables,
                // non-primitive adts, etc. As a result, we can use an empty context.
                let ty = self.translate_ty(span, ty)?;
                self.innermost_binder_mut()
                    .push_const_generic_var(param.index, ty, param.name);
            }
        }

        Ok(())
    }

    /// Add the generics and predicates of this item and its parents to the current context.
    #[tracing::instrument(skip(self, def))]
    fn push_generics_for_def(
        &mut self,
        def: &front::FullDef<'tcx>,
        is_current_item: bool,
    ) -> Result<(), Error> {
        if let Some(param_env) = def.param_env() {
            // Add generics from the parent item, recursively.
            if let Some(parent_item) = &param_env.soft_parent {
                let parent_def = self.frontend_def(parent_item)?;
                self.push_generics_for_def(&parent_def, false)?;
            }
            let origin = Self::predicate_origin_for_def(def);
            self.push_param_env_without_parents(param_env, origin, is_current_item)?;
        }
        Ok(())
    }

    fn predicate_origin_for_def(def: &front::FullDef<'tcx>) -> PredicateOrigin {
        use crate::frontend::FullDefKind;
        match def.kind() {
            FullDefKind::Adt(_)
            | FullDefKind::Variant(_)
            | FullDefKind::Field(_)
            | FullDefKind::TyAlias(_)
            | FullDefKind::AssocTy(_) => PredicateOrigin::WhereClauseOnType,
            FullDefKind::Fn(_)
            | FullDefKind::FnPtr(_)
            | FullDefKind::Closure(_)
            | FullDefKind::Coroutine(_)
            | FullDefKind::Const(_)
            | FullDefKind::Static(_) => PredicateOrigin::WhereClauseOnFn,
            FullDefKind::TraitImpl(_) | FullDefKind::InherentImpl(_) => {
                PredicateOrigin::WhereClauseOnImpl
            }
            FullDefKind::Trait(_) => PredicateOrigin::WhereClauseOnTrait,
            _ => panic!("Unexpected def: {:?}", def.def_id().kind),
        }
    }

    fn push_param_env_without_parents(
        &mut self,
        param_env: &front::ParamEnv<'tcx>,
        origin: PredicateOrigin,
        is_current_item: bool,
    ) -> Result<(), Error> {
        self.push_generic_params(&param_env.generics)?;
        for region in &param_env.extra_early_regions {
            self.innermost_binder_mut().push_unerased_region(*region);
        }
        self.register_predicates(&param_env.predicates, origin)?;
        if let Some(late_bound) = &param_env.late_bound {
            let level = self.innermost_binder_mut();
            level.push_bound_params(&late_bound.binder, Some(&late_bound.def_id));
            if is_current_item {
                // Make the variable available for lookup using debruijn indices too, which we use
                // when translating signatures.
                level.bound_region_vars = level
                    .late_anon_region_vars
                    .get(&late_bound.def_id)
                    .cloned()
                    .unwrap_or_default();
                // Mark these as the late bound parameters of this item.
                for region in &level.bound_region_vars {
                    level.params.regions[*region].late_bound = true;
                }
            }
        }
        Ok(())
    }

    /// Translate the generics and predicates of this item and its parents. This adds generic
    /// parameters and predicates to the current environment (as a binder in
    /// `self.binding_levels`). The constructed `GenericParams` can be recovered at the end using
    /// `self.into_generics()` and stored in the translated item.
    pub fn translate_item_generics(
        &mut self,
        _span: Span,
        def: &front::FullDef<'tcx>,
    ) -> Result<(), Error> {
        assert!(self.binding_levels.is_empty());
        self.binding_levels.push(BindingLevel::new());
        self.push_generics_for_def(def, true)?;

        self.innermost_binder_mut().params.check_consistency();
        Ok(())
    }

    /// Push a new binding level, run the provided function inside it, then return the bound value.
    pub(crate) fn inside_binder<F, U>(&mut self, kind: BinderKind, f: F) -> Result<Binder<U>, Error>
    where
        F: FnOnce(&mut Self) -> Result<U, Error>,
    {
        self.binding_levels.push(BindingLevel::new());

        // Call the continuation. Important: do not short-circuit on error here.
        let res = f(self);

        // Reset
        let params = self.binding_levels.pop().unwrap().params;

        // Return
        res.map(|skip_binder| Binder {
            kind,
            params,
            skip_binder,
        })
    }

    /// Push a new binding level with the given generics, then return the bound value.
    pub(crate) fn inside_item_binder<F, U>(
        &mut self,
        kind: BinderKind,
        owner: &front::DefId,
        param_env: &front::ParamEnv<'tcx>,
        predicate_origin: PredicateOrigin,
        f: F,
    ) -> Result<Binder<U>, Error>
    where
        F: FnOnce(&mut Self) -> Result<U, Error>,
    {
        let inner_frontend_state = self.t_ctx.frontend_state.clone().with_frontend_owner(owner);
        let outer_frontend_state = mem::replace(&mut self.frontend_state, inner_frontend_state);
        let ret = self.inside_binder(kind, |this| {
            this.push_param_env_without_parents(param_env, predicate_origin, true)?;
            this.innermost_binder().params.check_consistency();
            f(this)
        });
        self.frontend_state = outer_frontend_state;
        ret
    }

    /// Push a new binding level corresponding to the provided `def` for the duration of the inner
    /// function call.
    pub(crate) fn translate_binder_for_def<F, U>(
        &mut self,
        _span: Span,
        kind: BinderKind,
        def: &front::FullDef<'tcx>,
        f: F,
    ) -> Result<Binder<U>, Error>
    where
        F: FnOnce(&mut Self) -> Result<U, Error>,
    {
        let param_env = def.param_env().unwrap();
        let origin = Self::predicate_origin_for_def(def);
        self.inside_item_binder(kind, def.def_id(), param_env, origin, |this| f(this))
    }

    /// Push a new binding level corresponding to the provided trait item binder for the duration
    /// of the inner function call.
    pub(crate) fn translate_trait_item_binder<F, T, U>(
        &mut self,
        _span: Span,
        kind: BinderKind,
        binder: &front::TraitItemBinder<'tcx, T>,
        predicate_origin: PredicateOrigin,
        f: F,
    ) -> Result<Binder<U>, Error>
    where
        F: FnOnce(&mut Self, &T) -> Result<U, Error>,
    {
        self.inside_item_binder(
            kind,
            &binder.def_id,
            &binder.param_env,
            predicate_origin,
            |this| f(this, &binder.skip_binder),
        )
    }

    /// Push a group of bound regions and call the continuation.
    /// We use this when diving into a `for<'a>`, or inside an arrow type (because
    /// it contains universally quantified regions).
    pub(crate) fn translate_region_binder<F, T, U>(
        &mut self,
        _span: Span,
        binder: &front::Binder<T>,
        f: F,
    ) -> Result<RegionBinder<U>, Error>
    where
        F: FnOnce(&mut Self, &T) -> Result<U, Error>,
    {
        let binder = self.inside_binder(BinderKind::Other, |this| {
            this.innermost_binder_mut()
                .push_bound_params(&binder.rebind(()), None);
            f(this, binder.frontend_skip_binder_ref())
        })?;
        // Convert to a region-only binder.
        Ok(RegionBinder {
            regions: binder.params.regions,
            outlives: binder.params.outlives,
            skip_binder: binder.skip_binder,
        })
    }

    pub(crate) fn into_generics(mut self) -> GenericParams {
        assert!(self.binding_levels.len() == 1);
        self.binding_levels.pop().unwrap().params
    }
}

/// Struct to compute the "mutability" of each lifetime.
#[derive(Default)]
pub struct LifetimeMutabilityComputer {
    lt_mutability: HashMap<front::DefId, LifetimeMutabilities>,
}

/// The "mutability" of the lifetime parameters of an ADT, by index of the parameter. The lifetimes
/// which are in neither set are known to be shared.
#[derive(Default)]
struct LifetimeMutabilities {
    /// The lifetimes used in a `&'a mut T`.
    mutable: HashSet<u32>,
    /// The lifetimes used in a type we can't see through.
    unknown: HashSet<u32>,
    /// We lost track of some lifetimes: those which aren't in `mutable` are unknown.
    all_unknown: bool,
}

impl LifetimeMutabilityComputer {
    /// How many times we enter the definition of an ADT from inside itself with different
    /// arguments. The types in e.g. `struct S<T>(Option<Box<S<(T, T)>>>)` are unbounded.
    const MAX_NESTED_INSTANCES: usize = 8;
    /// How many types we explore for one item. The limit above isn't enough to bound the work: the
    /// number of types is exponential in it if several types grow together.
    const MAX_VISITED_TYPES: usize = 10_000;

    /// Compute the mutability of one lifetime, i.e. whether this lifetime is used in a `&'a mut T`
    /// type or not.
    pub(crate) fn compute_lifetime_mutability<'tcx>(
        &mut self,
        s: &impl BaseState<'tcx>,
        item: &front::DefId,
        index: u32,
    ) -> LifetimeMutability {
        if !matches!(
            item.kind,
            front::DefKind::Adt(_) | front::DefKind::Ty(front::TyDefKind::FnPtr)
        ) {
            return LifetimeMutability::Unknown;
        }
        // Derived items don't have a definition we can inspect.
        if item.as_derived().is_some() {
            return LifetimeMutability::Unknown;
        }
        let lts = self
            .lt_mutability
            .entry(item.clone())
            .or_insert_with(|| Self::compute_lifetime_mutabilities(s, item));
        if lts.mutable.contains(&index) {
            LifetimeMutability::Mutable
        } else if lts.all_unknown || lts.unknown.contains(&index) {
            LifetimeMutability::Unknown
        } else {
            LifetimeMutability::Shared
        }
    }

    /// Compute the "mutability" of each lifetime of this ADT. We explore the types of its fields,
    /// then the fields of the ADTs found there, etc. We instantiate the fields with the arguments
    /// of each ADT we enter, so that the lifetimes we see are always those of `item`, and so that
    /// we can normalize the associated types: `Peekable<Chars<'a>>` has a field of type
    /// `Option<Option<<Chars<'a> as Iterator>::Item>>`, which doesn't use `'a`.
    ///
    /// A type which doesn't mention a lifetime may still use it because of the where-clauses of
    /// `item`: in `struct S<'a, I: Iterator<Item = &'a mut u32>>(Peekable<I>)`, `I::Item` normalizes
    /// to `&'a mut u32`.
    fn compute_lifetime_mutabilities<'tcx>(
        s: &impl BaseState<'tcx>,
        item: &front::DefId,
    ) -> LifetimeMutabilities {
        use ty::{CallerBoundsIterator, TypeSuperVisitable, TypeVisitable, TypeVisitableExt};

        struct LtMutabilityVisitor<'tcx> {
            tcx: ty::TyCtxt<'tcx>,
            typing_env: ty::TypingEnv<'tcx>,
            lts: LifetimeMutabilities,
            /// The lifetimes that normalization may introduce: those on the right-hand side of the
            /// `<T as Trait>::Assoc = ..` clauses in scope.
            clause_lts: HashSet<u32>,
            /// The types we already explored. This is also what stops us on recursive types.
            visited: HashSet<ty::Ty<'tcx>>,
            /// The ADTs whose fields we're exploring.
            stack: Vec<ty::AdtDef<'tcx>>,
        }
        impl<'tcx> LtMutabilityVisitor<'tcx> {
            fn visit_fields(&mut self, adt: ty::AdtDef<'tcx>, args: ty::GenericArgs<'tcx>) {
                self.stack.push(adt);
                for field in adt.all_fields() {
                    let ty = field.ty(self.tcx, args);
                    // Inside a binder we don't normalize: the remaining aliases are unknown.
                    let ty = if args.has_escaping_bound_vars() {
                        ty.skip_normalization()
                    } else {
                        front::normalize(self.tcx, self.typing_env, ty)
                    };
                    ty.visit_with(self);
                }
                self.stack.pop();
            }

            /// We don't know what is in this type: it may use the lifetimes that it mentions, and
            /// those that we would get by normalizing.
            fn mark_unknown(&mut self, ty: ty::Ty<'tcx>) {
                // `walk` visits each type once, even if it appears many times.
                for arg in ty.walk() {
                    if let Some(r) = arg.as_region()
                        && let ty::RegionKind::ReEarlyParam(r) = r.kind()
                    {
                        self.lts.unknown.insert(r.index);
                    }
                }
                self.lts.unknown.extend(&self.clause_lts);
            }
        }
        impl<'tcx> ty::TypeVisitor<ty::TyCtxt<'tcx>> for LtMutabilityVisitor<'tcx> {
            fn visit_region(&mut self, r: ty::Region<'tcx>) {
                match r.kind() {
                    ty::RegionKind::ReEarlyParam(_)
                    | ty::RegionKind::ReStatic
                    | ty::RegionKind::ReBound(..) => {}
                    // Normalization may replace a lifetime with an inference variable and a
                    // constraint, which we don't have access to.
                    _ => self.lts.all_unknown = true,
                }
            }

            fn visit_ty(&mut self, ty: ty::Ty<'tcx>) {
                // Without lifetimes in the type nor in the clauses, there is nothing to find.
                if !(ty.has_free_regions()
                    || ty.has_erased_regions()
                    || !self.clause_lts.is_empty())
                {
                    return;
                }
                if self.visited.len() >= LifetimeMutabilityComputer::MAX_VISITED_TYPES {
                    self.lts.all_unknown = true;
                    return;
                }
                if !self.visited.insert(ty) {
                    return;
                }
                match *ty.kind() {
                    ty::Ref(r, _, ty::Mutability::Mut)
                        if let ty::RegionKind::ReEarlyParam(r) = r.kind() =>
                    {
                        self.lts.mutable.insert(r.index);
                    }
                    ty::Adt(adt, args) => {
                        if self.stack.iter().filter(|a| **a == adt).count()
                            < LifetimeMutabilityComputer::MAX_NESTED_INSTANCES
                        {
                            self.visit_fields(adt, args);
                        } else {
                            self.mark_unknown(ty);
                        }
                    }
                    // The hidden type outlives `'static`: it can't use any of our lifetimes.
                    ty::Dynamic(_, r) if r.is_static() => {}
                    // The hidden type can use the lifetime of the object and those in the
                    // arguments of the trait, e.g. `&'a mut u32` can be hidden in `dyn Trait + 'a`.
                    ty::Dynamic(..)
                    // An associated type that depends on our parameters.
                    | ty::Alias(..)
                    | ty::Coroutine(..)
                    | ty::CoroutineClosure(..)
                    | ty::CoroutineWitness(..) => self.mark_unknown(ty),
                    _ => {}
                }
                // This also explores the arguments of ADTs: `PhantomData<T>` has no field.
                ty.super_visit_with(self)
            }
        }

        let tcx = s.base().tcx;
        let typing_env = item.typing_env(s);
        // The clauses in scope include those implied by the supertraits.
        let mut clause_lts = HashSet::default();
        for clause in typing_env
            .param_env
            .caller_bounds()
            .all_clauses_interned(tcx)
            .iter()
        {
            if let Some(proj) = clause.as_projection_clause() {
                tcx.for_each_free_region(&proj.skip_binder().term, |r| {
                    if let ty::RegionKind::ReEarlyParam(r) = r.kind() {
                        clause_lts.insert(r.index);
                    }
                });
            }
        }
        let mut visitor = LtMutabilityVisitor {
            tcx,
            typing_env,
            lts: LifetimeMutabilities::default(),
            clause_lts,
            visited: HashSet::default(),
            stack: vec![],
        };
        if matches!(item.as_synthetic(s), Some(front::SyntheticItem::FnPtr(_))) {
            item.type_of(s)
                .instantiate_identity()
                .skip_normalization()
                .visit_with(&mut visitor);
        } else {
            let adt_def = tcx.adt_def(item.real_rust_def_id());
            visitor.visit_fields(adt_def, item.identity_args(s));
        }
        visitor.lts
    }
}
