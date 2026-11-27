//! Trait resolution: given a trait reference, we track which local clause caused it to be true.

use crate::*;
use itertools::{Either, Itertools};
use rustc_hash::FxHashMap as HashMap;
use std::collections::hash_map::Entry;

use rustc_hir::def_id::DefId;
use rustc_middle::traits::CodegenObligationError;
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_middle::ty::{self, *};
use rustc_span::{DUMMY_SP, Symbol};
use rustc_trait_selection::traits::ImplSource;
use rustc_type_ir::{CallerBoundsIterator, Interner};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct ItemClause<'tcx, Id = DefId> {
    id: ItemPredicateId<Id>,
    clause: PolyTraitRef<'tcx>,
}

/// Returns the predicate to resolve as `Self`, if that makes sense in the current item.
/// Currently this predicate is only used inside trait declarations and their asosciated types.
fn initial_self_pred<'tcx, Id: ItemId>(
    state: &Id::State<'tcx>,
    def_id: &Id,
) -> Option<PolyTraitRef<'tcx>> {
    if let Some(parent) = def_id.parent_of_assoc(state) {
        if def_id.takes_explicit_self_clause(state) {
            None
        } else {
            parent.self_pred(state)
        }
    } else {
        def_id.self_pred(state)
    }
}

/// A trait proof we have in our context.
#[derive(Debug, Clone)]
struct Candidate<'tcx, Id: ItemId = DefId> {
    /// This is the same predicate as `origin.pred`, but normalized and erased for comparison.
    pred: PolyTraitRef<'tcx>,
    proof: TraitProof<'tcx, Id>,
}

impl<'tcx, Id: ItemId> TraitProof<'tcx, Id> {
    fn push(
        self,
        elab_ctx: ElaborationCtx<'tcx, Id>,
        new_pred: PolyTraitRef<'tcx>,
        path_chunk: ImpliedPredicate<'tcx, Id>,
    ) -> Self {
        elab_ctx.intern_trait_proof(TraitProofContents {
            pred: new_pred,
            kind: TraitProofKind::Derived {
                base: self,
                path: path_chunk,
            },
        })
    }
}

impl<'tcx, Id: ItemId> Candidate<'tcx, Id> {
    fn from_trait_proof(origin: TraitProof<'tcx, Id>) -> Self {
        Candidate {
            pred: origin.pred,
            proof: origin,
        }
    }

    fn push(
        &self,
        elab_ctx: ElaborationCtx<'tcx, Id>,
        new_pred: PolyTraitRef<'tcx>,
        path_chunk: ImpliedPredicate<'tcx, Id>,
    ) -> Self {
        Candidate {
            pred: new_pred,
            proof: self.proof.push(elab_ctx, new_pred, path_chunk),
        }
    }
}

/// Stores a set of predicates along with where they came from.
#[derive(Clone)]
pub struct PredicateSearcher<'tcx, Id: ItemId = DefId> {
    pub(crate) elab_ctx: ElaborationCtx<'tcx, Id>,
    pub(crate) typing_env: rustc_middle::ty::TypingEnv<'tcx>,
    /// Local clauses available in the current context.
    candidates: HashMap<PolyTraitRef<'tcx>, Candidate<'tcx, Id>>,
    /// Whether we're in a trait declaration context where an implicit `Self: Trait` clause is
    /// accessible.
    implicit_self_clause: bool,
    /// Cache the `ItemRef` translations. This is fast because `GenericArgs` is interned.
    pub(crate) item_refs_cache: HashMap<ItemRefKey<'tcx, Id>, ItemRef<'tcx, Id>>,
    /// Cache of trait refs to resolved trait proofs.
    trait_proofs_cache: HashMap<ty::PolyTraitRef<'tcx>, TraitProof<'tcx, Id>>,
    /// Whether resolutions of concrete (parameter-free) values in this context can be shared
    /// with other owners, i.e. `!self.has_concrete_clauses()`.
    pub(crate) has_no_concrete_clauses: bool,
}

impl<'tcx, Id: ItemId> PredicateSearcher<'tcx, Id> {
    /// Initialize the elaborator with the predicates accessible within this item.
    pub fn new_for_owner(
        elab_ctx: ElaborationCtx<'tcx, Id>,
        state: &Id::State<'tcx>,
        owner_id: Id,
    ) -> Self {
        let initial_self_pred = initial_self_pred(state, &owner_id);
        let mut out = Self {
            elab_ctx,
            typing_env: TypingEnv::new(owner_id.param_env(state), TypingMode::PostAnalysis),
            candidates: Default::default(),
            implicit_self_clause: initial_self_pred.is_some(),
            item_refs_cache: Default::default(),
            trait_proofs_cache: Default::default(),
            has_no_concrete_clauses: false,
        };
        out.has_no_concrete_clauses = !out.has_concrete_clauses();
        out.insert_predicates(
            state,
            initial_self_pred.map(|clause| ItemClause {
                id: ItemPredicateId::TraitSelf,
                clause,
            }),
        );
        out.insert_bound_predicates(
            state,
            ItemPredicates::required_recursively(elab_ctx, state, owner_id).predicates,
        );
        out
    }

    /// Whether the environment has where-clauses that apply to parameter-free types.
    /// The solver prioritises these, so trait proofs then depend on the owner.
    pub fn has_concrete_clauses(&self) -> bool {
        self.typing_env
            .param_env
            .caller_bounds()
            .all_clauses_interned(self.elab_ctx.tcx)
            .iter()
            .any(|clause| !clause.has_non_region_param())
    }

    /// Insert the bound clauses in the search context. Prefer inserting them all at once as this
    /// will give priority to shorter resolution paths. Bound clauses are numbered from `0` in
    /// insertion order.
    pub fn insert_bound_predicates(
        &mut self,
        state: &Id::State<'tcx>,
        preds: impl IntoIterator<Item = ItemPredicate<'tcx, Id>>,
    ) {
        self.insert_predicates(
            state,
            preds.into_iter().filter_map(|pred| {
                pred.clause.as_trait_clause().map(|clause| ItemClause {
                    id: pred.id,
                    clause: clause.to_poly_trait_ref(),
                })
            }),
        );
    }

    /// Do trait resolution in the context of the clauses of a `dyn Trait` type.
    pub fn resolve_for_dyn<R>(
        &self,
        state: &Id::State<'tcx>,
        epreds: &'tcx List<Binder<'tcx, ExistentialPredicate<'tcx>>>,
        f: impl FnOnce(&mut PredicateSearcher<'tcx, Id>, Ty<'tcx>) -> R,
    ) -> DynBinder<'tcx, R, Id> {
        let tcx = self.elab_ctx.tcx;

        // Pretend there is an extra type parameter in the environment, and use it as `Self` in
        // the dyn predicates. Its index must not clash with the owner's parameters, and must
        // also not depend on the owner, as it would break item identity (see charon#1391)
        let existential_ty = ParamTy::new(u32::MAX, Symbol::intern("_dyn"));
        let self_ty = existential_ty.to_ty(tcx);
        // Sort projections and auto traits by path to get the same order on all platforms.
        // See https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/compiler/rustc_middle/src/ty/print/pretty.rs#L1474-L1481
        let predicates = epreds
            .iter()
            .sorted_by_cached_key(|pred| match pred.skip_binder() {
                ExistentialPredicate::Trait(_) => None,
                ExistentialPredicate::Projection(proj) => {
                    Some((0, with_no_trimmed_paths!(tcx.def_path_str(proj.def_id))))
                }
                ExistentialPredicate::AutoTrait(def_id) => {
                    Some((1, with_no_trimmed_paths!(tcx.def_path_str(def_id))))
                }
            })
            .map(|pred| pred.with_self_ty(tcx, self_ty));
        let predicates = ItemPredicates::new_unmapped(DUMMY_SP, predicates);
        // Erase regions for the purpose of trait solving.
        let mut erased_predicates = predicates.clone();
        for predicate in erased_predicates.iter_mut() {
            predicate.clause = erase_free_regions(tcx, predicate.clause);
        }

        let mut searcher = self.clone();
        searcher.insert_bound_predicates(state, erased_predicates.iter());
        searcher.typing_env.param_env = param_env_from_clauses(
            tcx,
            self.typing_env
                .param_env
                .caller_bounds()
                .all_clauses_interned(tcx)
                .iter()
                .chain(erased_predicates.iter().map(|pred| pred.clause)),
        );
        let val = f(&mut searcher, self_ty);
        let predicates = predicates
            .iter()
            .zip(erased_predicates.iter())
            .map(|(predicate, erased_predicate)| {
                let projection_trait_proof =
                    erased_predicate.clause.as_projection_clause().map(|proj| {
                        let alias_ty = proj.skip_binder().projection_term.expect_ty();
                        let trait_ref = proj.rebind(alias_ty.trait_ref(tcx));
                        searcher.resolve(state, &trait_ref)
                    });
                DynPredicate {
                    predicate,
                    projection_trait_proof,
                }
            })
            .collect();

        DynBinder {
            existential_ty,
            predicates,
            val,
        }
    }

    fn resolve_dyn_trait(
        &self,
        state: &Id::State<'tcx>,
        target: PolyTraitRef<'tcx>,
    ) -> DynBinder<'tcx, TraitProof<'tcx, Id>, Id> {
        let tcx = self.elab_ctx.tcx;
        let self_ty = normalize(
            tcx,
            self.typing_env,
            Unnormalized::new_wip(target.self_ty()),
        );
        let Dynamic(predicates, _) = self_ty.skip_binder().kind() else {
            panic!("a dyn trait proof should have a dyn Self type")
        };
        self.resolve_for_dyn(state, predicates, |searcher, self_ty| {
            let target = target.map_bound(|tref| tref.with_replaced_self_ty(tcx, self_ty));
            searcher.resolve(state, &target)
        })
    }

    /// Insert annotated predicates in the search context. Prefer inserting them all at once as
    /// this will give priority to shorter resolution paths.
    fn insert_predicates(
        &mut self,
        state: &Id::State<'tcx>,
        preds: impl IntoIterator<Item = ItemClause<'tcx, Id>>,
    ) {
        let elab_ctx = self.elab_ctx;
        let implicit_self_clause = self.implicit_self_clause;
        self.insert_candidates(
            state,
            preds.into_iter().map(|clause| {
                let origin = elab_ctx.intern_trait_proof(TraitProofContents {
                    pred: clause.clause,
                    kind: match clause.id {
                        ItemPredicateId::TraitSelf if implicit_self_clause => {
                            TraitProofKind::SelfProof
                        }
                        id => TraitProofKind::LocalBound(id),
                    },
                });
                Candidate::from_trait_proof(origin)
            }),
        )
    }

    /// Insert new candidates and all their parent predicates. This deduplicates predicates
    /// to avoid divergence.
    fn insert_candidates(
        &mut self,
        state: &Id::State<'tcx>,
        candidates: impl IntoIterator<Item = Candidate<'tcx, Id>>,
    ) {
        let tcx = self.elab_ctx.tcx;
        // Filter out duplicated candidates.
        let mut new_candidates = Vec::new();
        for mut candidate in candidates {
            // Normalize and erase all lifetimes.
            candidate.pred = normalize_bound_val(tcx, self.typing_env, candidate.pred);
            if let Entry::Vacant(entry) = self.candidates.entry(candidate.pred) {
                entry.insert(candidate.clone());
                new_candidates.push(candidate);
            }
        }
        if !new_candidates.is_empty() {
            let self_tys = new_candidates
                .iter()
                .map(|c| c.pred.self_ty())
                .collect_vec();
            // Insert the parents all at once.
            self.insert_candidate_parents(state, new_candidates);
            // Also insert the bounds of the associated types.
            for ty in self_tys {
                self.add_associated_type_refs(state, ty);
            }
        }
    }

    /// Add the parents of these candidates. This is a separate function to avoid
    /// polymorphic recursion due to the closures capturing the type parameters of this
    /// function.
    fn insert_candidate_parents(
        &mut self,
        state: &Id::State<'tcx>,
        new_candidates: Vec<Candidate<'tcx, Id>>,
    ) {
        let elab_ctx = self.elab_ctx;
        let tcx = elab_ctx.tcx;
        // Then recursively add their parents. This way ensures a breadth-first order,
        // which means we select the shortest path when looking up predicates.
        self.insert_candidates(
            state,
            new_candidates.into_iter().flat_map(|candidate| {
                let def_id = Id::from_rust_def_id(state, candidate.pred.def_id());
                ItemPredicates::implied(elab_ctx, state, def_id)
                    .predicates
                    .into_iter()
                    .filter(|pred| pred.clause.as_trait_clause().is_some())
                    .enumerate()
                    .map(|(index, pred)| {
                        let pred_id = ImpliedPredicate::Parent {
                            index,
                            bound_region_count: pred.clause.kind().bound_vars().len(),
                        };
                        (pred_id, pred)
                    })
                    // Substitute with the `self` args so that the clause makes sense in the
                    // outside context. This merges nested region binders.
                    .map(move |(pred_id, pred)| {
                        let pred = pred.clause.instantiate_supertrait(tcx, candidate.pred);
                        (pred_id, pred)
                    })
                    .map(move |(pred_id, pred)| {
                        let pred = pred.as_trait_clause().unwrap().to_poly_trait_ref();
                        candidate.push(elab_ctx, pred, pred_id)
                    })
            }),
        );
    }

    /// If the type is a trait associated type, we add any relevant bounds to our context.
    fn add_associated_type_refs(&mut self, state: &Id::State<'tcx>, ty: Binder<'tcx, Ty<'tcx>>) {
        let elab_ctx = self.elab_ctx;
        let tcx = self.elab_ctx.tcx;
        // Note: We skip a binder but rebind it just after.
        let TyKind::Alias(
            _is_rigid,
            alias @ ty::AliasTy {
                kind: AliasTyKind::Projection { def_id, .. },
                args,
                ..
            },
        ) = ty.skip_binder().kind()
        else {
            return;
        };
        let trait_ref = ty.rebind(alias.trait_ref(tcx)).upcast(tcx);

        // The predicate we're looking for is is `<T as Trait>::Type: OtherTrait`. We try to solve
        // `T as Trait` and add all the bounds on `Trait::Type` to our context.
        let proof = self.resolve(state, &trait_ref);
        if matches!(proof.kind, TraitProofKind::Error(_)) {
            return;
        }
        let item_ref = self.resolve_item_reference(
            state,
            Id::from_rust_def_id(state, *def_id),
            *args,
            AssocItemResolution::ImplItem,
        );

        // The bounds that hold on the associated type.
        let item_bounds =
            ItemPredicates::implied(self.elab_ctx, state, Id::from_rust_def_id(state, *def_id));
        let item_bounds = item_bounds
            .iter_trait_clauses()
            .enumerate()
            .map(|(index, (_, tref))| {
                let bound_region_count = tref.bound_vars().len();
                // Substitute the item generics
                let pred = EarlyBinder::bind(tcx, tref)
                    .instantiate(tcx, args)
                    .skip_normalization();
                let pred_id = ImpliedPredicate::AssocItem {
                    item: item_ref.clone(),
                    index,
                    bound_region_count,
                };
                (pred_id, pred)
            });

        // Add all the bounds on the corresponding associated item.
        self.insert_candidates(
            state,
            item_bounds.map(|(pred_id, pred)| {
                Candidate::from_trait_proof(proof.push(elab_ctx, pred, pred_id))
            }),
        );
    }

    /// Resolve a local clause by looking it up in this set. If the predicate applies to an
    /// associated type, we add the relevant implied associated type bounds to the set as well.
    fn resolve_local(
        &mut self,
        state: &Id::State<'tcx>,
        target: PolyTraitRef<'tcx>,
    ) -> Option<Candidate<'tcx, Id>> {
        tracing::trace!("Looking for {target:?}");

        // Look up the predicate
        let ret = self.candidates.get(&target).cloned();
        if ret.is_some() {
            return ret;
        }

        // Add clauses related to associated type in the `Self` type of the predicate.
        self.add_associated_type_refs(state, target.self_ty());

        let ret = self.candidates.get(&target).cloned();
        if ret.is_none() {
            tracing::trace!(
                "Couldn't find {target:?} in: [\n{}]",
                self.candidates
                    .values()
                    .map(|c| format!("  - {:?}\n", c.pred))
                    .join("")
            );
        }
        ret
    }

    /// Resolve the given trait reference in the local context.
    #[tracing::instrument(level = "trace", skip(self, state))]
    pub fn resolve(
        &mut self,
        state: &Id::State<'tcx>,
        tref: &PolyTraitRef<'tcx>,
    ) -> TraitProof<'tcx, Id> {
        if let Some(trait_proof) = self.trait_proofs_cache.get(tref).copied() {
            return trait_proof;
        }
        // Concrete trait refs resolve the same in every owner without concrete clauses.
        let concrete = self.has_no_concrete_clauses && !tref.has_non_region_param();
        if concrete
            && let Some(trait_proof) = self.elab_ctx.concrete_trait_proofs().borrow().get(tref)
        {
            return *trait_proof;
        }
        let trait_proof = self.resolve_uncached(state, tref);
        if concrete {
            self.elab_ctx
                .concrete_trait_proofs()
                .borrow_mut()
                .insert(*tref, trait_proof);
        }
        trait_proof
    }

    fn resolve_uncached(
        &mut self,
        state: &Id::State<'tcx>,
        tref: &PolyTraitRef<'tcx>,
    ) -> TraitProof<'tcx, Id> {
        use rustc_trait_selection::traits::{
            BuiltinImplSource, ImplSource, ImplSourceUserDefinedData,
        };
        let tcx = self.elab_ctx.tcx;
        let destruct_trait = tcx.lang_items().destruct_trait().unwrap();

        let tref = ty::set_aliases_to_non_rigid(tcx, *tref).skip_normalization();
        let erased_tref = normalize_bound_val(tcx, self.typing_env, tref);
        let trait_def_id = erased_tref.skip_binder().def_id;

        let elab_ctx = self.elab_ctx;
        let error = |msg: String| {
            elab_ctx.intern_trait_proof(TraitProofContents {
                pred: tref,
                kind: TraitProofKind::Error(msg),
            })
        };

        let impl_source = shallow_resolve_trait_ref(tcx, self.typing_env.param_env, erased_tref);
        let atom = match impl_source {
            Ok(ImplSource::UserDefined(ImplSourceUserDefinedData {
                impl_def_id,
                args: generics,
                ..
            })) => {
                // Selection can return an impl for `fn(&'_ ())` when we needed one for `for<'a>
                // fn(&'a ())`. So we check that the returned impl does prove the predicate we
                // want, modulo free regions.
                let proved_predicate = erase_and_norm(
                    tcx,
                    self.typing_env,
                    tcx.impl_trait_ref(impl_def_id).instantiate(tcx, generics),
                );
                if proved_predicate != erased_tref.skip_binder() {
                    return error(format!("Could not find a proof for `{erased_tref}`"));
                }
                TraitProofKind::Concrete(self.resolve_item_reference(
                    state,
                    Id::from_rust_def_id(state, impl_def_id),
                    generics,
                    AssocItemResolution::ImplItem,
                ))
            }
            // Rustc can report ambiguity for a built-in trait's own `Self` clause. In that case
            // the clause can be found locally, so we try that.
            Err(CodegenObligationError::Ambiguity) | Ok(ImplSource::Param(_)) => {
                match self.resolve_local(state, erased_tref.upcast(tcx)) {
                    Some(candidate) => candidate.proof.kind.clone(),
                    // If the self type is `dyn Trait`, try to resolve the clause via that predicate.
                    None if let ty::Dynamic(..) = erased_tref.self_ty().skip_binder().kind()
                        && let proof = self.resolve_dyn_trait(state, tref)
                        && !matches!(proof.val.kind, TraitProofKind::Error(_)) =>
                    {
                        TraitProofKind::Dyn(proof)
                    }
                    None => {
                        let msg = format!(
                            "Could not find a clause for `{tref:?}` in the item parameters"
                        );
                        return error(msg);
                    }
                }
            }
            Ok(ImplSource::Builtin(BuiltinImplSource::Object { .. }, _)) => {
                TraitProofKind::Dyn(self.resolve_dyn_trait(state, tref))
            }
            Ok(ImplSource::Builtin(..))
                if let Some(impl_ref) =
                    self.resolve_builtin_impl(state, erased_tref.skip_binder()) =>
            {
                TraitProofKind::Concrete(impl_ref)
            }
            Ok(ImplSource::Builtin(_, _)) => {
                // Resolve the predicates implied by the trait.
                let trait_proofs = self.resolve_item_implied_predicates(
                    state,
                    Id::from_rust_def_id(state, trait_def_id),
                    erase_binder(tcx, tref).args,
                );
                let types = tcx
                    .associated_items(trait_def_id)
                    .in_definition_order()
                    .filter(|assoc| matches!(assoc.kind, AssocKind::Type { .. }))
                    .filter_map(|assoc| {
                        let ty = Ty::new_projection(
                            tcx,
                            ty::IsRigid::No,
                            assoc.def_id,
                            erased_tref.skip_binder().args,
                        );
                        let ty = crate::erase_and_norm(tcx, self.typing_env, Unnormalized::new(ty));
                        if let TyKind::Alias(_is_rigid, alias_ty) = ty.kind()
                            && match alias_ty.kind {
                                ty::AliasTyKind::Projection { def_id }
                                | ty::AliasTyKind::Inherent { def_id }
                                | ty::AliasTyKind::Opaque { def_id }
                                | ty::AliasTyKind::Free { def_id } => def_id == assoc.def_id,
                            }
                        {
                            // Couldn't normalize the type to anything different than itself;
                            // this must be a built-in associated type such as
                            // `DiscriminantKind::Discriminant`.
                            // We can't return the unnormalized associated type as that would
                            // make the trait ref contain itself, which would make hax's
                            // `sinto` infrastructure loop. That's ok because we can't provide
                            // a value for this type other than the associate type alias
                            // itself.
                            return None;
                        }
                        let trait_proofs = self.resolve_item_implied_predicates(
                            state,
                            Id::from_rust_def_id(state, assoc.def_id),
                            erased_tref.skip_binder().args,
                        );
                        Some((assoc.def_id, ty, trait_proofs))
                    })
                    .collect();

                let trait_data = if trait_def_id == destruct_trait {
                    let ty = erased_tref.skip_binder().args[0].as_type().unwrap();
                    // Source of truth are `ty::needs_drop_components` and `tcx.needs_drop_raw`.
                    let destruct_data = match ty.kind() {
                        // TODO: Does `UnsafeBinder` drop its contents?
                        ty::Bool
                        | ty::Char
                        | ty::Int(..)
                        | ty::Uint(..)
                        | ty::Float(..)
                        | ty::Foreign(..)
                        | ty::Str
                        | ty::RawPtr(..)
                        | ty::Ref(..)
                        | ty::FnDef(..)
                        | ty::FnPtr(..)
                        | ty::UnsafeBinder(..)
                        | ty::Never => Either::Left(DestructData::Noop),
                        ty::Tuple(tys) if tys.is_empty() => Either::Left(DestructData::Noop),
                        ty::Array(..)
                        | ty::Pat(..)
                        | ty::Slice(..)
                        | ty::Tuple(..)
                        | ty::Adt(..)
                        | ty::Closure(..)
                        | ty::Coroutine(..)
                        | ty::CoroutineClosure(..)
                        | ty::CoroutineWitness(..) => {
                            if ty.needs_drop(tcx, self.typing_env) {
                                Either::Left(DestructData::Glue { ty })
                            } else {
                                Either::Left(DestructData::Noop)
                            }
                        }
                        // Every `dyn` has a `drop_in_place` in its vtable, ergo we pretend that every
                        // `dyn` has `Destruct` in its list of traits.
                        ty::Dynamic(..) => {
                            Either::Right(TraitProofKind::Dyn(self.resolve_dyn_trait(state, tref)))
                        }
                        ty::Param(..) | ty::Alias(..) | ty::Bound(..) => {
                            if self.elab_ctx.bounds_options().add_destruct_bounds {
                                // We've added `Destruct` impls on everything, we should be able to resolve
                                // it.
                                match self.resolve_local(state, erased_tref.upcast(tcx)) {
                                    Some(candidate) => Either::Right(candidate.proof.kind.clone()),
                                    None => {
                                        let msg = format!(
                                            "Cannot find virtual `Destruct` clause: `{tref:?}`"
                                        );
                                        return error(msg);
                                    }
                                }
                            } else {
                                Either::Left(DestructData::Implicit)
                            }
                        }

                        // TODO: rustc doesn't support dropping view types yet.
                        ty::View(..) => {
                            return error(format!("Unsupported view type in `{tref:?}`"));
                        }
                        ty::Placeholder(..) | ty::Infer(..) | ty::Error(..) => {
                            let msg = format!(
                                "Cannot resolve clause `{tref:?}` \
                                because of a type error"
                            );
                            return error(msg);
                        }
                    };
                    destruct_data.map_left(BuiltinTraitData::Destruct)
                } else {
                    Either::Left(if tcx.trait_is_auto(trait_def_id) {
                        BuiltinTraitData::Auto
                    } else if tcx.trait_is_alias(trait_def_id) {
                        BuiltinTraitData::Alias
                    } else if let Some(li) = tcx.as_trait_lang_item(trait_def_id) {
                        BuiltinTraitData::Other(li)
                    } else {
                        let msg = format!("`{tref:?}` implements an unknown builtin trait");
                        return error(msg);
                    })
                };
                match trait_data {
                    Either::Left(trait_data) => TraitProofKind::Builtin {
                        trait_data,
                        proofs: trait_proofs,
                        types,
                    },
                    Either::Right(atom) => atom,
                }
            }
            Err(e) => {
                return error(format!(
                    "Could not find a clause for `{tref:?}` \
                    in the current context: `{e:?}`"
                ));
            }
        };

        let trait_proof = self.elab_ctx.intern_trait_proof(TraitProofContents {
            kind: atom,
            pred: tref,
        });
        self.trait_proofs_cache.insert(tref, trait_proof);
        trait_proof
    }

    /// Returns a reference to the built-in impl of the given trait, if there is one.
    fn resolve_builtin_impl(
        &mut self,
        state: &Id::State<'tcx>,
        tref: ty::TraitRef<'tcx>,
    ) -> Option<ItemRef<'tcx, Id>> {
        let tcx = self.elab_ctx.tcx;
        // TODO(virtual_impl): generalise this to any type.
        let (self_item, self_args) = match *tref.self_ty().kind() {
            TyKind::Closure(def_id, args) => (Id::from_rust_def_id(state, def_id), args),
            TyKind::FnDef(def_id, args) => {
                // Point to the implemented method if this is a trait method.
                let args = tcx.instantiate_bound_regions_with_erased(args);
                let item = self.resolve_item_reference(
                    state,
                    Id::from_rust_def_id(state, def_id),
                    args,
                    AssocItemResolution::ImplItem,
                );
                (item.def_id.clone(), item.generics())
            }
            // TODO(virtual_impl): this is ugly... any way to generalise?
            TyKind::FnPtr(sig_tys, header) => Id::fn_ptr_item(state, sig_tys.with(header))?,
            _ => return None,
        };
        let impl_id = Id::builtin_impl(state, &self_item, tref.def_id)?;
        Some(self.resolve_item_reference(state, impl_id, self_args, AssocItemResolution::None))
    }

    /// Resolve the predicates required by the given item.
    pub fn resolve_item_required_predicates(
        &mut self,
        state: &Id::State<'tcx>,
        def_id: Id,
        generics: GenericArgs<'tcx>,
    ) -> Vec<TraitProof<'tcx, Id>> {
        self.resolve_predicates(
            state,
            ItemPredicates::required_recursively(self.elab_ctx, state, def_id),
            generics,
        )
    }

    /// Resolve the predicates implied by the given item.
    pub fn resolve_item_implied_predicates(
        &mut self,
        state: &Id::State<'tcx>,
        def_id: Id,
        generics: GenericArgs<'tcx>,
    ) -> Vec<TraitProof<'tcx, Id>> {
        self.resolve_predicates(
            state,
            ItemPredicates::implied(self.elab_ctx, state, def_id),
            generics,
        )
    }

    /// Apply the given generics to the provided clauses and resolve the trait references in the
    /// current context.
    pub fn resolve_predicates<PredicateId: Clone>(
        &mut self,
        state: &Id::State<'tcx>,
        predicates: ItemPredicates<'tcx, PredicateId>,
        generics: GenericArgs<'tcx>,
    ) -> Vec<TraitProof<'tcx, Id>> {
        let tcx = self.elab_ctx.tcx;
        predicates
            .iter_trait_clauses()
            // Substitute the item generics
            .map(|(_, trait_ref)| {
                EarlyBinder::bind(tcx, trait_ref)
                    .instantiate(tcx, generics)
                    .skip_normalization()
            })
            // Resolve
            .map(|trait_ref| self.resolve(state, &trait_ref))
            .collect()
    }
}

/// Attempts to resolve an obligation to an `ImplSource`. The result is a shallow `ImplSource`
/// resolution, meaning that we do not resolve all nested obligations on the impl. Note that type
/// check should guarantee to us that all nested obligations *could be* resolved if we wanted to.
///
/// This expects that `trait_ref` is fully normalized.
///
/// This is based on `rustc_traits::codegen::codegen_select_candidate` in rustc.
fn shallow_resolve_trait_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    param_env: ParamEnv<'tcx>,
    trait_ref: PolyTraitRef<'tcx>,
) -> Result<ImplSource<'tcx, ()>, CodegenObligationError> {
    use rustc_infer::infer::TyCtxtInferExt;
    use rustc_middle::traits::CodegenObligationError;
    use rustc_middle::ty::TypeVisitableExt;
    use rustc_trait_selection::traits::{
        Obligation, ObligationCause, ObligationCtxt, SelectionContext, SelectionError,
    };
    // Do the initial selection for the obligation. This yields the
    // shallow result we are looking for -- that is, what specific impl.
    let infcx = tcx
        .infer_ctxt()
        .ignoring_regions()
        .build(TypingMode::PostAnalysis);
    let mut selcx = SelectionContext::new(&infcx);

    let obligation_cause = ObligationCause::dummy();
    let obligation = Obligation::new(tcx, obligation_cause, param_env, trait_ref);

    let selection = match selcx.poly_select(&obligation) {
        Ok(Some(selection)) => selection,
        Ok(None) => return Err(CodegenObligationError::Ambiguity),
        Err(SelectionError::Unimplemented) => return Err(CodegenObligationError::Unimplemented),
        Err(_) => return Err(CodegenObligationError::Ambiguity),
    };

    // Currently, we use a fulfillment context to completely resolve
    // all nested obligations. This is because they can inform the
    // inference of the impl's type parameters.
    // FIXME(-Znext-solver): Doesn't need diagnostics if new solver.
    let ocx = ObligationCtxt::new(&infcx);
    let impl_source = selection.map(|obligation| {
        ocx.register_obligation(obligation.clone());
    });

    let errors = ocx.evaluate_obligations_error_on_ambiguity();
    if errors.has_errors() {
        return Err(CodegenObligationError::Ambiguity);
    }

    let impl_source = infcx.deeply_resolve_ignoring_regions(impl_source);
    let impl_source = tcx.erase_and_anonymize_regions(impl_source);

    if impl_source.has_infer() {
        // Unused lifetimes on an impl get replaced with inference vars, but never resolved.
        return Err(CodegenObligationError::Ambiguity);
    }

    Ok(impl_source)
}
