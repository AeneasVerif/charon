use rustc_middle::ty;
use rustc_span::def_id::DefId as RDefId;

pub use rustc_trait_elaboration as elaboration;
pub use rustc_trait_elaboration::{
    AssocItemResolution, ElaborationCtx, ItemId, ItemPredicate, ItemPredicateId, ItemPredicates,
    PredicateDirection, ToPolyTraitRef, erase_and_norm, erase_free_regions, normalize,
    self_predicate,
};

use crate::frontend::prelude::*;
use rustc_data_structures::intern::Interned;
use std::ops::Deref;

pub type PredicateSearcher<'tcx> = elaboration::PredicateSearcher<'tcx, DefId>;

#[derive(AdtInto)]
#[args(< S: UnderOwnerState<'tcx> >, from: elaboration::ImpliedPredicate<'tcx, DefId>, state: S as s)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TraitProofImpliedPredicate<'tcx> {
    AssocItem {
        /// Reference to the item, with generics (for GATs), e.g. the `T` and proof for `T: Clone`
        /// in the following example:
        /// ```ignore
        /// trait Foo {
        ///     type Type<T: Clone>: Debug;
        /// }
        /// ```
        item: ItemRef<'tcx>,
        /// The index of this predicate among the trait predicates returned by `ItemPredicates::Implied`.
        index: usize,
        /// Number of regions bound by the corresponding clause.
        bound_region_count: usize,
    },
    Parent {
        /// The index of this predicate among the trait predicates returned by `ItemPredicates::Implied`.
        index: usize,
        /// Number of regions bound by the corresponding clause.
        bound_region_count: usize,
    },
}

/// The source of a particular trait implementation. Most often this is either `Concrete` for a
/// concrete `impl Trait for Type {}` item, or `LocalBound` for a context-bound `where T: Trait`.
#[derive(AdtInto)]
#[args(< S: UnderOwnerState<'tcx> >, from: elaboration::TraitProofKind<'tcx, DefId>, state: S as s)]
#[append(FROM_TYPE::Builtin { .. } => unreachable!("builtin proofs are handled when translating the `TraitProof`"),)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TraitProofKind<'tcx> {
    /// A concrete `impl Trait for Type {}` item.
    Concrete(ItemRef<'tcx>),
    /// A context-bound clause like `where T: Trait`.
    LocalBound(GenericPredicateId),
    /// The implicit `Self: Trait` clause present inside a `trait Trait {}` item.
    // TODO: should we also get that clause for trait impls?
    SelfProof,
    /// `dyn Trait` is a wrapped value with a virtual table for trait
    /// `Trait`.  In other words, a value `dyn Trait` is a dependent
    /// triple that gathers a type τ, a value of type τ and an
    /// instance of type `Trait`.
    /// `dyn Trait` implements `Trait` using a built-in implementation; this refers to that
    /// built-in implementation.
    /// The proof describes how to prove the current predicate in the context of the `dyn Trait`
    /// self type, e.g. for `<dyn Trait as Supertrait>`.
    Dyn(DynBinder<'tcx, TraitProof<'tcx>>),
    /// A built-in trait whose implementation is computed by the compiler, such as `FnMut`. This
    /// morally points to an invisible `impl` block; as such it contains the information we may
    /// need from one.
    #[disable_mapping]
    Builtin {
        /// Extra data for the given trait.
        trait_data: BuiltinTraitData<'tcx>,
        /// The trait proofs required to satisfy the implied predicates on the trait declaration.
        /// E.g. since `FnMut: FnOnce`, a built-in `T: FnMut` impl would have a proof for
        /// `T: FnOnce`.
        proofs: Vec<TraitProof<'tcx>>,
        /// The values of the associated types for this trait.
        types: Vec<(DefId, Ty<'tcx>, Vec<TraitProof<'tcx>>)>,
        /// The impl whose vtable global is the vtable for this proof, if any.
        vtable_impl: Option<ItemRef<'tcx>>,
    },
    /// A predicate implied by `base` by following `path`.
    Derived {
        base: TraitProof<'tcx>,
        path: TraitProofImpliedPredicate<'tcx>,
    },
    /// An error happened while resolving traits.
    Error(String),
}

impl<'tcx> TraitProofKind<'tcx> {
    /// Returns `true` if this is an error proof.
    pub fn is_error(&self) -> bool {
        matches!(self, TraitProofKind::Error(_))
    }
}

#[derive(AdtInto)]
#[args(< S: UnderOwnerState<'tcx> >, from: elaboration::BuiltinTraitData<'tcx>, state: S as s)]
#[append(FROM_TYPE::Alias => unreachable!("trait aliases use their blanket impl"),)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum BuiltinTraitData<'tcx> {
    /// A virtual `Destruct` implementation.
    /// `Destruct` is implemented automatically for all types. For our purposes, we chose to attach
    /// the information about `drop_glue` to that trait. This data tells us what kind of
    /// `drop_glue` the target type has.
    Destruct(DestructData<'tcx>),
    /// An auto-trait.
    Auto,
    /// Some other builtin trait.
    Other(SolverTraitLangItem),
}

impl<'tcx> BuiltinTraitData<'tcx> {
    /// The generated impl we provide for this builtin, if any.
    fn generated_impl<S: UnderOwnerState<'tcx>>(
        &self,
        s: &S,
        pred: ty::PolyTraitRef<'tcx>,
    ) -> Option<ItemRef<'tcx>> {
        use SolverTraitLangItem::*;
        match self {
            Self::Destruct(DestructData::Glue { ty }) => {
                let item = match ty.kind() {
                    TyKind::Adt(adt) => &adt.item,
                    TyKind::Closure(closure) => &closure.item,
                    TyKind::Coroutine(coroutine) => &coroutine.item,
                    TyKind::Array(array) => &array.item,
                    TyKind::Slice(slice) => &slice.item,
                    TyKind::Tuple(tuple) => &tuple.item,
                    _ => return None,
                };
                Some(item.make_derived(s, DerivedItemKind::DestructImpl))
            }
            Self::Other(lang_item @ (Clone | FnAddrTrait | FnPtrTrait)) => {
                let shim = match lang_item {
                    Clone => ShimTrait::Clone,
                    FnAddrTrait => ShimTrait::FnAddr,
                    FnPtrTrait => ShimTrait::FnPtr,
                    _ => unreachable!(),
                };
                let pred = elaboration::erase_binder(s.base().tcx, pred);
                let ty: Ty<'tcx> = pred.self_ty().sinto(s);
                let item = match ty.kind() {
                    TyKind::Tuple(tuple) => tuple.item.erase(s),
                    TyKind::Coroutine(coroutine) => coroutine.item.erase(s),
                    // The other supported types with builtin impls are closures, fn pointers
                    // and fn defs.
                    _ => ty.callable_item()?.erase(s),
                };
                Some(item.make_derived(s, DerivedItemKind::ShimImpl(shim)))
            }
            Self::Other(Coroutine | Future | Iterator | AsyncIterator) => {
                let pred = elaboration::erase_binder(s.base().tcx, pred);
                let ty: Ty<'tcx> = pred.self_ty().sinto(s);
                let TyKind::Coroutine(coroutine) = ty.kind() else {
                    return None;
                };
                let item = coroutine.item.erase(s);
                Some(item.make_derived(s, DerivedItemKind::CoroutineImpl))
            }
            Self::Other(lang_item @ (FnOnce | FnMut | Fn)) => {
                let kind = match lang_item {
                    FnOnce => ClosureKind::FnOnce,
                    FnMut => ClosureKind::FnMut,
                    Fn => ClosureKind::Fn,
                    _ => unreachable!(),
                };
                let pred = elaboration::erase_binder(s.base().tcx, pred);
                let ty: Ty<'tcx> = pred.self_ty().sinto(s);
                let item = ty.callable_item()?.erase(s);
                Some(item.make_derived(s, DerivedItemKind::FnImpl(kind)))
            }
            _ => None,
        }
    }
}

sinto_reexport!(rustc_middle::ty::lang_items::SolverTraitLangItem);

#[derive(AdtInto)]
#[args(< S: UnderOwnerState<'tcx> >, from: elaboration::DestructData<'tcx>, state: S as s)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DestructData<'tcx> {
    /// A drop that does nothing, e.g. for scalars and pointers.
    Noop,
    /// An implicit `Destruct` local clause, if the `resolve_destruct_bounds` option is `false`. If
    /// that option is `true`, we'll add `Destruct` bounds to every type param, and use that to
    /// resolve `Destruct` impls of generics. If it's `false`, we use this variant to indicate that
    /// the clause comes from a generic or associated type.
    Implicit,
    /// The `drop_glue` is known and non-trivial.
    Glue {
        /// The type we're generating glue for.
        ty: Ty<'tcx>,
    },
}

/// A `TraitProof` describes the full data of a trait implementation. Because of generics, this may
/// need to combine several concrete trait implementation items. For example, `((1u8, 2u8),
/// "hello").clone()` combines the generic implementation of `Clone` for `(A, B)` with the
/// concrete implementations for `u8` and `&str`, represented as a tree.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TraitProof<'tcx> {
    contents: Interned<'tcx, TraitProofContents<'tcx>>,
}

impl<'tcx> TraitProof<'tcx> {
    /// The impl whose vtable global is the vtable for this proof, if any.
    pub fn vtable_impl(&self) -> Option<ItemRef<'tcx>> {
        match &self.kind {
            TraitProofKind::Concrete(impl_item) => Some(impl_item.clone()),
            TraitProofKind::Builtin { vtable_impl, .. } => vtable_impl.clone(),
            _ => None,
        }
    }
}

impl<'tcx> Deref for TraitProof<'tcx> {
    type Target = TraitProofContents<'tcx>;

    fn deref(&self) -> &Self::Target {
        &self.contents
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TraitProofContents<'tcx> {
    /// The trait predicate this is an impl for.
    pub pred: Binder<TraitRef<'tcx>>,
    /// The kind of implemention of the root of the tree.
    pub kind: TraitProofKind<'tcx>,
}

impl<'tcx, S: UnderOwnerState<'tcx>> SInto<S, TraitProof<'tcx>>
    for elaboration::TraitProof<'tcx, DefId>
{
    fn sinto(&self, s: &S) -> TraitProof<'tcx> {
        let kind = match &self.kind {
            elaboration::TraitProofKind::Builtin {
                trait_data: elaboration::BuiltinTraitData::Alias,
                ..
            } => {
                let trait_ref = elaboration::erase_binder(s.base().tcx, self.pred);
                let impl_id = trait_ref
                    .def_id
                    .sinto(s)
                    .make_derived(DerivedItemKind::TraitAliasImpl);
                TraitProofKind::Concrete(ItemRef::translate_from_frontend_def_id(
                    s,
                    impl_id,
                    trait_ref.args,
                ))
            }
            elaboration::TraitProofKind::Builtin {
                trait_data,
                proofs,
                types,
            } => {
                let trait_data: BuiltinTraitData<'tcx> = trait_data.sinto(s);
                if let Some(item) = trait_data.generated_impl(s, self.pred) {
                    TraitProofKind::Concrete(item)
                } else {
                    let vtable_impl = match trait_data {
                        // For auto traits, the vtable belongs to the `Destruct` impl of the type.
                        BuiltinTraitData::Auto => {
                            let trait_ref = elaboration::erase_binder(s.base().tcx, self.pred);
                            solve_destruct(s, trait_ref.self_ty()).vtable_impl()
                        }
                        _ => {
                            let trait_ref: Binder<TraitRef> = self.pred.sinto(s);
                            Some(trait_ref.value.make_derived(s, DerivedItemKind::MarkerImpl))
                        }
                    };
                    TraitProofKind::Builtin {
                        trait_data,
                        proofs: proofs.sinto(s),
                        types: types.sinto(s),
                        vtable_impl,
                    }
                }
            }
            kind => kind.sinto(s),
        };
        TraitProof {
            contents: s.base().trait_proof_interner.intern(TraitProofContents {
                pred: self.pred.sinto(s),
                kind,
            }),
        }
    }
}

/// Given a clause `clause` in the context of some impl block `impl_did`, susbts correctly `Self`
/// from `clause` and (1) derive a `Clause` and (2) resolve a `TraitProof`.
pub fn super_clause_to_clause_and_trait_proof<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    impl_did: rustc_span::def_id::DefId,
    clause: rustc_middle::ty::Clause<'tcx>,
    span: rustc_span::Span,
) -> Option<(Clause<'tcx>, TraitProof<'tcx>, Span)> {
    let tcx = s.base().tcx;
    if !matches!(
        tcx.def_kind(impl_did),
        rustc_hir::def::DefKind::Impl { of_trait: true }
    ) {
        return None;
    }
    let impl_trait_ref = rustc_middle::ty::Binder::dummy(
        tcx.impl_trait_ref(impl_did)
            .instantiate_identity()
            .skip_normalization(),
    );
    let new_clause = clause.instantiate_supertrait(tcx, impl_trait_ref);
    let trait_proof = solve_trait(
        s,
        new_clause
            .as_predicate()
            .as_trait_clause()?
            .to_poly_trait_ref(),
    );
    let new_clause = new_clause.sinto(s);
    Some((new_clause, trait_proof, span.sinto(s)))
}

/// This is the entrypoint of the solving.
#[tracing::instrument(level = "trace", skip(s))]
pub fn solve_trait<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    trait_ref: rustc_middle::ty::PolyTraitRef<'tcx>,
) -> TraitProof<'tcx> {
    if let Some(trait_proof) = s.with_cache(|cache| cache.trait_proofs.get(&trait_ref).cloned()) {
        return trait_proof;
    }
    let trait_proof = s.with_predicate_searcher(|pred_searcher, elab_ctx| {
        pred_searcher.resolve(elab_ctx, &trait_ref)
    });
    let trait_proof: TraitProof = trait_proof.sinto(s);
    s.with_cache(|cache| cache.trait_proofs.insert(trait_ref, trait_proof.clone()));
    trait_proof
}

/// Translate a reference to an item, resolving the appropriate trait clauses as needed.
#[tracing::instrument(level = "trace", skip(s), ret)]
pub fn translate_item_ref<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    def_id: RDefId,
    generics: ty::GenericArgs<'tcx>,
) -> ItemRef<'tcx> {
    ItemRef::translate(s, def_id, generics)
}

/// Solve the trait obligations for implementing a trait (or for trait associated type bounds) in
/// the current context.
#[tracing::instrument(level = "trace", skip(s), ret)]
pub fn solve_item_implied_traits<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    def_id: DefId,
    generics: ty::GenericArgs<'tcx>,
) -> Vec<TraitProof<'tcx>> {
    let predicates = ItemPredicates::implied(s.base().elab_ctx, &s.base_state(), def_id);
    solve_item_traits_inner(s, generics, predicates)
}

/// Apply the given generics to the provided clauses and resolve the trait references in the
/// current context.
fn solve_item_traits_inner<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    generics: ty::GenericArgs<'tcx>,
    predicates: ItemPredicates<'tcx, DefId>,
) -> Vec<TraitProof<'tcx>> {
    let tcx = s.base().tcx;
    let typing_env = s.typing_env();
    predicates
        .iter_trait_clauses()
        // Substitute the item generics
        .map(|(_, trait_ref)| ty::EarlyBinder::bind(tcx, trait_ref).instantiate(tcx, generics))
        .map(|trait_ref| normalize(tcx, typing_env, trait_ref))
        // Resolve
        .map(|trait_ref| solve_trait(s, trait_ref))
        .collect()
}

/// Retrieve the `Self: Trait` clause for a trait associated item.
pub fn self_clause_for_item<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    def_id: RDefId,
    generics: rustc_middle::ty::GenericArgs<'tcx>,
) -> Option<TraitProof<'tcx>> {
    let tcx = s.base().tcx;

    let tr_def_id = tcx.trait_of_assoc(def_id)?;
    // The "self" predicate in the context of the trait.
    let self_pred = self_predicate(tcx, tr_def_id);
    // Substitute to be in the context of the current item.
    let generics = generics.truncate_to(tcx, tcx.generics_of(tr_def_id));
    let self_pred = ty::EarlyBinder::bind(tcx, self_pred)
        .instantiate(tcx, generics)
        .skip_normalization();

    // Resolve
    Some(solve_trait(s, self_pred))
}

/// Solve the `T: Sized` predicate.
pub fn solve_sized<'tcx, S: UnderOwnerState<'tcx>>(s: &S, ty: ty::Ty<'tcx>) -> TraitProof<'tcx> {
    let tcx = s.base().tcx;
    let sized_trait = tcx.lang_items().sized_trait().unwrap();
    let ty = erase_free_regions(tcx, ty);
    let tref = ty::Binder::dummy(ty::TraitRef::new(tcx, sized_trait, [ty]));
    solve_trait(s, tref)
}

/// Solve the `T: Copy` predicate.
pub fn solve_copy<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    ty: ty::Ty<'tcx>,
) -> Option<TraitProof<'tcx>> {
    let tcx = s.base().tcx;
    let copy_trait = tcx.lang_items().copy_trait().unwrap();
    let ty = erase_free_regions(tcx, ty);
    let tref = ty::Binder::dummy(ty::TraitRef::new(tcx, copy_trait, [ty]));
    let proof = solve_trait(s, tref);
    (!proof.kind.is_error()).then_some(proof)
}

/// Solve the `T: Destruct` predicate.
pub fn solve_destruct<'tcx, S: UnderOwnerState<'tcx>>(s: &S, ty: ty::Ty<'tcx>) -> TraitProof<'tcx> {
    let tcx = s.base().tcx;
    let destruct_trait = tcx.lang_items().destruct_trait().unwrap();
    let tref = ty::Binder::dummy(ty::TraitRef::new(tcx, destruct_trait, [ty]));
    solve_trait(s, tref)
}
