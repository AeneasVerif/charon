use std::{fmt::Debug, hash::Hash, ops::Deref, sync::Arc};

use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::{self, GenericArg, GenericArgs, TypeVisitableExt};

use crate::{
    GenericParams, ItemPredicates, PredicateDirection, PredicateSearcher, TraitProof,
    TraitProofKind, inherits_parent_clauses, normalize, self_predicate,
};

/// The identifier of an item; generalizes over rustc's `DefId` to allow for virtual items.
pub trait ItemId: Clone + Debug + Hash + PartialEq + Eq {
    /// State needed to query information about this item.
    type State<'tcx>: ?Sized;

    /// An identifier that refers to a real Rust item.
    fn from_rust_def_id<'tcx>(state: &Self::State<'tcx>, def_id: DefId) -> Self;

    /// The item whose identity is used for predicate ids.
    // FIXME: Remove once we've clarified the derived items situation.
    fn predicate_owner(&self) -> Self {
        self.clone()
    }

    /// The generics of this item.
    fn generics_of<'tcx>(&self, state: &Self::State<'tcx>) -> GenericParams<'tcx, Self>;

    /// The clauses that can be assumed when inside this item.
    fn param_env<'tcx>(&self, state: &Self::State<'tcx>) -> ty::ParamEnv<'tcx>;

    /// The predicates defined directly on this item.
    fn predicates_defined_on<'tcx>(
        &self,
        state: &Self::State<'tcx>,
        direction: PredicateDirection,
    ) -> ItemPredicates<'tcx, Self>;

    /// If this item is a trait, return its Self predicate.
    fn self_pred<'tcx>(&self, state: &Self::State<'tcx>) -> Option<ty::PolyTraitRef<'tcx>>;

    /// The type of this item as an associated type projection, if it is a trait associated type.
    fn as_identity_assoc_ty<'tcx>(&self, state: &Self::State<'tcx>) -> Option<ty::Ty<'tcx>>;

    /// If this item is typechecked together with its parent (e.g. inline consts and closures),
    /// return that parent.
    fn typeck_parent<'tcx>(&self, state: &Self::State<'tcx>) -> Option<Self>;

    /// If this item inherits the clauses of its parent, return the parent.
    fn parent_for_clauses<'tcx>(&self, state: &Self::State<'tcx>) -> Option<Self>;

    /// If this item is an associated item, return its parent.
    fn parent_of_assoc<'tcx>(&self, state: &Self::State<'tcx>) -> Option<Self>;

    /// Whether this item takes an explicit `Self: Trait` clause or whether it is allowed to refer
    /// to the ambiant one. Only relevant for associated items.
    fn takes_explicit_self_clause<'tcx>(&self, state: &Self::State<'tcx>) -> bool;

    /// If this item is an associated item definition, and the given impl implements it, returns
    /// the implemented associated item along with the generics of the impl that defines it, and
    /// whether that item is final, i.e. can't be overridden by a more specialized impl.
    fn find_in_impl<'tcx>(
        &self,
        state: &Self::State<'tcx>,
        typing_env: ty::TypingEnv<'tcx>,
        trait_impl: &Self,
        impl_generics: GenericArgs<'tcx>,
    ) -> Option<(Self, GenericArgs<'tcx>, bool)>;

    /// Whether this item is a trait associated item that has a default value.
    fn has_default_value<'tcx>(&self, state: &Self::State<'tcx>) -> bool;

    /// Whether this item is the builtin `impl<T> Destruct for T`, or an item derived from it.
    /// This impl is what proves `T: Destruct`, so we can't assume this even if
    /// `add_destruct_bounds` is true.
    fn in_builtin_destruct_impl<'tcx>(&self, state: &Self::State<'tcx>) -> bool;
}

impl ItemId for DefId {
    type State<'tcx> = ty::TyCtxt<'tcx>;

    fn from_rust_def_id<'tcx>(_: &Self::State<'tcx>, def_id: DefId) -> Self {
        def_id
    }

    fn generics_of<'tcx>(&self, tcx: &Self::State<'tcx>) -> GenericParams<'tcx, Self> {
        GenericParams::from_rustc(tcx, tcx.generics_of(*self))
    }

    fn param_env<'tcx>(&self, tcx: &Self::State<'tcx>) -> ty::ParamEnv<'tcx> {
        tcx.param_env(*self)
    }

    fn predicates_defined_on<'tcx>(
        &self,
        tcx: &Self::State<'tcx>,
        direction: PredicateDirection,
    ) -> ItemPredicates<'tcx, Self> {
        ItemPredicates::defined_on(*tcx, tcx, *self, direction)
    }

    fn self_pred<'tcx>(&self, tcx: &Self::State<'tcx>) -> Option<ty::PolyTraitRef<'tcx>> {
        match tcx.def_kind(*self) {
            DefKind::Trait | DefKind::TraitAlias => Some(self_predicate(*tcx, *self)),
            _ => None,
        }
    }

    fn as_identity_assoc_ty<'tcx>(&self, tcx: &Self::State<'tcx>) -> Option<ty::Ty<'tcx>> {
        (matches!(tcx.def_kind(*self), DefKind::AssocTy)
            && matches!(tcx.def_kind(tcx.parent(*self)), DefKind::Trait))
        .then(|| {
            ty::Ty::new_projection(
                *tcx,
                ty::IsRigid::No,
                *self,
                ty::GenericArgs::identity_for_item(*tcx, *self),
            )
        })
    }

    fn typeck_parent<'tcx>(&self, tcx: &Self::State<'tcx>) -> Option<Self> {
        tcx.is_typeck_child(*self)
            .then(|| tcx.typeck_root_def_id(*self))
    }

    fn parent_of_assoc<'tcx>(&self, tcx: &Self::State<'tcx>) -> Option<Self> {
        tcx.def_kind(*self).is_assoc().then(|| tcx.parent(*self))
    }

    fn parent_for_clauses<'tcx>(&self, tcx: &Self::State<'tcx>) -> Option<Self> {
        inherits_parent_clauses(*tcx, *self).then(|| tcx.parent(*self))
    }

    fn takes_explicit_self_clause<'tcx>(&self, tcx: &Self::State<'tcx>) -> bool {
        matches!(tcx.def_kind(*self), DefKind::AssocFn | DefKind::AssocConst)
    }

    fn find_in_impl<'tcx>(
        &self,
        tcx: &Self::State<'tcx>,
        typing_env: ty::TypingEnv<'tcx>,
        trait_impl: &Self,
        impl_generics: GenericArgs<'tcx>,
    ) -> Option<(Self, GenericArgs<'tcx>, bool)> {
        use rustc_infer::infer::TyCtxtInferExt;
        use rustc_middle::traits::specialization_graph::{self, Node};
        let trait_id = tcx.impl_trait_ref(*trait_impl).skip_binder().def_id;

        // do like rustc: look for the most specialised implementation
        let leaf_def = specialization_graph::ancestors(*tcx, trait_id, *trait_impl)
            .ok()?
            .leaf_def(*tcx, *self)?;
        let Node::Impl(defining_impl) = leaf_def.defining_node else {
            return None;
        };

        let impl_generics = if defining_impl == *trait_impl {
            // the item is defined in this impl, so the generics are correct
            impl_generics
        } else {
            // we need to unify the ancestor impl's trait ref with the specialised one
            let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(typing_env);
            let generics = rustc_trait_selection::traits::translate_args(
                &infcx,
                param_env,
                *trait_impl,
                impl_generics,
                leaf_def.defining_node,
            );
            // ...however the generics' regions may still contain inference variables,
            // so we have to erase them here.
            use rustc_type_ir::InferCtxtLike;
            ty::fold_regions(*tcx, generics, |r, _| {
                let ty::ReVar(vid) = r.kind() else { return r };
                let r = infcx.shallow_resolve_region_var(vid);
                if r.is_var() {
                    tcx.lifetimes.re_erased
                } else {
                    r
                }
            })
        };
        Some((leaf_def.item.def_id, impl_generics, leaf_def.is_final()))
    }

    fn has_default_value<'tcx>(&self, tcx: &Self::State<'tcx>) -> bool {
        tcx.def_kind(*self).is_assoc() && tcx.associated_item(*self).defaultness(*tcx).has_value()
    }

    fn in_builtin_destruct_impl<'tcx>(&self, _: &Self::State<'tcx>) -> bool {
        false
    }
}

/// Reference to an item, with generics as well as trait proofs for the required predicates.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ItemRef<'tcx, Id: ItemId = DefId> {
    // TODO: intern?
    contents: Arc<ItemRefContents<'tcx, Id>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ItemRefContents<'tcx, Id: ItemId = DefId> {
    /// The item being refered to.
    pub def_id: Id,
    /// The arguments provided to this item.
    pub generic_args: ty::GenericArgs<'tcx>,
    /// Witnesses of the trait clauses required by the item, e.g. `T: Sized` for `Option<T>`.
    pub trait_proofs: Vec<TraitProof<'tcx, Id>>,
    /// If we're referring to a trait associated item, this gives the trait clause/impl we're
    /// referring to, as well as the number of clauses required to mention the trait (cached for
    /// easy access).
    pub in_trait: Option<(TraitProof<'tcx, Id>, usize)>,
    /// Whether this item is an associated item that takes an explicit `Self: Trait` clause.
    pub needs_explicit_self_clause: bool,
    /// Whether this contains any reference to a type/const parameter.
    pub mentions_non_lt_param: bool,
    /// Whether we resolved this to an impl item that a more specialized impl may override for
    /// some instantiations of the generics. In that case this reference may be wrong.
    pub may_be_further_specialized: bool,
}

impl<'tcx, Id: ItemId> ItemRefContents<'tcx, Id> {
    fn intern(self) -> ItemRef<'tcx, Id> {
        ItemRef {
            contents: Arc::new(self),
        }
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum AssocItemResolution {
    /// Leave trait associated items as plain item references.
    None,
    /// Resolve the trait proof of a trait associated item, but keep the trait item id.
    TraitProof,
    /// Resolve the trait proof and, when possible, point to the concrete impl item.
    ImplItem,
}

impl<'tcx, Id: ItemId> PredicateSearcher<'tcx, Id> {
    /// Construct an `ItemRef` by filling in the trait proofs required to mention said item.
    ///
    /// If `resolve_assoc_item_trait_ref == true` and `(def_id, generics)` points to a trait
    /// associated item that can be resolved to a specific `impl`, `translate` rewrites `def_id` to
    /// the concrete associated item from that `impl` and rebases the generics.
    ///
    /// For instance, `<u32 as From<u8>>::from` produces a [`ItemRef`] with a [`DefId`] looking
    /// like `core::convert::num::Impl#42::from` when `resolve_impl` is `true`, otherwise keeps the
    /// `DefId` of the trait item definition: `core::convert::From::from`.
    pub fn resolve_item_reference(
        &mut self,
        state: &Id::State<'tcx>,
        def_id: Id,
        generics: ty::GenericArgs<'tcx>,
        assoc_item_resolution: AssocItemResolution,
    ) -> ItemRef<'tcx, Id> {
        let key = (def_id.clone(), generics, assoc_item_resolution);
        if let Some(entry) = self.item_refs_cache.get(&key) {
            return entry.clone();
        }

        let concrete = self.has_no_concrete_clauses && !generics.has_non_region_param();
        if concrete && let Some(entry) = self.elab_ctx.concrete_item_refs().borrow().get(&key) {
            return entry.clone();
        }
        let item_ref =
            self.resolve_item_reference_uncached(state, def_id, generics, assoc_item_resolution);
        if concrete {
            self.elab_ctx
                .concrete_item_refs()
                .borrow_mut()
                .insert(key.clone(), item_ref.clone());
        }
        self.item_refs_cache.insert(key, item_ref.clone());
        item_ref
    }

    fn resolve_item_reference_uncached(
        &mut self,
        state: &Id::State<'tcx>,
        mut def_id: Id,
        generics: ty::GenericArgs<'tcx>,
        assoc_item_resolution: AssocItemResolution,
    ) -> ItemRef<'tcx, Id> {
        use rustc_infer::infer::canonical::ir::TypeVisitableExt;
        let tcx = self.elab_ctx.tcx;
        let typing_env = self.typing_env;
        // Normalize the generics.
        let mut generics = normalize(tcx, typing_env, ty::Unnormalized::new_wip(generics));

        // If this is an associated item, resolve the trait reference.
        let mut trait_info = if assoc_item_resolution != AssocItemResolution::None
            && let Some(tr_def_id) = def_id.parent_of_assoc(state)
            && let Some(self_pred) = tr_def_id.self_pred(state)
        {
            // Substitute to be in the context of the current item.
            let generics = tr_def_id.generics_of(state).truncate(tcx, generics);
            let self_pred = ty::EarlyBinder::bind(tcx, self_pred)
                .instantiate(tcx, generics)
                .skip_norm_wip();
            let num_trait_req_clauses =
                ItemPredicates::required_recursively(self.elab_ctx, state, tr_def_id).len();
            Some((self.resolve(state, &self_pred), num_trait_req_clauses))
        } else {
            None
        };

        // If the reference is a known trait impl and the impl implements the target item, we can
        // point directly to the implemented item.
        let mut may_be_further_specialized = false;
        if assoc_item_resolution == AssocItemResolution::ImplItem
            && let Some((tinfo, _)) = &trait_info
            && let TraitProofKind::Concrete(impl_item_ref) = &tinfo.kind
        {
            // If the item is implemented, point to it; otherwise the item has a default and we're
            // already pointing to it.
            if let Some((implemented_item, impl_generics, is_final)) = def_id.find_in_impl(
                state,
                typing_env,
                &impl_item_ref.def_id,
                impl_item_ref.generics(),
            ) {
                def_id = implemented_item;
                generics = generics.rebase_onto(tcx, tinfo.pred.def_id(), impl_generics);
                // Same criterion as rustc's `resolve_associated_item`.
                may_be_further_specialized =
                    !is_final && tinfo.pred.skip_binder().still_further_specializable();
            }
            trait_info = None;
        }
        // Built-in impls never override default implementations.
        if assoc_item_resolution == AssocItemResolution::ImplItem
            && let Some((tinfo, _)) = &trait_info
            && let TraitProofKind::Builtin { .. } = &tinfo.kind
            && def_id.has_default_value(state)
        {
            trait_info = None;
        }

        let trait_proofs = self.resolve_item_required_predicates(state, def_id.clone(), generics);
        let needs_explicit_self_clause = def_id.takes_explicit_self_clause(state);
        let content = ItemRefContents {
            def_id,
            generic_args: generics,
            trait_proofs,
            in_trait: trait_info,
            needs_explicit_self_clause,
            mentions_non_lt_param: generics.has_non_region_param(),
            may_be_further_specialized,
        };
        content.intern()
    }
}

impl<'tcx, Id: ItemId> ItemRef<'tcx, Id> {
    /// Construct an `ItemRef` for items that can't have generics (e.g. modules).
    pub fn dummy_without_generics(def_id: Id) -> ItemRef<'tcx, Id> {
        let content = ItemRefContents {
            def_id,
            generic_args: Default::default(),
            trait_proofs: Default::default(),
            in_trait: Default::default(),
            needs_explicit_self_clause: false,
            mentions_non_lt_param: false,
            may_be_further_specialized: false,
        };
        content.intern()
    }

    /// The generics passed to the item.
    pub fn generics(&self) -> GenericArgs<'tcx> {
        self.generic_args
    }
    /// The trait proofs passed to the item.
    pub fn trait_proofs(&self) -> &[TraitProof<'tcx, Id>] {
        &self.trait_proofs
    }
    /// The generics passed to the item, except for trait associated items these are only the
    /// generics of the method/type/const itself; generics for the trait are available in
    /// `self.in_trait`.
    pub fn assoc_generics(&self) -> &[GenericArg<'tcx>] {
        let start = if let Some((tinfo, _)) = &self.in_trait {
            tinfo.pred.skip_binder().args.len()
        } else {
            0
        };
        &self.generic_args.as_slice()[start..]
    }
    /// The trait proofs passed to the item, except for trait associated items these are only the
    /// proofs of the method/type/const itself.
    pub fn assoc_trait_proofs(&self) -> &[TraitProof<'tcx, Id>] {
        let start = if let Some((_, num_trait_req_clauses)) = self.in_trait {
            // Assoc consts and methods get an extra `Self: Trait` clause as the first clause, we
            // skip that one too. Note: that clause is the same as `self.in_trait`.
            num_trait_req_clauses
                + if self.needs_explicit_self_clause {
                    1
                } else {
                    0
                }
        } else {
            0
        };
        &self.trait_proofs[start..]
    }
}

impl<'tcx, Id: ItemId> Deref for ItemRef<'tcx, Id> {
    type Target = ItemRefContents<'tcx, Id>;
    fn deref(&self) -> &Self::Target {
        &self.contents
    }
}
