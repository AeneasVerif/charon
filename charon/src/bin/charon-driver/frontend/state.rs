use crate::frontend::prelude::*;
use annotate_snippets::Level;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt};
use std::cell::RefCell;

mod base {
    use crate::frontend::prelude::*;
    use itertools::Itertools;
    use rustc_hash::FxHashMap;
    use rustc_hir::def_id::{CrateNum, LOCAL_CRATE};
    use rustc_middle::ty;
    use rustc_span::symbol::Symbol;
    use rustc_trait_elaboration::{ElaborationCtx, ItemRefKey, intern::Interner};
    use std::{cell::RefCell, sync::Arc};

    pub struct LocalContextS {
        pub vars: HashMap<rustc_middle::thir::LocalVarId, String>,
    }

    impl Default for LocalContextS {
        fn default() -> Self {
            Self::new()
        }
    }

    impl LocalContextS {
        pub fn new() -> LocalContextS {
            LocalContextS {
                vars: HashMap::default(),
            }
        }
    }

    /// Used for [`GlobalCache::per_item`]
    #[derive(PartialEq, Eq, Hash)]
    pub struct CachedId {
        pub id: DefId,
        pub is_instantiated: bool,
    }

    /// Global caches
    #[derive(Default)]
    pub struct GlobalCache<'tcx> {
        /// Per-item cache. We cache instantiated items separately, as those should be resolved
        /// in the empty environment.
        pub per_item: HashMap<CachedId, Rc<RefCell<ItemCache<'tcx>>>>,
        /// Map rustc def ids to their frontend counterpart.
        pub def_ids: HashMap<RDefId, DefId>,
        /// Data for synthetic items. See the `synthetic_items` module.
        pub synthetic_item_data: HashMap<SyntheticItem, SyntheticItemData<'tcx>>,
        /// Anonymous allocations we turned into globals, in encounter order. Used to keep
        /// the order of globals stable across runs.
        pub anon_allocs: indexmap::IndexSet<RAllocId, rustc_hash::FxBuildHasher>,
        /// The state shared by the constant readers.
        pub const_reader_state: rustc_const_uneval::ReaderState<'tcx>,
        /// Cached names and disambiguators for crate names.
        pub disambiguated_crate_names: Option<FxHashMap<CrateNum, (Symbol, u32)>>,
    }

    impl<'tcx> GlobalCache<'tcx> {
        pub fn crate_name(&mut self, tcx: ty::TyCtxt<'tcx>, krate: CrateNum) -> (Symbol, u32) {
            self.disambiguated_crate_names
                .get_or_insert_with(|| {
                    std::iter::once(LOCAL_CRATE)
                        .chain(tcx.crates(()).iter().copied())
                        .into_group_map_by(|&cnum| tcx.crate_name(cnum))
                        .into_iter()
                        .filter(|(_, crates_by_this_name)| crates_by_this_name.len() > 1)
                        .flat_map(|(name, mut crates_by_this_name)| {
                            crates_by_this_name.sort_by_key(|&cnum| {
                                // `tcx.stable_crate_id` isn't actually so stable across machines.
                                // We try our own stability here based on paths.
                                let source_file = tcx
                                    .sess
                                    .source_map()
                                    .span_to_filename(tcx.def_span(cnum.as_def_id()))
                                    .prefer_remapped_unconditionally()
                                    .to_string_lossy()
                                    .into_owned();
                                let extern_paths = if cnum == LOCAL_CRATE {
                                    Vec::new()
                                } else {
                                    tcx.crate_extern_paths(cnum)
                                        .iter()
                                        .map(|path| path.display().to_string())
                                        .collect_vec()
                                };
                                (
                                    cnum != LOCAL_CRATE,
                                    source_file,
                                    extern_paths,
                                    cnum.as_u32(),
                                )
                            });
                            crates_by_this_name.into_iter().enumerate().map(
                                move |(disambiguator, cnum)| (cnum, (name, disambiguator as u32)),
                            )
                        })
                        .collect()
                })
                .get(&krate)
                .copied()
                .unwrap_or_else(|| (tcx.crate_name(krate), 0))
        }
    }

    /// Per-item cache
    #[derive(Default)]
    pub struct ItemCache<'tcx> {
        /// The translated definition, optionally instantiated with generic arguments.
        pub full_defs: HashMap<Option<ty::GenericArgs<'tcx>>, Arc<FullDef<'tcx>>>,
        /// Cache the `Ty` translations.
        pub tys: HashMap<ty::Ty<'tcx>, Ty<'tcx>>,
        /// Cache the `ItemRef` translations. This is fast because `GenericArgs` is interned.
        pub item_refs: HashMap<ItemRefKey<'tcx, DefId>, ItemRef<'tcx>>,
        /// Cache of trait refs to resolved trait proofs.
        pub trait_proofs:
            HashMap<ty::PolyTraitRef<'tcx>, crate::frontend::traits::TraitProof<'tcx>>,
        /// Generics for this item, if it is virtual.
        pub virtual_generics: Option<rustc_trait_elaboration::GenericParams<'tcx, DefId>>,
        /// Trait clauses required to make this type alias well-formed.
        pub alias_clauses: Option<Vec<ty::Clause<'tcx>>>,
    }

    #[derive(Clone)]
    pub struct Base<'tcx> {
        pub ty_interner: &'tcx Interner<'tcx, TyKind<'tcx>>,
        pub trait_proof_interner: &'tcx Interner<'tcx, TraitProofContents<'tcx>>,
        pub item_ref_interner: &'tcx Interner<'tcx, ItemRefContents<'tcx>>,
        pub options: Rc<crate::frontend::options::Options>,
        pub local_ctx: Rc<RefCell<LocalContextS>>,
        pub opt_def_id: Option<rustc_hir::def_id::DefId>,
        pub cache: Rc<RefCell<GlobalCache<'tcx>>>,
        pub elab_ctx: crate::frontend::traits::ElaborationCtx<'tcx, DefId>,
        pub tcx: ty::TyCtxt<'tcx>,
    }

    impl<'tcx> Base<'tcx> {
        pub fn new(
            tcx: rustc_middle::ty::TyCtxt<'tcx>,
            options: crate::frontend::options::Options,
            bounds_options: crate::frontend::options::BoundsOptions,
        ) -> Self {
            Self {
                tcx,
                ty_interner: Box::leak(Box::default()),
                trait_proof_interner: Box::leak(Box::default()),
                item_ref_interner: Box::leak(Box::default()),
                cache: Default::default(),
                options: Rc::new(options),
                // Always prefer `s.owner_id()` to `s.base().opt_def_id`.
                // `opt_def_id` is used in `utils` for error reporting
                opt_def_id: None,
                local_ctx: Rc::new(RefCell::new(LocalContextS::new())),
                elab_ctx: ElaborationCtx::new(tcx, bounds_options),
            }
        }
    }
}

pub use self::base::*;

pub trait BaseState<'tcx>: Sized {
    fn base(&self) -> &Base<'tcx>;

    fn tcx(&self) -> TyCtxt<'tcx> {
        self.base().tcx
    }

    /// Raise an error or warning.
    fn raise(&self, level: Level, span: Span, msg: String) {
        let backtrace = std::backtrace::Backtrace::capture();
        eprintln!("{}", backtrace);
        let dcx = self.tcx().dcx();
        if level == Level::ERROR {
            dcx.span_err(span, msg);
        } else {
            dcx.span_warn(span, msg);
        }
    }

    /// Create a state with the given owner.
    fn with_frontend_owner(&self, owner: &DefId) -> StateWithOwner<'tcx> {
        self.with_frontend_owner_for(owner, None)
    }
    /// Create a state with the given owner, instantiated with `args`.
    /// These must match the args the owner's `FullDef` was created with.
    fn with_frontend_owner_for(
        &self,
        owner: &DefId,
        args: Option<ty::GenericArgs<'tcx>>,
    ) -> StateWithOwner<'tcx> {
        debug_assert!(
            args.is_none_or(|args| !args.has_non_region_param()),
            "instantiated owners must have concrete args, got {args:?} for {owner:?}"
        );
        let mut base = self.base().clone();
        base.opt_def_id = owner.as_real_or_promoted();
        let key = CachedId {
            id: owner.clone(),
            is_instantiated: args.is_some(),
        };
        State {
            owner: Owner {
                def_id: owner.clone(),
                args,
                cache: self
                    .with_global_cache(|cache| cache.per_item.entry(key).or_default().clone()),
            },
            base,
        }
    }
    /// Create a state with the given owner.
    fn with_rustc_owner(&self, owner_id: RDefId) -> StateWithOwner<'tcx> {
        let owner = &owner_id.sinto(self);
        Self::with_frontend_owner(self, owner)
    }

    /// State with only access to the global state.
    fn base_state(&self) -> StateWithBase<'tcx> {
        State {
            base: self.base().clone(),
            owner: (),
        }
    }

    /// Access the global cache. You must not call `sinto` within this function as this will likely
    /// result in `BorrowMut` panics.
    fn with_global_cache<T>(&self, f: impl FnOnce(&mut GlobalCache<'tcx>) -> T) -> T {
        let base = self.base();
        let mut cache = base.cache.borrow_mut();
        f(&mut cache)
    }
    /// The cache for a given item.
    fn item_cache(&self, def_id: &DefId) -> Rc<RefCell<ItemCache<'tcx>>> {
        let key = CachedId {
            id: def_id.clone(),
            is_instantiated: false,
        };
        self.with_global_cache(|cache| cache.per_item.entry(key).or_default().clone())
    }
    /// Access the cache for a given item. You must not call `sinto` within this function as this
    /// will likely result in `BorrowMut` panics.
    fn with_item_cache<T>(&self, def_id: &DefId, f: impl FnOnce(&mut ItemCache<'tcx>) -> T) -> T {
        f(&mut self.item_cache(def_id).borrow_mut())
    }
}

pub trait UnderOwnerState<'tcx>: BaseState<'tcx> {
    fn owner(&self) -> DefId;
    fn owner_args(&self) -> Option<ty::GenericArgs<'tcx>>;
    fn owner_is_instantiated(&self) -> bool {
        self.owner_args().is_some()
    }
    fn owner_cache(&self) -> &Rc<RefCell<ItemCache<'tcx>>>;

    fn param_env(&self) -> ty::ParamEnv<'tcx> {
        if self.owner_is_instantiated() {
            ty::ParamEnv::empty()
        } else {
            self.owner().param_env(self)
        }
    }
    fn typing_env(&self) -> ty::TypingEnv<'tcx> {
        if self.owner_is_instantiated() {
            ty::TypingEnv::fully_monomorphized()
        } else {
            self.owner().typing_env(self)
        }
    }

    fn as_state_with_owner(&self) -> StateWithOwner<'tcx> {
        State {
            base: self.base().clone(),
            owner: Owner {
                def_id: self.owner(),
                args: self.owner_args(),
                cache: self.owner_cache().clone(),
            },
        }
    }

    /// Access the cache for the current item. You must not call `sinto` within this function as
    /// this will likely result in `BorrowMut` panics.
    fn with_cache<T>(&self, f: impl FnOnce(&mut ItemCache<'tcx>) -> T) -> T {
        f(&mut self.owner_cache().borrow_mut())
    }
    fn with_predicate_searcher<T>(
        &self,
        f: impl FnOnce(&mut PredicateSearcher<'tcx>, &StateWithBase<'tcx>) -> T,
    ) -> T {
        let s = self;
        let base = s.base();
        let owner = s.owner();
        let base_state = s.base_state();
        let mut predicate_searcher = if s.owner_is_instantiated() {
            base.elab_ctx.monomorphic_predicate_searcher()
        } else {
            base.elab_ctx.predicate_searcher_for(&base_state, owner)
        };
        f(&mut predicate_searcher, &base_state)
    }
}

#[derive(Clone)]
pub struct State<'tcx, Owner> {
    pub base: Base<'tcx>,
    pub owner: Owner,
}

/// The item whose context we are in, with its cache.
// We keep the cache here rather than going through `GlobalCache` for perf reasons.
#[derive(Clone)]
pub struct Owner<'tcx> {
    def_id: DefId,
    /// Only `Some` if translating a monomorphic item, in which case we use them in the empty env.
    /// Otherwise we are translating polymorphically and the generics are in the environment.
    args: Option<ty::GenericArgs<'tcx>>,
    cache: Rc<RefCell<ItemCache<'tcx>>>,
}

pub type StateWithBase<'tcx> = State<'tcx, ()>;
pub type StateWithOwner<'tcx> = State<'tcx, Owner<'tcx>>;

impl<'tcx> StateWithBase<'tcx> {
    pub fn new(
        tcx: rustc_middle::ty::TyCtxt<'tcx>,
        options: crate::frontend::options::Options,
        bounds_options: crate::frontend::options::BoundsOptions,
    ) -> Self {
        Self {
            base: Base::new(tcx, options, bounds_options),
            owner: (),
        }
    }
}
impl<'tcx, O> BaseState<'tcx> for State<'tcx, O> {
    fn base(&self) -> &Base<'tcx> {
        &self.base
    }
}
impl<'tcx> UnderOwnerState<'tcx> for StateWithOwner<'tcx> {
    fn owner(&self) -> DefId {
        self.owner.def_id.clone()
    }
    fn owner_args(&self) -> Option<ty::GenericArgs<'tcx>> {
        self.owner.args
    }
    fn owner_cache(&self) -> &Rc<RefCell<ItemCache<'tcx>>> {
        &self.owner.cache
    }
}

impl<'tcx, A: BaseState<'tcx>, B> BaseState<'tcx> for (A, B) {
    fn base(&self) -> &Base<'tcx> {
        self.0.base()
    }
}
impl<'tcx, A: UnderOwnerState<'tcx>, B> UnderOwnerState<'tcx> for (A, B) {
    fn owner(&self) -> DefId {
        self.0.owner()
    }
    fn owner_args(&self) -> Option<ty::GenericArgs<'tcx>> {
        self.0.owner_args()
    }
    fn owner_cache(&self) -> &Rc<RefCell<ItemCache<'tcx>>> {
        self.0.owner_cache()
    }
}
