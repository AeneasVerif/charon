//! This file governs the overall translation of items.
//!
//! Translation works as follows: we translate each `TransItemSource` of interest into an
//! appropriate item. In the process of translating an item we may find more `hax::DefId`s of
//! interest; we register those as an appropriate `TransItemSource`, which will 1/ enqueue the item
//! so that it eventually gets translated too, and 2/ return an `ItemId` we can use to refer to
//! it.
//!
//! We start with the DefId of the current crate (or of anything passed to `--start-from`) and
//! recursively translate everything we find.
//!
//! There's another important component at play: opacity. Each item is assigned an opacity based on
//! its name. By default, items from the local crate are transparent and items from foreign crates
//! are opaque (this can be controlled with `--include`, `--opaque` and `--exclude`). If an item is
//! opaque, its signature/"outer shell" will be translated (e.g. for functions that's the
//! signature) but not its contents.
use itertools::Itertools;
use petgraph::visit::{Dfs, Walker};
use rustc_hash::{FxHashMap, FxHashSet as HashSet};
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::{def_id::DefId, sym};
use std::cell::RefCell;
use std::path::PathBuf;

use super::translate_ctx::*;
use crate::hax;
use crate::hax::{BaseState, SInto};
use charon_lib::ast::*;
use charon_lib::name_matcher::NamePattern;
use charon_lib::options::{CliOpts, ConstHandling, StartFrom, TranslateOptions};
use charon_lib::transform::TransformCtx;

/// The id of an untranslated item. Note that a given `DefId` may show up as multiple different
/// item sources, e.g. a constant will have both a `Global` version (for the constant itself) and a
/// `FunDecl` one (for its initializer function).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TransItemSource<'tcx> {
    pub item: RustcItem<'tcx>,
    pub kind: TransItemSourceKind,
}

/// Refers to a rustc item. Can be either the polymorphic version (`Poly`) of the item, or a
/// monomorphization (`Mono` or `MonoTrait`) of it.
/// For `MonoTrait` items, their kind should be either `trait decl` or `struct vtable`:
///     1. the trait is translated as in poly mode, except that we don't translate any of its
///        associated item lists.
///     2. the vtable is translated with erased signature of the methods and without generic types.
///        In other words, there is one "opaque" vtable per trait.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RustcItem<'tcx> {
    Poly(hax::DefId),
    Mono(hax::ItemRef<'tcx>),
    MonoTrait(hax::DefId),
}

/// The kind of a [`TransItemSource`].
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TransItemSourceKind {
    Global,
    TraitDecl,
    TraitImpl(TransImplSource),
    Fun,
    Type,
    /// We don't translate these as proper items, but we translate them a bit in names.
    InherentImpl,
    /// We don't translate these as proper items, but we use them to explore the crate.
    Module,
    /// A cast of a stateless closure to a function pointer.
    ClosureAsFnCast,
    /// The virtual table struct definition for a trait. The `DefId` is that of the trait.
    VTable,
    /// The static vtable value for a specific impl.
    VTableInstance(TransImplSource),
    /// Shim function to store a method in a vtable; given a method with `self: Ptr<Self>` argument,
    /// this takes a `Ptr<dyn Trait>` and forwards to the method. For a normal impl the `DefId`
    /// refers to the method implementation; for a derived `FnImpl` item it refers to the impl.
    VTableMethod(TransImplSource),
    /// The drop shim function to be used in the vtable as a field.
    VTableDropShim(TransImplSource),
    /// The fallback body of an intrinsic. The `DefId` is that of the intrinsic.
    IntrinsicFallback,
}

/// The kind of a [`TransItemSourceKind::TraitImpl`].
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TransImplSource {
    /// A user-written trait impl with a `DefId`, or a hax derived item.
    Normal,
}

/// The built-in impl or method to generate. These impls use a hax derived id.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VirtualImplKind {
    /// A fictitious `impl Destruct for T` whose `drop_glue` method contains the drop glue code for
    /// `T`: it calls `Drop::drop` for the type and then drops its fields.
    Destruct,
    /// An impl of the appropriate `Fn*` trait for a closure, function item or function pointer.
    /// Its method is `call_once`, `call_mut` or `call`.
    Callable(ClosureKind),
}

impl<'tcx> TransItemSource<'tcx> {
    pub fn new(item: RustcItem<'tcx>, kind: TransItemSourceKind) -> Self {
        if let RustcItem::Mono(item) = &item {
            if item.has_non_lt_param {
                panic!("Item is not monomorphic: {item:?}")
            }
        } else if let RustcItem::MonoTrait(_) = &item
            && !kind.is_for_trait()
        {
            panic!("Item kind {kind:?} should not be translated as monomorphic_trait")
        }
        Self { item, kind }
    }

    /// Refers to the given item. Depending on `monomorphize`, this chooses between the monomorphic
    /// and polymorphic versions of the item.
    pub fn from_item(
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
        monomorphize: bool,
    ) -> Self {
        if monomorphize {
            if kind.is_for_trait() {
                Self::monomorphic_trait(&item.def_id, kind)
            } else {
                Self::monomorphic(item, kind)
            }
        } else {
            Self::polymorphic(&item.def_id, kind)
        }
    }

    /// Refers to the polymorphic version of this item.
    pub fn polymorphic(def_id: &hax::DefId, kind: TransItemSourceKind) -> Self {
        Self::new(RustcItem::Poly(def_id.clone()), kind)
    }

    /// Refers to the monomorphic version of this item.
    pub fn monomorphic(item: &hax::ItemRef<'tcx>, kind: TransItemSourceKind) -> Self {
        Self::new(RustcItem::Mono(item.clone()), kind)
    }

    /// Refers to the monomorphic trait (or vtable).
    /// See the docs of `RustcItem::MonoTrait` for details.
    pub fn monomorphic_trait(def_id: &hax::DefId, kind: TransItemSourceKind) -> Self {
        Self::new(RustcItem::MonoTrait(def_id.clone()), kind)
    }

    pub fn def_id(&self) -> &hax::DefId {
        self.item.def_id()
    }

    /// Keep the same def_id but change the kind.
    pub(crate) fn with_kind(&self, kind: TransItemSourceKind) -> Self {
        let mut ret = self.clone();
        ret.kind = kind;
        ret
    }

    /// For virtual items that have a parent (typically a method impl), return this parent. Does
    /// not attempt to generally compute the parent of an item. Used to compute names.
    pub(crate) fn parent(&self, s: &impl hax::BaseState<'tcx>) -> Option<Self> {
        let parent_kind = match self.kind {
            TransItemSourceKind::Fun if let Some(kind) = self.def_id().as_derived() => {
                let impl_kind = match kind {
                    hax::DerivedItemKind::DropGlueMethod => hax::DerivedItemKind::DestructImpl,
                    hax::DerivedItemKind::FnCallMethod(kind) => {
                        hax::DerivedItemKind::FnImpl(kind.clone())
                    }
                    _ => return None,
                };
                let item = self.item.derived_base(s).make_derived(s, impl_kind);
                return Some(Self::new(
                    item,
                    TransItemSourceKind::TraitImpl(TransImplSource::Normal),
                ));
            }
            TransItemSourceKind::VTableMethod(TransImplSource::Normal) => {
                TransItemSourceKind::TraitImpl(TransImplSource::Normal)
            }
            TransItemSourceKind::VTableInstance(_) | TransItemSourceKind::VTableDropShim(_)
                if self.def_id().as_derived() == Some(&hax::DerivedItemKind::MarkerImpl) =>
            {
                return Some(Self::new(
                    self.item.derived_base(s),
                    TransItemSourceKind::TraitDecl,
                ));
            }
            TransItemSourceKind::VTableInstance(impl_kind)
            | TransItemSourceKind::VTableDropShim(impl_kind) => {
                TransItemSourceKind::TraitImpl(impl_kind)
            }
            _ => return None,
        };
        Some(self.with_kind(parent_kind))
    }

    /// Whether this item is the "main" item for this def_id (e.g. Destruct impl/methods are not
    /// the main item).
    pub(crate) fn is_charon_derived_item(&self) -> bool {
        self.kind.is_derived_item()
    }

    /// Whether this item keeps the attribute information of the underlying Rust DefId.
    pub(crate) fn use_base_attr_info(&self) -> bool {
        !(matches!(self.def_id().base, hax::DefIdBase::DerivedItem(..))
            || self.is_charon_derived_item())
            || matches!(
                self.def_id().base,
                hax::DefIdBase::DerivedItem(_, hax::DerivedItemKind::Initializer)
            )
            || (self.kind == TransItemSourceKind::Fun
                && matches!(
                    self.def_id().as_derived(),
                    Some(hax::DerivedItemKind::FnCallMethod(_))
                ))
    }
}

impl TransItemSourceKind {
    fn is_derived_item(self) -> bool {
        use TransItemSourceKind::*;
        !matches!(
            self,
            Global
                | TraitDecl
                | TraitImpl(TransImplSource::Normal)
                | InherentImpl
                | Module
                | Fun
                | Type
        )
    }

    pub fn is_trait_impl(&self) -> bool {
        matches!(self, Self::TraitImpl(..))
    }

    pub fn is_for_trait(&self) -> bool {
        matches!(
            self,
            TransItemSourceKind::TraitDecl | TransItemSourceKind::VTable
        )
    }

    /// Whether the item takes an extra lifetime parameter for the borrow of `self`.
    pub fn has_self_borrow_region(&self, def_id: &hax::DefId) -> bool {
        match self {
            Self::Fun => matches!(
                def_id.as_derived(),
                Some(
                    hax::DerivedItemKind::DropGlueMethod
                        | hax::DerivedItemKind::FnCallMethod(
                            hax::ClosureKind::Fn | hax::ClosureKind::FnMut
                        )
                )
            ),
            Self::VTableMethod(TransImplSource::Normal) => {
                matches!(
                    def_id.as_derived(),
                    Some(hax::DerivedItemKind::FnImpl(
                        hax::ClosureKind::Fn | hax::ClosureKind::FnMut
                    ))
                )
            }
            Self::VTableDropShim(..) => true,
            _ => false,
        }
    }

    /// Whether the corresponding item binds the late-bound lifetimes of the closure, or just its
    /// early-bound ones.
    pub fn has_closure_late_params(&self, def_id: &hax::DefId) -> bool {
        matches!(
            def_id.as_derived(),
            Some(hax::DerivedItemKind::FnImpl(_) | hax::DerivedItemKind::FnCallMethod(_))
        ) || matches!(self, Self::ClosureAsFnCast)
    }
}

impl<'tcx> RustcItem<'tcx> {
    pub fn def_id(&self) -> &hax::DefId {
        match self {
            RustcItem::Poly(def_id) => def_id,
            RustcItem::Mono(item_ref) => &item_ref.def_id,
            RustcItem::MonoTrait(def_id) => def_id,
        }
    }

    /// Refer to the (recursive) base item.
    pub fn derived_base(&self, s: &impl hax::BaseState<'tcx>) -> Self {
        match self {
            Self::Poly(def_id) => Self::Poly(def_id.derived_base().clone()),
            Self::Mono(item) => Self::Mono(item.derived_base(s)),
            Self::MonoTrait(def_id) => Self::MonoTrait(def_id.derived_base().clone()),
        }
    }

    /// Refer to the derived item.
    pub fn make_derived(&self, s: &impl hax::BaseState<'tcx>, kind: hax::DerivedItemKind) -> Self {
        match self {
            Self::Poly(def_id) => Self::Poly(def_id.clone().make_derived(kind)),
            Self::Mono(item) => Self::Mono(item.make_derived(s, kind)),
            Self::MonoTrait(def_id) => Self::MonoTrait(def_id.clone().make_derived(kind)),
        }
    }
}

impl<'tcx> TranslateCtx<'tcx> {
    /// If this is a trait method declaration, return the `DefId` of its parent trait.
    fn as_trait_method_decl(&mut self, def_id: &hax::DefId) -> Option<hax::DefId> {
        if matches!(def_id.kind, hax::DefKind::AssocFn)
            && let def = self.poly_hax_def(def_id).ok()?
            && let hax::FullDefKind::AssocFn(f) = def.kind()
            && let associated_item = f.associated_item()
            && let hax::AssocItemContainer::TraitContainer { trait_ref } =
                &associated_item.container
        {
            Some(trait_ref.def_id.clone())
        } else {
            None
        }
    }

    /// Resolve a path to a list of matching `DefId`s.
    pub fn resolve_path(
        &self,
        span: Span,
        pat: &NamePattern,
        strict: bool,
    ) -> Result<Vec<rustc_span::def_id::DefId>, Error> {
        super::resolve_path::def_path_def_ids(&self.hax_state, pat, strict).map_err(|err| {
            register_error!(self, span, "failed to resolve item path `{pat}`: {err}")
        })
    }

    /// Resolve a path that is expected to name exactly one item.
    pub fn resolve_single_path(
        &self,
        span: Span,
        pat: &NamePattern,
    ) -> Result<rustc_span::def_id::DefId, Error> {
        self.resolve_path(span, pat, true)?
            .into_iter()
            .exactly_one()
            .map_err(|_| register_error!(self, span, "expected exactly one item for path `{pat}`"))
    }

    fn register_polymorphic_function(&mut self, def_id: DefId) -> FunDeclId {
        let def_id = def_id.sinto(&self.hax_state);
        let item = TransItemSource::polymorphic(&def_id, TransItemSourceKind::Fun);
        self.register_and_enqueue(&None, item).expect_item()
    }

    fn register_poly_function_by_path(&mut self, path: &str) -> Result<FunDeclId, Error> {
        let path = NamePattern::parse(path).unwrap();
        let def_id = self.resolve_single_path(Span::dummy(), &path)?;
        Ok(self.register_polymorphic_function(def_id))
    }

    /// Register the std functions needed for `builtins_to_function_calls`.
    fn register_builtin_functions(&mut self) -> Result<(), Error> {
        if self.options.reconstruct_asserts {
            self.register_poly_function_by_path("core::hint::unreachable_unchecked")?;
        }
        if self.options.ops_to_function_calls {
            self.register_poly_function_by_path("array::as_slice")?;
            self.register_poly_function_by_path("array::as_mut_slice")?;
            self.register_poly_function_by_path("core::array::repeat")?;
        }
        if self.options.index_to_function_calls {
            let tcx = self.tcx;
            for (trait_id, method_name) in [
                (tcx.lang_items().index_trait().unwrap(), sym::index),
                (tcx.lang_items().index_mut_trait().unwrap(), sym::index_mut),
            ] {
                let impls = tcx.all_impls(trait_id).filter(|&impl_id| {
                    matches!(
                        tcx.impl_trait_ref(impl_id).skip_binder().self_ty().kind(),
                        ty::Array(..) | ty::Slice(..)
                    )
                });
                for impl_id in impls {
                    let method_id = tcx
                        .associated_items(impl_id)
                        .in_definition_order()
                        .find(|item| item.name() == method_name)
                        .unwrap()
                        .def_id;
                    self.register_polymorphic_function(method_id);
                }
            }
            let trait_id = self.tcx.get_diagnostic_item(sym::SliceIndex).unwrap();
            let impls = self.tcx.all_impls(trait_id).filter(|&impl_id| {
                let trait_ref = tcx.impl_trait_ref(impl_id).skip_binder();
                trait_ref.args.type_at(1).is_slice()
                    && match trait_ref.self_ty().kind() {
                        ty::Uint(ty::UintTy::Usize) => true,
                        ty::Adt(def, args) => {
                            tcx.is_lang_item(def.did(), rustc_attr_ir::LangItem::Range)
                                && args.type_at(0) == tcx.types.usize
                        }
                        _ => false,
                    }
            });
            for impl_id in impls {
                let methods = tcx
                    .associated_items(impl_id)
                    .in_definition_order()
                    .filter(|item| item.name() == sym::index || item.name() == sym::index_mut)
                    .map(|item| item.def_id);
                for method_id in methods {
                    self.register_polymorphic_function(method_id);
                }
            }
        }
        Ok(())
    }

    /// Returns the default translation kind for the given `DefId`. Returns `None` for items that
    /// we don't translate. Errors on unexpected items.
    pub fn base_kind_for_item(&mut self, def_id: &hax::DefId) -> Option<TransItemSourceKind> {
        use crate::hax::DefKind::*;
        Some(match &def_id.kind {
            Enum | Struct | Union | TyAlias | ForeignTy => TransItemSourceKind::Type,
            Fn | AssocFn => TransItemSourceKind::Fun,
            Const | Static { .. } | AssocConst => TransItemSourceKind::Global,
            Trait | TraitAlias => TransItemSourceKind::TraitDecl,
            Impl { of_trait: true } => TransItemSourceKind::TraitImpl(TransImplSource::Normal),
            Impl { of_trait: false } => TransItemSourceKind::InherentImpl,
            Mod | ForeignMod => TransItemSourceKind::Module,

            // We skip these
            ExternCrate | FnPtr | GlobalAsm | Macro { .. } | Use => return None,
            // These can happen when doing `--start-from` on a foreign crate. We can skip them
            // because their parents will already have been registered.
            Ctor { .. } | Variant => return None,
            // We cannot encounter these since they're not top-level items.
            AnonConst
            | AssocTy
            | Closure
            | ConstParam
            | Field
            | PromotedConst
            | LifetimeParam
            | OpaqueTy
            | SyntheticCoroutineBody
            | TestBinderConstraints
            | TyParam => {
                let span = self.def_span(def_id);
                register_error!(
                    self,
                    span,
                    "Cannot register item `{def_id:?}` with kind `{:?}`",
                    def_id.kind
                );
                return None;
            }
        })
    }

    /// List all the items of the crate and its dependencies. For the local crate,
    /// only visits HIR-backed items (i.e. skips synthetic ones).
    fn all_items(&self) -> impl Iterator<Item = DefId> + use<'tcx> {
        let tcx = self.tcx;
        let dep_items = tcx
            .crates(())
            .iter()
            .copied()
            .filter(move |&cnum| !tcx.crate_dep_kind(cnum).macros_only())
            .flat_map(move |krate| {
                (0..tcx.num_extern_def_ids(krate)).map(move |index| DefId {
                    krate,
                    index: rustc_span::def_id::DefIndex::from_usize(index),
                })
            });
        tcx.hir_crate_items(())
            .definitions()
            .map(|ldid| ldid.to_def_id())
            .chain(dep_items)
    }

    /// The functions exported under `symbol`.
    pub(crate) fn exported_fns(&mut self, symbol: &str) -> ExportedFns<'tcx> {
        use rustc_ast::expand::allocator::*;
        use rustc_attr_ir::Linkage;
        use rustc_hir::def::DefKind;
        use rustc_middle::middle::exported_symbols::ExportedSymbol;
        use rustc_symbol_mangling::mangle_internal_symbol;
        let tcx = self.tcx;
        let exported_fns = self.exported_fns.get_or_insert_with(|| {
            let local = tcx
                .hir_crate_items(())
                .definitions()
                .map(|ldid| ldid.to_def_id());
            let dependencies = tcx
                .crates(())
                .iter()
                .filter(|&&cnum| !tcx.crate_dep_kind(cnum).macros_only())
                .filter(|&&cnum| {
                    !tcx.is_panic_runtime(cnum)
                        || tcx.required_panic_strategy(cnum) == Some(tcx.sess.panic_strategy())
                })
                .flat_map(|&cnum| tcx.exported_non_generic_symbols(cnum))
                .filter_map(|(symbol, _)| match symbol {
                    ExportedSymbol::NonGeneric(def_id) => Some(*def_id),
                    _ => None,
                });
            let candidates = local
                .chain(dependencies)
                .filter(|&def_id| matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn))
                .filter(|&def_id| !tcx.generics_of(def_id).requires_monomorphization(tcx))
                .filter(|&def_id| tcx.codegen_fn_attrs(def_id).contains_extern_indicator());
            let mut exported_fns = FxHashMap::<String, ExportedFns>::default();
            for def_id in candidates {
                let instance = rustc_middle::ty::Instance::mono(tcx, def_id);
                let new = match tcx.codegen_fn_attrs(def_id).linkage {
                    None | Some(Linkage::External) => ExportedFns::Strong(instance),
                    Some(Linkage::WeakAny | Linkage::WeakODR) => ExportedFns::Weak(vec![instance]),
                    _ => continue,
                };
                let symbol = tcx.symbol_name(instance).name.to_string();
                exported_fns.entry(symbol).or_default().merge(new);
            }

            // Manually link the std allocator functions, which rustc willl generate.
            let shimmed_fns = ALLOCATOR_METHODS
                .iter()
                .map(|method| method.name)
                .chain([ALLOC_ERROR_HANDLER]);
            for name in shimmed_fns {
                let global_fn = mangle_internal_symbol(tcx, &global_fn_name(name));
                let default_fn = mangle_internal_symbol(tcx, &default_fn_name(name));
                // We only link them if no `#[global_allocator]`/`#[alloc_error_handler]` has
                // already defined them! In which case rust gives them a custom shim that needs
                // special-casing.
                if !exported_fns.contains_key(&global_fn)
                    && let Some(&ExportedFns::Strong(instance)) = exported_fns.get(&default_fn)
                {
                    exported_fns.insert(global_fn, ExportedFns::AllocatorShim(instance));
                }
            }

            exported_fns
        });
        exported_fns.get(symbol).cloned().unwrap_or_default()
    }

    /// Add this item to the queue of items to translate. Each translated item will then
    /// recursively register the items it refers to. We call this on the crate root and end up
    /// exploring the whole crate.
    #[tracing::instrument(skip(self))]
    pub fn enqueue_module_item(
        &mut self,
        def_id: &hax::DefId,
        // Item that contains this one.
        parent: ContainmentNode,
    ) -> Option<ItemOrModuleId> {
        if let Some(trait_def_id) = self.as_trait_method_decl(def_id) {
            // Selecting a method also selects its containing trait. Mark the method used so
            // its default body is enqueued even if the trait is opaque.
            let trait_item_id = self.enqueue_module_item(&trait_def_id, parent)?;
            let trait_id = trait_item_id.expect_item();
            let method_id = self.translate_trait_method_id(trait_id, def_id).ok()?;
            self.record_containment(parent, ContainmentNode::TraitMethod(trait_id, method_id));
            return Some(trait_item_id);
        }
        let kind = self.base_kind_for_item(def_id)?;
        let item_src = if self.options.monomorphize_with_hax {
            let s = self.hax_state.with_hax_owner(def_id);
            if !def_id.has_generics(&s) {
                // Monomorphize this item and the items it depends on.
                let item = hax::ItemRef::identity(&s, def_id.clone());
                TransItemSource::monomorphic(&item, kind)
            } else {
                // Skip polymorphic items.
                return None;
            }
        } else {
            TransItemSource::polymorphic(def_id, kind)
        };
        let id = self.register_and_enqueue(&None, item_src);
        self.record_containment(parent, id);
        Some(id)
    }

    /// Record that the parent contains the child, for the purposes of computing which items are
    /// included in the "started from" set.
    pub(crate) fn record_containment(
        &mut self,
        parent: impl Into<ContainmentNode>,
        child: impl Into<ContainmentNode>,
    ) {
        self.containment_graph
            .add_edge(parent.into(), child.into(), ());
    }

    /// Use the computed `containment_graph` to deduce which items should be considered as being
    /// targeted by `--start-from`, which then affects which items are used to compute used
    /// declarations.
    fn compute_started_from(&mut self) {
        let reachable: HashSet<_> = Dfs::new(&self.containment_graph, ContainmentNode::Start)
            .iter(&self.containment_graph)
            .collect();
        for node in &reachable {
            if let ContainmentNode::Item(ItemOrModuleId::Item(id)) = node
                && let Some(mut item) = self.translated.get_item_mut(*id)
            {
                item.item_meta().started_from = true;
            }
        }
        // Trait declarations also store method metadata.
        for tdecl in self.translated.trait_decls.iter_mut() {
            for (method_id, method) in tdecl.methods.iter_mut_indexed() {
                let node = ContainmentNode::TraitMethod(tdecl.def_id, method_id);
                method.skip_binder.item_meta.started_from = reachable.contains(&node);
            }
        }
    }

    /// Whether this item is polymorphic, while we are in monomorphic mode.
    pub(crate) fn is_poly_in_mono(&self, item_src: &TransItemSource) -> bool {
        self.options.monomorphize_with_hax && matches!(item_src.item, RustcItem::Poly(..))
    }

    pub(crate) fn register_no_enqueue(
        &mut self,
        dep_src: &Option<DepSource>,
        src: &TransItemSource<'tcx>,
    ) -> ItemOrModuleId {
        let item_id = match self.id_map.get(src) {
            Some(tid) => *tid,
            None => {
                use TransItemSourceKind::*;
                let trans_id = match src.kind {
                    Type | VTable => ItemId::Type(self.translated.type_decls.reserve_slot()),
                    TraitDecl => ItemId::TraitDecl(self.translated.trait_decls.reserve_slot()),
                    TraitImpl(..) => ItemId::TraitImpl(self.translated.trait_impls.reserve_slot()),
                    Global | VTableInstance(..) => {
                        ItemId::Global(self.translated.global_decls.reserve_slot())
                    }
                    Fun | ClosureAsFnCast | VTableMethod(..) | VTableDropShim(..)
                    | IntrinsicFallback => ItemId::Fun(self.translated.fun_decls.reserve_slot()),
                    InherentImpl | Module => {
                        return ItemOrModuleId::Module(src.def_id().real_rust_def_id());
                    }
                };
                // Add the id to the queue of declarations to translate
                self.id_map.insert(src.clone(), trans_id);
                self.reverse_id_map.insert(trans_id, src.clone());
                // Store the name early so the name matcher can identify paths.
                if let Ok(name) = self.translate_name(src) {
                    self.translated.item_names.insert(trans_id, name);
                }
                trans_id
            }
        };
        self.errors
            .borrow_mut()
            .register_dep_source(dep_src, item_id, src.def_id().is_local());
        ItemOrModuleId::Item(item_id)
    }

    /// Register this item source and enqueue it for translation.
    pub(crate) fn register_and_enqueue(
        &mut self,
        dep_src: &Option<DepSource>,
        item_src: TransItemSource<'tcx>,
    ) -> ItemOrModuleId {
        let id = self.register_no_enqueue(dep_src, &item_src);
        self.items_to_translate.push_back(item_src);
        id
    }

    /// Enqueue an item from its id.
    pub(crate) fn enqueue_id(&mut self, id: impl Into<ItemId>) {
        let id = id.into();
        if self.translated.get_item(id).is_none() {
            let item_src = self.reverse_id_map[&id].clone();
            self.items_to_translate.push_back(item_src);
        }
    }

    /// Register the associated types of this trait.
    pub fn register_assoc_items(
        &mut self,
        trait_def_id: &hax::DefId,
        trait_id: TraitDeclId,
    ) -> Result<(), Error> {
        if self.method_status.get(trait_id).is_some() {
            return Ok(());
        }
        let trait_def = self.poly_hax_def(trait_def_id)?;
        let hax::FullDefKind::Trait(t) = trait_def.kind() else {
            unreachable!()
        };
        let names = self
            .translated
            .assoc_item_names
            .get_or_insert_with(trait_id, Default::default);
        for item in t.items(&self.hax_state) {
            let name = TraitItemName(
                item.name
                    .as_ref()
                    .map(|n| n.to_string().into())
                    .unwrap_or_default(),
            );
            let id: AssocItemId = match item.kind {
                hax::AssocKind::Type { .. } => names.types.push(name).into(),
                hax::AssocKind::Fn { .. } => names.methods.push(name).into(),
                hax::AssocKind::Const { .. } => names.consts.push(name).into(),
            };
            self.assoc_item_id_map.insert(item.def_id.clone(), id);
        }
        // Add a virtual method to the `Destruct` trait.
        if trait_def.lang_item == Some(sym::destruct) {
            let method_name = TraitItemName("drop_glue".into());
            names.methods.push(method_name);
        }
        self.method_status.get_or_insert_with(trait_id, || {
            names.methods.map_ref(|_| MethodStatus::default())
        });
        Ok(())
    }

    /// Get the unique per-trait id corresponding to this associated item. The `DefId` can be of an
    /// item declaration or item implementation.
    pub fn translate_assoc_item_id(
        &mut self,
        trait_id: TraitDeclId,
        item_def_id: &hax::DefId,
    ) -> Result<AssocItemId, Error> {
        // The same assoc item `DefId` could belong to several `TraitDeclId`s because of
        // monomorphization, so we only return the item id if we know this trait's data is
        // initialized.
        if let Some(&item_id) = self.assoc_item_id_map.get(item_def_id)
            && self.method_status.get(trait_id).is_some()
        {
            return Ok(item_id);
        }

        let item_def = self.poly_hax_def(item_def_id)?;
        let assoc = match item_def.kind() {
            hax::FullDefKind::AssocTy(t) => t.associated_item(),
            hax::FullDefKind::AssocConst(c) => c.associated_item(),
            hax::FullDefKind::AssocFn(f) => f.associated_item(),
            _ => panic!("Unexpected def for associated item: {item_def:?}"),
        };
        let decl_def_id = assoc.implemented_trait_item_id();

        if decl_def_id != item_def_id
            && let Some(&item_id) = self.assoc_item_id_map.get(decl_def_id)
            && self.method_status.get(trait_id).is_some()
        {
            self.assoc_item_id_map.insert(item_def_id.clone(), item_id);
            return Ok(item_id);
        }

        let trait_def_id = decl_def_id.parent(&self.hax_state).unwrap();
        self.register_assoc_items(&trait_def_id, trait_id)?;
        let item_id = *self.assoc_item_id_map.get(decl_def_id).unwrap();
        Ok(item_id)
    }

    /// Register a trait method and return its `TraitMethodId`. This id is unique per trait.
    /// This does not make the method be considered "used"; use `mark_method_as_used` for that.
    pub fn translate_trait_method_id_no_enqueue(
        &mut self,
        trait_id: TraitDeclId,
        def_id: &hax::DefId,
    ) -> Result<TraitMethodId, Error> {
        let item_id = self.translate_assoc_item_id(trait_id, def_id)?;
        Ok(*item_id.as_method().unwrap())
    }
    /// Register a trait method and return its `TraitMethodId`. This id is unique per trait.
    /// This makes the method be considered "used".
    pub fn translate_trait_method_id(
        &mut self,
        trait_id: TraitDeclId,
        def_id: &hax::DefId,
    ) -> Result<TraitMethodId, Error> {
        let method_id = self.translate_trait_method_id_no_enqueue(trait_id, def_id)?;
        self.mark_method_as_used(trait_id, method_id);
        Ok(method_id)
    }
    /// Register a trait associated type and return its `AssocTypeId`. This id is unique per trait.
    pub fn translate_assoc_type_id(
        &mut self,
        trait_id: TraitDeclId,
        def_id: &hax::DefId,
    ) -> Result<AssocTypeId, Error> {
        let item_id = self.translate_assoc_item_id(trait_id, def_id)?;
        Ok(*item_id.as_type().unwrap())
    }
    /// Register a trait associated const and return its `AssocTypeId`. This id is unique per trait.
    pub fn translate_assoc_const_id(
        &mut self,
        trait_id: TraitDeclId,
        def_id: &hax::DefId,
    ) -> Result<AssocConstId, Error> {
        let item_id = self.translate_assoc_item_id(trait_id, def_id)?;
        Ok(*item_id.as_const().unwrap())
    }

    /// Claim the first type id for the declaration of the unit type.
    pub(crate) fn reserve_unit_decl(&mut self) {
        let def_id = hax::DefId::make_synthetic(&self.hax_state, hax::SyntheticItem::Tuple(0));
        let item_src = if self.options.monomorphize_with_hax
            && let Ok(def) = self.poly_hax_def(&def_id)
        {
            TransItemSource::monomorphic(def.this(), TransItemSourceKind::Type)
        } else {
            TransItemSource::polymorphic(&def_id, TransItemSourceKind::Type)
        };
        let id = if self.options.no_gen_tuple_structs {
            self.register_and_enqueue(&None, item_src)
        } else {
            self.register_no_enqueue(&None, &item_src)
        };
        assert_eq!(
            id,
            ItemOrModuleId::Item(TypeDeclId::UNIT.into()),
            "the unit type must come first"
        );
    }

    pub(crate) fn register_target_info(&mut self) {
        let target_data = &self.tcx.data_layout;
        let triple = self.get_target_triple();

        let mut primitive_alignments = SeqHashMap::default();
        primitive_alignments.insert(ScalarTy::Bool, rustc_abi::Align::ONE.bytes());
        for (ty, alignment) in [
            (IntegerTy::Signed(IntTy::I8), rustc_abi::Align::ONE.bytes()),
            (IntegerTy::Signed(IntTy::I16), target_data.i16_align.bytes()),
            (IntegerTy::Signed(IntTy::I32), target_data.i32_align.bytes()),
            (IntegerTy::Signed(IntTy::I64), target_data.i64_align.bytes()),
            (
                IntegerTy::Signed(IntTy::I128),
                target_data.i128_align.bytes(),
            ),
            (
                IntegerTy::Signed(IntTy::Isize),
                target_data.pointer_align().bytes(),
            ),
            (
                IntegerTy::Unsigned(UIntTy::U8),
                rustc_abi::Align::ONE.bytes(),
            ),
            (
                IntegerTy::Unsigned(UIntTy::U16),
                target_data.i16_align.bytes(),
            ),
            (
                IntegerTy::Unsigned(UIntTy::U32),
                target_data.i32_align.bytes(),
            ),
            (
                IntegerTy::Unsigned(UIntTy::U64),
                target_data.i64_align.bytes(),
            ),
            (
                IntegerTy::Unsigned(UIntTy::U128),
                target_data.i128_align.bytes(),
            ),
            (
                IntegerTy::Unsigned(UIntTy::Usize),
                target_data.pointer_align().bytes(),
            ),
        ] {
            primitive_alignments.insert(ScalarTy::Integer(ty), alignment);
        }
        primitive_alignments.insert(ScalarTy::Float(FloatTy::F16), target_data.f16_align.bytes());
        primitive_alignments.insert(ScalarTy::Float(FloatTy::F32), target_data.f32_align.bytes());
        primitive_alignments.insert(ScalarTy::Float(FloatTy::F64), target_data.f64_align.bytes());
        primitive_alignments.insert(
            ScalarTy::Float(FloatTy::F128),
            target_data.f128_align.bytes(),
        );
        // INFO: This is not explicitly guaranteed by the reference, but by the implementation of rustc.
        // https://doc.rust-lang.org/1.97.1/nightly-rustc/src/rustc_ty_utils/layout.rs.html#391
        primitive_alignments.insert(ScalarTy::Char, target_data.i32_align.bytes());

        let c_enum_smallest_repr_ty = match target_data.c_enum_min_size {
            rustc_abi::Integer::I8 => IntTy::I8,
            rustc_abi::Integer::I16 => IntTy::I16,
            rustc_abi::Integer::I32 => IntTy::I32,
            rustc_abi::Integer::I64 => IntTy::I64,
            rustc_abi::Integer::I128 => IntTy::I128,
        };

        let target = &self.tcx.sess.target;
        let info = TargetInfo {
            arch: self
                .translate_rustc_arch(&target.arch)
                .expect("all rustc Arch variants should be translated"),
            vendor: target.vendor_symbol().to_string(),
            os: self
                .translate_rustc_os(&target.os)
                .expect("all rustc Os variants should be translated"),
            env: self
                .translate_rustc_env(&target.env)
                .expect("all rustc Env variants should be translated"),
            cfg_abi: self
                .translate_rustc_cfg_abi(&target.cfg_abi)
                .expect("all rustc CfgAbi variants should be translated"),
            families: target.families.iter().map(|f| f.to_string()).collect(),
            binary_format: self
                .translate_rustc_binary_format(&target.binary_format)
                .expect("all rustc BinaryFormat variants should be translated"),
            panic_strategy: self
                .translate_rustc_panic_strategy(&self.tcx.sess.panic_strategy())
                .expect("all rustc PanicStrategy variants should be translated"),
            target_pointer_size: target_data.pointer_size().bytes(),
            is_little_endian: matches!(target_data.endian, rustc_abi::Endian::Little),
            c_enum_smallest_repr_ty,
            primitive_alignments,
        };
        self.translated.target_information.insert(triple, info);
    }
}

// Id and item reference registration.
impl<'tcx, 'ctx> ItemTransCtx<'tcx, 'ctx> {
    pub(crate) fn make_dep_source(&self, span: Span) -> Option<DepSource> {
        Some(DepSource {
            src_id: self.item_id.as_item()?,
            span: self.item_src.def_id().is_local().then_some(span),
        })
    }

    /// Register this item source and enqueue it for translation.
    pub(crate) fn register_and_enqueue<T: TryFrom<ItemId>>(
        &mut self,
        span: Span,
        item_src: TransItemSource<'tcx>,
    ) -> T {
        let dep_src = self.make_dep_source(span);
        self.t_ctx
            .register_and_enqueue(&dep_src, item_src)
            .expect_item()
    }

    pub(crate) fn register_no_enqueue<T: TryFrom<ItemId>>(
        &mut self,
        span: Span,
        src: &TransItemSource<'tcx>,
    ) -> T {
        let dep_src = self.make_dep_source(span);
        self.t_ctx.register_no_enqueue(&dep_src, src).expect_item()
    }

    /// Register this item and maybe enqueue it for translation.
    pub(crate) fn register_item_maybe_enqueue<T: TryFrom<ItemId>>(
        &mut self,
        span: Span,
        enqueue: bool,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
    ) -> T {
        let mono = self.should_monomorphize_item(item, kind);
        let item = if mono && item.has_param {
            item.erase(self.hax_state_with_id())
        } else {
            item.clone()
        };
        let item_src = TransItemSource::from_item(&item, kind, mono);
        if enqueue {
            self.register_and_enqueue(span, item_src)
        } else {
            self.register_no_enqueue(span, &item_src)
        }
    }

    /// Register this item and enqueue it for translation.
    pub(crate) fn register_item<T: TryFrom<ItemId>>(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
    ) -> T {
        self.register_item_maybe_enqueue(span, true, item, kind)
    }

    /// Register this item without enqueueing it for translation.
    #[expect(dead_code)]
    pub(crate) fn register_item_no_enqueue<T: TryFrom<ItemId>>(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
    ) -> T {
        self.register_item_maybe_enqueue(span, false, item, kind)
    }

    /// Register this item and maybe enqueue it for translation.
    pub(crate) fn translate_item_maybe_enqueue<T: TryFrom<DeclRef<ItemId>>>(
        &mut self,
        span: Span,
        hax_item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
        enqueue: bool,
    ) -> Result<T, Error> {
        let hax_item = if kind.is_derived_item()
            || matches!(hax_item.def_id.base, hax::DefIdBase::DerivedItem(..))
        {
            // If the original item is an associated item we should ignore that and refer to it
            // like a top-level item.
            &hax_item.re_resolve(self.hax_state_with_id(), hax::AssocItemResolution::None)
        } else {
            hax_item
        };

        if hax_item.may_be_further_specialized {
            register_error!(
                self,
                span,
                "`{:?}` may be overridden by a more specialized impl depending on how generics are \
                instantiated; translating it as is",
                hax_item.def_id
            );
        }

        let id: ItemId = self.register_item_maybe_enqueue(span, enqueue, hax_item, kind);
        // In mono mode, we keep trait decls generic.
        let mut generics = if self.should_monomorphize_item(hax_item, kind)
            && !matches!(kind, TransItemSourceKind::TraitDecl)
        {
            GenericArgs::empty()
        } else {
            self.translate_generic_args(span, hax_item)?
        };

        // Recover regions that rustc normally erases.
        let regions = self.recover_extra_early_regions(span, hax_item)?;
        generics.regions.extend(regions);

        // Add regions to make sure the item args match the params we set up in
        // `translate_item_generics`.
        if matches!(
            hax_item.def_id.derived_base().kind,
            hax::DefKind::Fn
                | hax::DefKind::FnPtr
                | hax::DefKind::AssocFn
                | hax::DefKind::Closure
                | hax::DefKind::Ctor(..)
        ) {
            let def = self.hax_def(hax_item)?;
            if let Some(param_env) = def.param_env()
                && let Some(late_bound) = &param_env.late_bound
                && (!matches!(def.kind(), hax::FullDefKind::Closure(_))
                    || kind.has_closure_late_params(&hax_item.def_id))
            {
                generics.regions.extend(
                    late_bound
                        .binder
                        .bound_vars
                        .iter()
                        .map(|_| self.translate_erased_region()),
                );
            }
            // If we're in the process of translating this same item (possibly with a
            // different `TransItemSourceKind`), we can reuse the generics they have in
            // common.
            if self.item_src.def_id().derived_base() == hax_item.def_id.derived_base() {
                let depth = self.binding_levels.depth();
                for (a, b) in generics.regions.iter_mut().zip(
                    self.outermost_binder()
                        .params
                        .identity_args_at_depth(depth)
                        .regions,
                ) {
                    *a = b;
                }
            }
        }
        if kind.has_self_borrow_region(&hax_item.def_id) {
            generics = generics.concat(&self.self_borrow_generic_args());
        }

        let trait_ref = hax_item
            .in_trait
            .as_ref()
            .map(|trait_proof| self.translate_trait_proof(span, trait_proof))
            .transpose()?
            .map(PolyTraitRef::erase);

        let item = DeclRef {
            id,
            generics: Box::new(generics),
            trait_ref,
        };
        Ok(item.try_into().ok().unwrap())
    }

    /// Register this item and enqueue it for translation.
    ///
    /// Note: for `FnPtr`s use `translate_fn_ptr` instead, as this handles late-bound variables
    /// correctly. For `TypeDeclRef`s use `translate_type_decl_ref` instead, as this correctly
    /// recognizes built-in ADTs.
    pub(crate) fn translate_item<T: TryFrom<DeclRef<ItemId>>>(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
    ) -> Result<T, Error> {
        self.translate_item_maybe_enqueue(span, item, kind, true)
    }

    /// Translate a type def id
    pub(crate) fn translate_type_decl_ref(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
    ) -> Result<TypeDeclRef, Error> {
        self.translate_type_decl_ref_maybe_enqueue(span, item, TransItemSourceKind::Type, true)
    }

    /// Register a type item and maybe enqueue it for translation. Use this to
    /// obtain a `TypeDeclRef`, don't construct one manually.
    pub(crate) fn translate_type_decl_ref_maybe_enqueue(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
        enqueue: bool,
    ) -> Result<TypeDeclRef, Error> {
        let builtin = match kind {
            TransItemSourceKind::Type => self.recognize_builtin_adt(item),
            _ => None,
        };
        if builtin == Some(BuiltinAdt::Tuple) && self.t_ctx.options.no_gen_tuple_structs {
            // The declaration has no clauses, so we drop the `Sized` proofs of the fields.
            let generics = self.translate_generic_args_without_trait_refs(span, item)?;
            return Ok(TypeDeclRef {
                id: TypeDeclId::UNIT,
                generics: Box::new(generics),
                builtin,
            });
        }
        let item_ref: DeclRef<ItemId> =
            self.translate_item_maybe_enqueue(span, item, kind, enqueue)?;
        assert!(item_ref.trait_ref.is_none());
        Ok(TypeDeclRef {
            id: item_ref.id.try_into().unwrap(),
            generics: item_ref.generics,
            builtin,
        })
    }

    /// In mono mode, we need to resolve all method calls directly to the implemented method;
    /// generated methods don't have their own DefId however, so normal trait resolution will
    /// not resolve them. We do this resolution here instead.
    // FIXME: resolve virtual methods in hax
    fn try_resolve_generated_method_ref(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
    ) -> Result<Option<RegionBinder<FnPtr>>, Error> {
        if self.monomorphize()
            && let Some(in_trait) = &item.in_trait
            && let Some((_, method_item)) = self.recognize_generated_impl_proof(in_trait)
            && let def = self.hax_def(item)?
            && let hax::FullDefKind::AssocFn(f) = def.kind()
            && !f.associated_item().has_value
        {
            let fn_ref: FunDeclRef =
                self.translate_item(span, &method_item, TransItemSourceKind::Fun)?;
            let late_bound = f.param_env().late_bound.as_ref().unwrap();
            self.translate_region_binder(span, &late_bound.binder, |ctx, _| {
                let mut generics = fn_ref.generics.move_under_binder();
                // The method's late-bound regions are the last regions of the generated method.
                generics.set_trailing_regions_to_identity(&ctx.innermost_binder().params);
                Ok(FnPtr::new(FnPtrKind::Fun(fn_ref.id), generics))
            })
            .map(Some)
        } else {
            Ok(None)
        }
    }

    /// Translate a reference to a trait method declaration without registering the declaration as
    /// a `FunDecl`. `TraitDecl.methods` contains the declaration signature and metadata; only
    /// default implementations give rise to a real function item.
    fn translate_method_decl_fn_ptr(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
    ) -> Result<Option<RegionBinder<FnPtr>>, Error> {
        let Some(in_trait) = &item.in_trait else {
            return Ok(None);
        };
        let def = self.hax_def(item)?;
        let hax::FullDefKind::AssocFn(f) = def.kind() else {
            return Ok(None);
        };
        if !matches!(
            &f.associated_item().container,
            hax::AssocItemContainer::TraitContainer { .. }
        ) {
            return Ok(None);
        }

        let trait_ref = self.translate_trait_proof(span, in_trait)?.erase();
        let generics = self.translate_generic_args(span, item)?;
        let late_bound = f.param_env().late_bound.as_ref().unwrap();
        self.translate_region_binder(span, &late_bound.binder, |ctx, _| {
            let method_id = ctx.translate_trait_method_id(trait_ref.trait_id(), &item.def_id)?;
            let fn_kind = FnPtrKind::Trait(trait_ref.move_under_binder(), method_id);
            let generics = generics.move_under_binder();
            let generics = generics.concat(&ctx.innermost_binder().params.identity_args());
            Ok(FnPtr::new(fn_kind, generics))
        })
        .map(Some)
    }

    /// Translate a function reference, assuming that the late-bound regions are in scope. Prefer
    /// the `translate_bound_fn_ptr*` methods whenever sensible.
    #[tracing::instrument(skip(self, span))]
    pub(crate) fn translate_unbound_fn_ptr_maybe_enqueue(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
        enqueue: bool,
    ) -> Result<FnPtr, Error> {
        let fun_item: DeclRef<ItemId> =
            self.translate_item_maybe_enqueue(span, item, kind, enqueue)?;
        let fun_item: DeclRef<FunDeclId> = fun_item.try_convert_id().unwrap();
        let fun_id = match fun_item.trait_ref {
            // Direct function call
            None => FnPtrKind::Fun(fun_item.id),
            // Trait method
            Some(trait_ref) => {
                let trait_decl_id = trait_ref.trait_id();
                let method_id = self.translate_trait_method_id(trait_decl_id, &item.def_id)?;
                FnPtrKind::Trait(trait_ref, method_id)
            }
        };
        let mut generics = fun_item.generics;
        // The last n regions are the late-bound ones and were provided as erased regions by
        // `translate_item`.
        generics.set_trailing_regions_to_identity(&self.innermost_binder().params);
        Ok(FnPtr::new(fun_id, generics))
    }

    #[tracing::instrument(skip(self, span))]
    pub(crate) fn translate_bound_fn_ptr_maybe_enqueue(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
        enqueue: bool,
    ) -> Result<RegionBinder<FnPtr>, Error> {
        if let Some(fn_ptr) = self.try_resolve_generated_method_ref(span, item)? {
            return Ok(fn_ptr);
        }
        if let Some(fn_ptr) = self.translate_method_decl_fn_ptr(span, item)? {
            return Ok(fn_ptr);
        }

        let def = self.hax_def(item)?;
        // The late-bound lifetimes of closures are treated separately.
        let late_bound = if let Some(param_env) = def.param_env()
            && let Some(late_bound) = &param_env.late_bound
            && !matches!(def.kind(), hax::FullDefKind::Closure(_))
        {
            &late_bound.binder
        } else {
            &hax::Binder::empty()
        };
        self.translate_region_binder(span, late_bound, |ctx, _| {
            ctx.translate_unbound_fn_ptr_maybe_enqueue(span, item, kind, enqueue)
        })
    }

    /// Translate a reference to a function or trait method.
    #[tracing::instrument(skip(self, span))]
    pub(crate) fn translate_bound_fn_ptr(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
    ) -> Result<RegionBinder<FnPtr>, Error> {
        self.translate_bound_fn_ptr_maybe_enqueue(span, item, kind, true)
    }

    pub(crate) fn translate_bound_fn_ptr_no_enqueue(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
    ) -> Result<RegionBinder<FnPtr>, Error> {
        self.translate_bound_fn_ptr_maybe_enqueue(span, item, kind, false)
    }

    /// Translate a reference to a function or trait method, erasing or inferring its late-bound
    /// lifetimes.
    pub(crate) fn translate_fn_ptr(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransItemSourceKind,
    ) -> Result<FnPtr, Error> {
        let fn_ptr = self.translate_bound_fn_ptr(span, item, kind)?;
        let fn_ptr = self.erase_region_binder(fn_ptr);
        Ok(fn_ptr)
    }

    pub(crate) fn translate_global_decl_ref(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
    ) -> Result<GlobalDeclRef, Error> {
        self.translate_item(span, item, TransItemSourceKind::Global)
    }

    pub(crate) fn translate_trait_decl_ref(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
    ) -> Result<TraitDeclRef, Error> {
        self.translate_item(span, item, TransItemSourceKind::TraitDecl)
    }

    pub(crate) fn translate_trait_impl_ref(
        &mut self,
        span: Span,
        item: &hax::ItemRef<'tcx>,
        kind: TransImplSource,
    ) -> Result<TraitImplRef, Error> {
        self.translate_item(span, item, TransItemSourceKind::TraitImpl(kind))
    }
}

#[tracing::instrument(skip(tcx, error_ctx))]
pub fn translate<'tcx>(
    tcx: TyCtxt<'tcx>,
    cli_options: &CliOpts,
    mut error_ctx: ErrorCtx,
    sysroot: PathBuf,
) -> Result<TransformCtx, Error> {
    let translate_options = TranslateOptions::new(&mut error_ctx, cli_options);

    let traits_to_remove: HashSet<rustc_hir::def_id::DefId> = {
        let hax_state = hax::state::State::new(
            tcx,
            hax::options::Options::default(),
            hax::options::BoundsOptions::default(),
        );
        translate_options
            .hide_traits
            .iter()
            .flat_map(|pat| super::resolve_path::def_path_def_ids(&hax_state, pat, true).unwrap())
            .collect()
    };
    let hax_state = hax::state::State::new(
        tcx,
        hax::options::Options {
            inline_anon_consts: !translate_options.raw_consts,
            consts: rustc_const_uneval::Config {
                anon_allocs_as_globals: matches!(
                    translate_options.consts,
                    ConstHandling::Values | ConstHandling::Bytes
                ),
            },
            treat_box_as_builtin: translate_options.treat_box_as_builtin,
        },
        hax::options::BoundsOptions {
            add_destruct_bounds: translate_options.add_destruct_bounds,
            remove_traits: traits_to_remove,
        },
    );

    let crate_def_id: hax::DefId = rustc_span::def_id::CRATE_DEF_ID
        .to_def_id()
        .sinto(&hax_state);
    let crate_name = crate_def_id.crate_name(&hax_state).to_string();
    trace!("# Crate: {}", crate_name);

    let mut ctx = TranslateCtx {
        tcx,
        sysroot,
        hax_state,
        options: translate_options,
        errors: RefCell::new(error_ctx),
        translated: TranslatedCrate {
            crate_name,
            preset: cli_options.preset,
            runtime_checks: RuntimeChecks {
                ub_checks: tcx.sess.ub_checks(),
                overflow_checks: tcx.sess.overflow_checks(),
                contract_checks: tcx.sess.contract_checks(),
            },
            ..TranslatedCrate::default()
        },
        method_status: Default::default(),
        assoc_item_id_map: Default::default(),
        id_map: Default::default(),
        reverse_id_map: Default::default(),
        file_to_id: Default::default(),
        items_to_translate: Default::default(),
        processed: Default::default(),
        containment_graph: Default::default(),
        translate_stack: Default::default(),
        cached_spans: Default::default(),
        cached_span_datas: Default::default(),
        cached_file_ids: Default::default(),
        cached_names: Default::default(),
        exported_fns: Default::default(),
        exported_foreign_items: Default::default(),
        lt_mutability_computer: Default::default(),
        monomorphic_layouts: Default::default(),
        intrinsic_def_ids: Default::default(),
    };
    ctx.register_target_info();
    ctx.reserve_unit_decl();
    ctx.register_builtin_functions()?;

    // Start translating from the selected items.
    for start_from in ctx.options.start_from.clone() {
        match start_from {
            StartFrom::Pattern { pattern, strict } => {
                // in multi-crate translation a pattern may not be found in one crate but be in another.
                let strict = strict && !ctx.options.merge_crates;
                if let Ok(def_ids) = ctx.resolve_path(Span::dummy(), &pattern, strict) {
                    for def_id in def_ids {
                        let def_id: hax::DefId = def_id.sinto(&ctx.hax_state);
                        ctx.enqueue_module_item(&def_id, ContainmentNode::Start);
                    }
                }
            }
            StartFrom::Attribute(attr_name) => {
                let attr_path = attr_name
                    .split("::")
                    .map(rustc_span::Symbol::intern)
                    .collect_vec();
                let items = ctx.all_items();
                let mut add_if_attr_matches = |def_id: DefId| {
                    let def_id: hax::DefId = def_id.sinto(&ctx.hax_state);
                    if !matches!(def_id.kind, hax::DefKind::Mod)
                        && def_id.attrs(tcx).iter().any(|a| {
                            matches!(a, rustc_attr_ir::Attribute::Tool { item, .. }
                                if *item.path.segments == *attr_path)
                        })
                    {
                        ctx.enqueue_module_item(&def_id, ContainmentNode::Start);
                    }
                };
                for def_id in items {
                    add_if_attr_matches(def_id)
                }
            }
            StartFrom::Pub => {
                let mut add_if_matches = |ldid: rustc_hir::def_id::LocalDefId| {
                    let def_id: hax::DefId = ldid.to_def_id().sinto(&ctx.hax_state);
                    if !matches!(def_id.kind, hax::DefKind::Mod)
                        && def_id.visibility(tcx) == Some(true)
                    {
                        ctx.enqueue_module_item(&def_id, ContainmentNode::Start);
                    }
                };
                for ldid in tcx.hir_crate_items(()).definitions() {
                    add_if_matches(ldid)
                }
            }
            StartFrom::GlobalCtors => {
                // Translate constructors that run before the program start; this is decided
                // by the linker, which is a bit obscure, so we follow the same logic as Miri. See:
                // https://github.com/rust-lang/miri/blob/ddd2b2fc87565b16fd38e7cab9838295aaca1c40/src/shims/global_ctor.rs
                use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
                use rustc_middle::middle::exported_symbols::ExportedSymbol;
                use rustc_structures::CrateType;
                use rustc_target::spec::BinaryFormat;
                let is_ctor_section = |section: &str| match tcx.sess.target.binary_format {
                    BinaryFormat::Coff => section == ".CRT$XCU",
                    BinaryFormat::MachO => {
                        let mut parts = section.splitn(3, ',');
                        parts.next() == Some("__DATA")
                            && parts.next() == Some("__mod_init_func")
                            && matches!(parts.next(), None | Some("mod_init_funcs"))
                    }
                    BinaryFormat::Elf | BinaryFormat::Wasm => section == ".init_array",
                    _ => false,
                };
                let mut add_if_ctor = |rust_def_id: DefId, used: bool| {
                    if used
                        && let Some(section) = tcx.codegen_fn_attrs(rust_def_id).link_section
                        && is_ctor_section(section.as_str())
                    {
                        let def_id: hax::DefId = rust_def_id.sinto(&ctx.hax_state);
                        ctx.enqueue_module_item(&def_id, ContainmentNode::Start);
                    }
                };
                // For the local crate, we walk all its items and check their `#[used]` flags.
                // We can't do like below because if the crate is a binary its exported symbols
                // don't include its `#[used]` statics.
                for ldid in tcx.hir_crate_items(()).definitions() {
                    if tcx.def_kind(ldid).has_codegen_attrs() && !tcx.is_foreign_item(ldid) {
                        let flags = tcx.codegen_fn_attrs(ldid).flags;
                        let used = flags.intersects(
                            CodegenFnAttrFlags::USED_COMPILER | CodegenFnAttrFlags::USED_LINKER,
                        );
                        add_if_ctor(ldid.to_def_id(), used);
                    }
                }
                // For binary crates, we also look at the exported symbols of the dependencies,
                // because their constructors get linked into the final executable.
                if tcx.crate_types().contains(&CrateType::Executable) {
                    for &cnum in tcx.crates(()) {
                        if tcx.crate_dep_kind(cnum).macros_only() {
                            continue;
                        }
                        for &(symbol, info) in tcx.exported_non_generic_symbols(cnum) {
                            if let ExportedSymbol::NonGeneric(def_id) = symbol
                                && !tcx.is_foreign_item(def_id)
                            {
                                add_if_ctor(def_id, info.used);
                            }
                        }
                    }
                }
            }
        }
    }

    if ctx.options.merge_crates {
        // With multi-crate translation (`--merge-crates`), we need to enqueue the whole
        // crate for translation, regardless of `--start-from`. This is to ensure all reachable
        // local items are translated in one go.
        // Take for example these two crates:
        // crate A: `pub fn foo() {}`
        // crate B: `pub fn bar() { crate_a::foo() }`
        // If we have `--start-from crate_b::bar`:
        // - crate A doesn't translate anything, since no start-from pattern mentions it
        // - crate B translates `bar` as a local fn, but also `foo` as a *foreign* one!
        // We are then stuck with a foreign `foo`, despite crate A being translatable.
        // Translating all items and then pruning them after filtering avoids this.
        let root: hax::DefId = LOCAL_CRATE.as_def_id().sinto(&ctx.hax_state);
        // Enqueue the whole crate for translation, but without marking any more
        // items as "started from" (since only items reachable from the `Start` node
        // are counted as such).
        ctx.enqueue_module_item(&root, ContainmentNode::WholeCrate);
    }

    if ctx.errors.borrow().has_errors() {
        // Don't continue translating if there were errors while parsing options.
        return Err(Error::dummy());
    }

    trace!(
        "Queue after we explored the crate:\n{:?}",
        &ctx.items_to_translate
    );

    // Translate.
    //
    // For as long as the queue of items to translate is not empty, we pop the top item and
    // translate it. If an item refers to non-translated (potentially external) items, we add them
    // to the queue.
    //
    // Note that the order in which we translate the definitions doesn't matter:
    // we never need to lookup a translated definition, and only use the map
    // from Rust ids to translated ids.
    while let Some(item_src) = ctx.items_to_translate.pop_front() {
        if ctx.processed.insert(item_src.clone()) {
            ctx.translate_item(&item_src);
        }
    }

    // Save all the monomorphic layouts we encountered during translation.
    let target = ctx.get_target_triple();
    for (tref, layout) in std::mem::take(&mut ctx.monomorphic_layouts) {
        if let Some(decl) = ctx.translated.type_decls.get_mut(tref.id) {
            decl.monomorphic_layouts
                .entry(*tref.generics)
                .or_default()
                .insert(target.clone(), layout);
        }
    }

    // Remove methods not marked as "used". They are never called and we made sure not to translate
    // them. This removes them from the traits and impls.
    ctx.remove_unused_methods();
    ctx.compute_started_from();

    // Return the context, dropping the hax state and rustc `tcx`.
    Ok(TransformCtx {
        options: ctx.options,
        translated: ctx.translated,
        errors: ctx.errors,
    })
}
