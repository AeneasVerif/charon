//! The translation contexts.
use super::translate_crate::RustcItem;
pub use super::translate_crate::TransItemSource;
use super::translate_generics::{BindingLevel, LifetimeMutabilityComputer};
use crate::hax;
use crate::hax::SInto;
use charon_lib::ast::*;
use charon_lib::formatter::{FmtCtx, IntoFormatter};
use charon_lib::ids::IndexVec;
use charon_lib::options::TranslateOptions;
use petgraph::graphmap::DiGraphMap;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::DefId as RDefId;
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::VecDeque;
use std::fmt::Debug;
use std::ops::{Deref, DerefMut};
use std::path::PathBuf;
use std::sync::Arc;
use std::{fmt, mem};

// Re-export to avoid having to fix imports.
pub(crate) use charon_lib::errors::{
    DepSource, ErrorCtx, Level, error_assert, raise_error, register_error,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ItemOrModuleId {
    Item(ItemId),
    /// A module, foreign module, or inherent impl.
    Module(RDefId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ItemOrModuleKind {
    Item(ItemKind),
    /// A module, foreign module, or inherent impl.
    Module,
}

impl ItemOrModuleKind {
    pub fn from_def_kind(kind: &hax::DefKind) -> Option<Self> {
        use hax::DefKind::*;
        Some(match kind {
            Enum | Struct | Union | TyAlias | ForeignTy | AssocTy | Closure | OpaqueTy => {
                Self::Item(ItemKind::Type)
            }
            Fn | AssocFn | Ctor(_, hax::CtorKind::Fn) => Self::Item(ItemKind::Fun),
            Const | Static { .. } | AssocConst | AnonConst | PromotedConst => {
                Self::Item(ItemKind::Global)
            }
            Trait | TraitAlias => Self::Item(ItemKind::TraitDecl),
            Impl { of_trait: true } => Self::Item(ItemKind::TraitImpl),
            Impl { of_trait: false } | Mod | ForeignMod => Self::Module,
            _ => return None,
        })
    }

    pub fn is_fun_decl(&self) -> bool {
        matches!(self, Self::Item(ItemKind::Fun))
    }

    pub fn is_trait_impl(&self) -> bool {
        matches!(self, Self::Item(ItemKind::TraitImpl))
    }
}

// `DiGraphMap` requires ordered nodes. Rustc ids have no stable ordering across compilation
// sessions, but ordering by their indices suffices for this graph within a single translation.
impl Ord for ItemOrModuleId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (self, other) {
            (Self::Item(a), Self::Item(b)) => a.cmp(b),
            (Self::Module(a), Self::Module(b)) => {
                (a.krate.as_u32(), a.index.as_u32()).cmp(&(b.krate.as_u32(), b.index.as_u32()))
            }
            (Self::Item(_), Self::Module(_)) => Ordering::Less,
            (Self::Module(_), Self::Item(_)) => Ordering::Greater,
        }
    }
}

impl PartialOrd for ItemOrModuleId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl ItemOrModuleId {
    pub fn as_item(&self) -> Option<ItemId> {
        match self {
            Self::Item(id) => Some(*id),
            Self::Module(_) => None,
        }
    }

    pub fn expect_item<T: TryFrom<ItemId>>(&self) -> T {
        self.as_item()
            .expect("expected a translated item")
            .try_into()
            .ok()
            .expect("unexpected item kind")
    }
}

/// Nodes in the containment graph used to compute `ItemMeta::started_from`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ContainmentNode {
    Start,
    WholeCrate,
    Item(ItemOrModuleId),
    TraitMethod(TraitDeclId, TraitMethodId),
}

impl From<ItemOrModuleId> for ContainmentNode {
    fn from(id: ItemOrModuleId) -> Self {
        Self::Item(id)
    }
}

impl From<ItemId> for ContainmentNode {
    fn from(id: ItemId) -> Self {
        Self::Item(ItemOrModuleId::Item(id))
    }
}

/// Translation context used while translating the crate data into our representation.
pub struct TranslateCtx<'tcx> {
    /// The Rust compiler type context
    pub tcx: TyCtxt<'tcx>,
    /// Path to the toolchain root.
    pub sysroot: PathBuf,
    /// The Hax context
    pub hax_state: hax::StateWithBase<'tcx>,

    /// The options that control translation.
    pub options: TranslateOptions,
    /// The translated data.
    pub translated: TranslatedCrate,

    /// Record data for each method whether it is ever used (called or implemented) and the
    /// `FunDeclId`s of the implementations. We use this to lazily translate methods, so that we
    /// skip unused default methods of large traits like `Iterator`.
    ///
    /// The complete scheme works as follows: by default we enqueue no methods for translation.
    /// When we find a use of a method, we mark it "used" using `mark_method_as_used`. This
    /// enqueues all known and future impls of this method. We also mark a method as used if we
    /// find an implementation of it in a non-opaque impl, and if the method is a required method.
    pub method_status: IndexMap<TraitDeclId, IndexVec<TraitMethodId, MethodStatus>>,

    /// The map from rustc id to translated id.
    pub id_map: HashMap<TransItemSource<'tcx>, ItemId>,
    /// The reverse map of ids.
    pub reverse_id_map: HashMap<ItemId, TransItemSource<'tcx>>,
    /// Map from rustc id to associated item id
    pub assoc_item_id_map: HashMap<hax::DefId, AssocItemId>,
    /// The reverse filename map.
    pub file_to_id: HashMap<FileName, FileId>,

    /// Context for tracking and reporting errors.
    pub errors: RefCell<ErrorCtx>,
    /// The declarations we came accross and which we haven't translated yet.
    pub items_to_translate: VecDeque<TransItemSource<'tcx>>,
    /// The declaration we've already processed (successfully or not).
    pub processed: HashSet<TransItemSource<'tcx>>,
    /// While translating, record which item is "contained" by another, in the sense that
    /// `--start-from` the parent should make the child be considered started from too. We use this
    /// to compute `ItemMeta.started_from` at the end of translation.
    pub containment_graph: DiGraphMap<ContainmentNode, (), rustc_hash::FxBuildHasher>,
    /// Stack of the translations currently happening. Used to avoid accidental cycles.
    pub translate_stack: Vec<ItemOrModuleId>,
    /// Cache of the translated spans, as translating one is costly.
    pub cached_spans: HashMap<rustc_span::Span, Span>,
    /// Cache of the translated span datas.
    pub cached_span_datas: HashMap<rustc_span::Span, meta::SpanData>,
    /// Cache of file ids per rustc source file, to avoid recomputing file names for every span.
    pub cached_file_ids: HashMap<rustc_span::StableSourceFileId, FileId>,
    /// Cache the names to compute them only once each.
    pub cached_names: HashMap<RustcItem<'tcx>, Name>,
    /// The functions that extern functions can link to, by symbol.
    /// Computed lazily by `exported_fns`.
    pub exported_fns: Option<HashMap<String, ExportedFns<'tcx>>>,
    /// For each foreign crate we've looked at, the set of its items that are nameable from outside
    /// it. Computed lazily by `is_exported`.
    pub exported_foreign_items: HashMap<rustc_span::def_id::CrateNum, HashSet<RDefId>>,
    /// Compute which lifetimes are used in a `&'a mut T`. This is a global fixpoint analysis.
    pub lt_mutability_computer: LifetimeMutabilityComputer,
    /// The layouts of the monomorphic instances of the type declarations, for `--collect-instantiated-layouts`.
    pub monomorphic_layouts: SeqHashMap<TypeDeclRef, Layout>,
    /// The `DefId`s of the intrinsics we resolved by name.
    pub intrinsic_def_ids: HashMap<rustc_span::Symbol, RDefId>,
}

/// The functions exported under a given symbol.
#[derive(Debug, Default, Clone)]
pub enum ExportedFns<'tcx> {
    #[default]
    None,
    Strong(rustc_middle::ty::Instance<'tcx>),
    Weak(Vec<rustc_middle::ty::Instance<'tcx>>),
    AllocatorShim(rustc_middle::ty::Instance<'tcx>),
    /// More than one function was strongly exported under this name; this would be a linker
    /// error so we don't specify them.
    Many,
}

impl<'tcx> ExportedFns<'tcx> {
    pub(crate) fn merge(&mut self, other: ExportedFns<'tcx>) {
        use ExportedFns::*;
        *self = match (std::mem::take(self), other) {
            // this would be a link error
            (Many, _) | (_, Many) | (Strong(_), Strong(_)) => Many,
            // strong takes precedence
            (strong @ Strong(_), _) | (_, strong @ Strong(_)) => strong,
            // the linker could pick any of them, so we keep them all
            (Weak(mut weak), Weak(other)) => {
                weak.extend(other);
                Weak(weak)
            }
            (weak @ Weak(_), None) | (None, weak @ Weak(_)) => weak,
            (None, None) => None,
            // impossible
            (AllocatorShim(_), _) | (_, AllocatorShim(_)) => {
                panic!("allocator shims are added after merging exported functions")
            }
        };
    }
}

/// Tracks whether a method is used (i.e. called or (non-opaquely) implemented).
#[derive(Debug)]
pub enum MethodStatus {
    Unused {
        /// The `FunDeclId`s of the method implementations. Because the method is unused, these
        /// items are not enqueued for translation yet. When marking the method as used we'll
        /// enqueue them.
        implementors: HashSet<FunDeclId>,
    },
    Used,
}

impl Default for MethodStatus {
    fn default() -> Self {
        Self::Unused {
            implementors: Default::default(),
        }
    }
}

/// A translation context for items.
/// Augments the [TranslateCtx] with type-level variables.
pub(crate) struct ItemTransCtx<'tcx, 'ctx> {
    /// The definition we are currently extracting.
    pub item_src: TransItemSource<'tcx>,
    /// The id of the definition we are currently extracting.
    pub item_id: ItemOrModuleId,
    /// The translation context containing the top-level definitions/ids.
    pub t_ctx: &'ctx mut TranslateCtx<'tcx>,
    /// The Hax context with the current `DefId`.
    pub hax_state: hax::StateWithOwner<'tcx>,
    /// Whether to consider a `TraitProofKind::Error` as an error for us. True except inside type
    /// aliases, because rust does not enforce correct trait bounds on type aliases.
    pub error_on_trait_proof_error: bool,

    /// The stack of generic parameter binders for the current context. Each binder introduces an
    /// entry in this stack, with the entry as index `0` being the innermost binder. These
    /// parameters are referenced using [`DeBruijnVar`]; see there for details.
    pub binding_levels: BindingStack<BindingLevel<'tcx>>,
    /// When `Some`, translate any erased lifetime to a fresh `Region::Body` lifetime.
    pub lifetime_freshener: Option<IndexMap<RegionId, ()>>,
    /// With `--collect-instantiated-layouts`, we instantiate all fields of reachable monomorphic types. However
    /// we don't want to also translate these types' layouts, as it could cause cycles (like in
    /// `struct S<T>(Box<S<(T, T)>>)`). So when this flag is set, we stop recursing into monomorphic
    /// layouts, to avoid that.
    pub recording_mono_layouts: bool,
}

/// Translates `T` into `U` using `hax`'s `SInto` trait, catching any hax panics.
pub fn catch_sinto<S, T, U>(
    s: &S,
    err: &mut ErrorCtx,
    krate: &TranslatedCrate,
    span: Span,
    x: &T,
) -> Result<U, Error>
where
    T: Debug + SInto<S, U>,
{
    let unwind_safe_s = std::panic::AssertUnwindSafe(s);
    let unwind_safe_x = std::panic::AssertUnwindSafe(x);
    std::panic::catch_unwind(move || unwind_safe_x.sinto(*unwind_safe_s)).or_else(|_| {
        raise_error!(
            err,
            crate(krate),
            span,
            "Hax panicked when translating `{x:?}`."
        )
    })
}

impl<'tcx> TranslateCtx<'tcx> {
    /// Span an error and register the error.
    pub fn span_err(&self, span: Span, msg: &str, level: Level) -> Error {
        self.errors
            .borrow_mut()
            .span_err(&self.translated, span, msg, level)
    }

    pub fn get_target_triple(&self) -> TargetTriple {
        self.tcx.sess.opts.target_triple.tuple().to_owned()
    }

    /// Translates `T` into `U` using `hax`'s `SInto` trait, catching any hax panics.
    pub fn catch_sinto<S, T, U>(&mut self, s: &S, span: Span, x: &T) -> Result<U, Error>
    where
        T: Debug + SInto<S, U>,
    {
        catch_sinto(s, &mut self.errors.borrow_mut(), &self.translated, span, x)
    }

    /// Return the polymorphic definition for this item. Use with care, prefer `hax_def` whenever
    /// possible.
    ///
    /// Used for computing names, for associated items, and for various checks.
    pub fn poly_hax_def(&mut self, def_id: &hax::DefId) -> Result<Arc<hax::FullDef<'tcx>>, Error> {
        self.hax_def_for_item(&RustcItem::Poly(def_id.clone()))
    }

    /// Return the monomorphic definition for this item. Use with care, prefer `hax_def` whenever
    /// possible.
    ///
    /// Used for computing monomorphic layouts in polymorphic mode.
    pub fn mono_hax_def(
        &mut self,
        item: &hax::ItemRef<'tcx>,
    ) -> Result<Arc<hax::FullDef<'tcx>>, Error> {
        self.hax_def_for_item(&RustcItem::Mono(item.clone()))
    }

    /// Return the definition for this item. This uses the polymorphic or monomorphic definition
    /// depending on user choice.
    pub fn hax_def_for_item(
        &mut self,
        item: &RustcItem<'tcx>,
    ) -> Result<Arc<hax::FullDef<'tcx>>, Error> {
        let def_id = item.def_id();
        if let RustcItem::Mono(item_ref) = item
            && item_ref.has_non_lt_param
        {
            let span = self.def_span(def_id);
            raise_error!(self, span, "Item is not monomorphic: {item:?}")
        }
        // Hax takes care of caching the translation.
        let _guard = charon_lib::timing::scope("hax-full-def");
        let unwind_safe_s = std::panic::AssertUnwindSafe(&self.hax_state);
        std::panic::catch_unwind(move || match item {
            RustcItem::Poly(def_id) => def_id.full_def(*unwind_safe_s),
            RustcItem::Mono(item_ref) => item_ref.instantiated_full_def(*unwind_safe_s),
            RustcItem::MonoTrait(def_id) => def_id.full_def(*unwind_safe_s),
        })
        .or_else(|_| {
            let span = self.def_span(def_id);
            raise_error!(self, span, "Hax panicked when translating `{def_id:?}`.")
        })
    }

    pub(crate) fn with_def_id<F, T>(
        &mut self,
        def_id: &hax::DefId,
        item_id: &ItemOrModuleId,
        f: F,
    ) -> T
    where
        F: FnOnce(&mut Self) -> T,
    {
        let mut errors = self.errors.borrow_mut();
        let current_def_id = mem::replace(&mut errors.def_id, item_id.as_item());
        let current_def_id_is_local = mem::replace(&mut errors.def_id_is_local, def_id.is_local());
        drop(errors); // important: release the refcell "lock"
        let ret = f(self);
        let mut errors = self.errors.borrow_mut();
        errors.def_id = current_def_id;
        errors.def_id_is_local = current_def_id_is_local;
        ret
    }
}

impl<'tcx, 'ctx> ItemTransCtx<'tcx, 'ctx> {
    /// Create a new `ExecContext`.
    pub(crate) fn new(
        item_src: TransItemSource<'tcx>,
        item_id: ItemOrModuleId,
        t_ctx: &'ctx mut TranslateCtx<'tcx>,
    ) -> Self {
        use crate::hax::BaseState;
        let hax_state_with_id = t_ctx.hax_state.clone().with_hax_owner(item_src.def_id());
        ItemTransCtx {
            item_src,
            item_id,
            t_ctx,
            hax_state: hax_state_with_id,
            error_on_trait_proof_error: true,
            binding_levels: Default::default(),
            lifetime_freshener: None,
            recording_mono_layouts: false,
        }
    }

    /// Whether to monomorphize items we encounter.
    pub fn monomorphize(&self) -> bool {
        matches!(
            self.item_src.item,
            RustcItem::Mono(..) | RustcItem::MonoTrait(..)
        )
    }

    /// Whether to translate this particular item monomorphically.
    pub fn should_monomorphize_item(&self, item: &hax::ItemRef) -> bool {
        // Traits and vtables use `MonoTrait` in mono mode. Other items are translated
        // monomorphically when their arguments are concrete, even if the context is poly.
        self.options.monomorphize_with_hax
            && (TransItemSource::is_for_trait(&item.def_id) || !item.has_non_lt_param)
    }

    pub fn span_err(&self, span: Span, msg: &str, level: Level) -> Error {
        self.t_ctx.span_err(span, msg, level)
    }

    pub fn hax_state(&self) -> &hax::StateWithBase<'tcx> {
        &self.t_ctx.hax_state
    }

    pub fn hax_state_with_id(&self) -> &hax::StateWithOwner<'tcx> {
        &self.hax_state
    }

    pub fn catch_sinto<T, U>(&mut self, span: Span, x: &T) -> Result<U, Error>
    where
        T: Debug + SInto<hax::StateWithOwner<'tcx>, U>,
    {
        self.t_ctx.catch_sinto(&self.hax_state, span, x)
    }

    /// Return the definition for this item. This uses the polymorphic or monomorphic definition
    /// depending on user choice. For traits and vtable structs, we always use polymorphic definitions.
    pub fn hax_def(&mut self, item: &hax::ItemRef<'tcx>) -> Result<Arc<hax::FullDef<'tcx>>, Error> {
        let item = if self.monomorphize() && !TransItemSource::is_for_trait(self.item_src.def_id())
        {
            RustcItem::Mono(item.clone())
        } else {
            RustcItem::Poly(item.def_id.clone())
        };
        self.t_ctx.hax_def_for_item(&item)
    }

    pub(crate) fn poly_hax_def(
        &mut self,
        def_id: &hax::DefId,
    ) -> Result<Arc<hax::FullDef<'tcx>>, Error> {
        self.t_ctx.poly_hax_def(def_id)
    }
}

impl<'tcx> Deref for ItemTransCtx<'tcx, '_> {
    type Target = TranslateCtx<'tcx>;
    fn deref(&self) -> &Self::Target {
        self.t_ctx
    }
}
impl<'tcx> DerefMut for ItemTransCtx<'tcx, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.t_ctx
    }
}

impl<'a> IntoFormatter for &'a TranslateCtx<'_> {
    type C = FmtCtx<'a>;
    fn into_fmt(self) -> Self::C {
        self.translated.into_fmt()
    }
}

impl<'a> IntoFormatter for &'a ItemTransCtx<'_, '_> {
    type C = FmtCtx<'a>;
    fn into_fmt(self) -> Self::C {
        FmtCtx {
            generics: self.binding_levels.map_ref(|bl| Cow::Borrowed(&bl.params)),
            ..self.t_ctx.into_fmt()
        }
    }
}

impl<'tcx> fmt::Display for TranslateCtx<'tcx> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.translated.fmt(f)
    }
}
