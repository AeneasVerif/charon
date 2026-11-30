//! This module contains the type definition for `DefId` and the types
//! `DefId` depends on.
//!
//! This is purposely a very small isolated module:
//! `hax-engine-names-extract` uses those types, but we don't want
//! `hax-engine-names-extract` to have a build dependency on the whole
//! frontend, that double the build times for the Rust part of hax.

use crate::hax::AdtInto;
use crate::hax::prelude::*;
use charon_lib::ast::HashConsed;

use itertools::Itertools;
pub use rustc_middle::mir::Promoted as PromotedId;
pub use rustc_middle::mir::interpret::AllocId as RAllocId;
use rustc_middle::ty::CallerBoundsIterator;
use rustc_span::DUMMY_SP;
use rustc_trait_elaboration::{AssocItemResolution, PredicateSearcher, param_env_from_clauses};
use {rustc_hir as hir, rustc_hir::def_id::DefId as RDefId, rustc_middle::ty};

sinto_reexport!(hir::Safety);
sinto_reexport!(hir::Mutability);
sinto_reexport!(hir::def::CtorKind);
sinto_reexport!(hir::def::MacroKinds);
sinto_reexport!(hir::def::CtorOf);
sinto_reexport!(rustc_span::symbol::Symbol);
sinto_reexport!(rustc_span::symbol::ByteSymbol);

/// Reflects [`rustc_hir::def::DefKind`]
#[derive(AdtInto)]
#[args(<S>, from: rustc_hir::def::DefKind, state: S as tcx)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DefKind {
    Mod,
    Struct,
    Union,
    Enum,
    Variant,
    Trait,
    TyAlias,
    ForeignTy,
    TraitAlias,
    AssocTy,
    TyParam,
    Fn,
    #[disable_mapping]
    FnPtr,
    Const,
    ConstParam,
    Static {
        safety: Safety,
        mutability: Mutability,
        nested: bool,
    },
    Ctor(CtorOf, CtorKind),
    AssocFn,
    AssocConst,
    Macro(MacroKinds),
    ExternCrate,
    Use,
    ForeignMod,
    AnonConst,
    #[disable_mapping]
    /// Added by hax: promoted constants don't have def_ids in rustc but they do in hax.
    PromotedConst,
    OpaqueTy,
    Field,
    LifetimeParam,
    GlobalAsm,
    Impl {
        of_trait: bool,
    },
    Closure,
    SyntheticCoroutineBody,
    TestBinderConstraints,
}

/// The crate name under which synthetic items are exported under.
const SYNTHETIC_CRATE_NAME: &str = "<synthetic>";

/// Reflects [`rustc_hir::def_id::DefId`], augmented to also give ids to promoted constants (which
/// have their own ad-hoc numbering scheme in rustc for now).
#[derive(Clone, PartialEq, Eq)]
pub struct DefId {
    pub(crate) contents: HashConsed<DefIdContents>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DefIdContents {
    pub base: DefIdBase,
    /// The kind of definition this `DefId` points to.
    pub kind: crate::hax::DefKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DefIdBase {
    Real(RDefId),
    Promoted(RDefId, PromotedId),
    /// This represents the context made of the trait impl generics plus the associated item
    /// generics declared in the trait. We use that context to trait solve the mapping from
    /// declared method generics to implemented method generics.
    ImplAssocItem(VirtualImplAssocItem),
    /// A fictitious item, used to make monomorphization and other shenanigans easier for builtin
    /// types.
    Synthetic(SyntheticItem),
    /// A global standing for an anonymous const-eval allocation (e.g. the `[42]` in `&[42]`), so
    /// that pointers to the same memory stay aliased.
    Alloc(RAllocId),
    /// A built-in trait impl that rustc doesn't give a `DefId` to.
    VirtualImpl(VirtualImplId),
    /// The method of a [`DefIdBase::VirtualImpl`].
    VirtualAssocFn(VirtualImplId),
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct VirtualImplAssocItem {
    /// The trait impl.
    pub trait_impl_id: RDefId,
    /// The item declaration.
    pub item_decl_id: RDefId,
    /// The item implementation.
    pub item_impl_id: RDefId,
}

impl VirtualImplAssocItem {
    pub fn new(trait_impl_id: RDefId, item_decl_id: RDefId, item_impl_id: RDefId) -> Self {
        Self {
            trait_impl_id,
            item_decl_id,
            item_impl_id,
        }
    }

    /// Arguments just for the item itself (works for both decl and impl), valid in the virtual
    /// item context.
    fn own_args<'tcx>(&self, s: &impl BaseState<'tcx>) -> Vec<ty::GenericArg<'tcx>> {
        let tcx = s.base().tcx;
        DefId::make_assoc_item_impl(s, *self)
            .generics_of(s)
            .own_params
            .iter()
            .map(|param| tcx.mk_param_from_def(param))
            .collect()
    }

    /// Construct generic args for the item declaration, valid in the virtual item context.
    pub fn args_for_item_decl<'tcx>(
        &self,
        s: &impl BaseState<'tcx>,
        trait_args: ty::GenericArgs<'tcx>,
    ) -> ty::GenericArgs<'tcx> {
        let tcx = s.base().tcx;
        tcx.mk_args_from_iter(trait_args.iter().chain(self.own_args(s)))
    }

    /// Construct generic args for the item implementation, valid in the virtual item context.
    pub fn args_for_item_impl<'tcx>(
        &self,
        s: &impl BaseState<'tcx>,
        impl_args: ty::GenericArgs<'tcx>,
    ) -> ty::GenericArgs<'tcx> {
        let tcx = s.base().tcx;
        tcx.mk_args_from_iter(impl_args.iter().chain(self.own_args(s)))
    }

    /// Construct generic args for the item declaration, valid in the virtual item context.
    pub fn identity_args_for_item_decl<'tcx>(
        &self,
        s: &impl BaseState<'tcx>,
    ) -> ty::GenericArgs<'tcx> {
        let tcx = s.base().tcx;
        let impl_trait_ref = tcx
            .impl_trait_ref(self.trait_impl_id)
            .instantiate_identity()
            .skip_normalization();
        self.args_for_item_decl(s, impl_trait_ref.args)
    }
}

impl DefIdContents {
    pub fn make_def_id<'tcx, S: BaseState<'tcx>>(self, _s: &S) -> DefId {
        let contents = HashConsed::new(self);
        DefId { contents }
    }
}

impl rustc_trait_elaboration::ItemId for DefId {
    type State<'tcx> = StateWithBase<'tcx>;

    fn from_rust_def_id<'tcx>(s: &Self::State<'tcx>, def_id: RDefId) -> Self {
        def_id.sinto(s)
    }

    fn generics_of<'tcx>(&self, s: &Self::State<'tcx>) -> &'tcx ty::Generics {
        DefId::generics_of(self, s)
    }

    fn param_env<'tcx>(&self, s: &Self::State<'tcx>) -> ty::ParamEnv<'tcx> {
        DefId::param_env(self, s)
    }

    fn predicates_defined_on<'tcx>(
        &self,
        s: &Self::State<'tcx>,
        direction: PredicateDirection,
    ) -> ItemPredicates<'tcx, Self> {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) => ItemPredicates::defined_on(tcx, s, def_id, direction),
            DefIdBase::ImplAssocItem(id) => {
                let item_args = id.identity_args_for_item_decl(s);
                ItemPredicates::defined_on(tcx, s, id.item_decl_id, direction)
                    .instantiate(tcx, item_args)
            }
            DefIdBase::Synthetic(synthetic) => {
                synthetic.predicates_defined_on(s, self.clone(), direction)
            }
            DefIdBase::Promoted(..)
            | DefIdBase::Alloc(..)
            | DefIdBase::VirtualImpl(..)
            | DefIdBase::VirtualAssocFn(..) => ItemPredicates::new_unmapped(DUMMY_SP, []),
        }
    }

    fn self_pred<'tcx>(&self, s: &Self::State<'tcx>) -> Option<ty::PolyTraitRef<'tcx>> {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) => def_id.self_pred(&tcx),
            _ => None,
        }
    }

    fn as_identity_assoc_ty<'tcx>(&self, s: &Self::State<'tcx>) -> Option<ty::Ty<'tcx>> {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) => def_id.as_identity_assoc_ty(&tcx),
            _ => None,
        }
    }

    fn typeck_parent<'tcx>(&self, s: &Self::State<'tcx>) -> Option<Self> {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) => def_id.typeck_parent(&tcx).map(|def_id| def_id.sinto(s)),
            DefIdBase::Promoted(def_id, ..) => Some(tcx.typeck_root_def_id(def_id).sinto(s)),
            DefIdBase::ImplAssocItem(..)
            | DefIdBase::Synthetic(..)
            | DefIdBase::Alloc(..)
            | DefIdBase::VirtualImpl(..)
            | DefIdBase::VirtualAssocFn(..) => None,
        }
    }

    fn parent_of_assoc<'tcx>(&self, s: &Self::State<'tcx>) -> Option<Self> {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) => def_id.parent_of_assoc(&tcx).map(|def_id| def_id.sinto(s)),
            DefIdBase::ImplAssocItem(id) => Some(id.trait_impl_id.sinto(s)),
            DefIdBase::VirtualAssocFn(ref id) => Some(id.impl_def_id(s)),
            _ => None,
        }
    }

    fn parent_for_clauses<'tcx>(&self, s: &Self::State<'tcx>) -> Option<Self> {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) => def_id
                .parent_for_clauses(&tcx)
                .map(|def_id| def_id.sinto(s)),
            DefIdBase::ImplAssocItem(id) => Some(id.trait_impl_id.sinto(s)),
            DefIdBase::Promoted(def_id, _) => Some(def_id.sinto(s)),
            DefIdBase::VirtualImpl(ref id) => Some(id.self_item.clone()),
            DefIdBase::VirtualAssocFn(ref id) => Some(id.impl_def_id(s)),
            DefIdBase::Synthetic(..) | DefIdBase::Alloc(..) => None,
        }
    }

    fn takes_explicit_self_clause<'tcx>(&self, s: &Self::State<'tcx>) -> bool {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => {
                def_id.takes_explicit_self_clause(&tcx)
            }
            DefIdBase::ImplAssocItem(id) => id.item_decl_id.takes_explicit_self_clause(&tcx),
            DefIdBase::Synthetic(..)
            | DefIdBase::Alloc(..)
            | DefIdBase::VirtualImpl(..)
            | DefIdBase::VirtualAssocFn(..) => false,
        }
    }

    fn find_in_impl<'tcx>(
        &self,
        s: &Self::State<'tcx>,
        typing_env: ty::TypingEnv<'tcx>,
        trait_impl: &Self,
        impl_generics: ty::GenericArgs<'tcx>,
    ) -> Option<(Self, ty::GenericArgs<'tcx>, bool)> {
        let tcx = s.base().tcx;
        if let DefIdBase::VirtualImpl(id) = &trait_impl.base {
            return matches!(self.kind, DefKind::AssocFn)
                .then(|| (id.method_def_id(s), impl_generics, true));
        }
        let trait_impl = trait_impl.as_real_def_id()?;
        match self.base {
            DefIdBase::Real(def_id) => def_id
                .find_in_impl(&tcx, typing_env, &trait_impl, impl_generics)
                .map(|(item, generics, is_final)| (item.sinto(s), generics, is_final)),
            _ => None,
        }
    }

    fn builtin_impl<'tcx>(
        searcher: &mut PredicateSearcher<'tcx, Self>,
        s: &Self::State<'tcx>,
        tref: ty::TraitRef<'tcx>,
    ) -> Option<rustc_trait_elaboration::ItemRef<'tcx, Self>> {
        let tcx = s.base().tcx;
        // TODO(virtual_impl): only `Fn*` get a hax-side impl for now.
        let vtrait = VirtualTrait::from_lang_item(tcx.as_lang_item(tref.def_id)?)
            .filter(|vtrait| *vtrait != VirtualTrait::Destruct)?;
        let (self_item, self_args) = match *tref.self_ty().kind() {
            ty::Closure(def_id, args) => (def_id.sinto(s), args),
            ty::FnDef(def_id, args) => {
                // Point to the implemented method if this is a trait method.
                let args = tcx.instantiate_bound_regions_with_erased(args);
                let item = searcher.resolve_item_reference(
                    s,
                    def_id.sinto(s),
                    args,
                    AssocItemResolution::ImplItem,
                );
                (item.def_id.clone(), item.generics())
            }
            ty::FnPtr(sig_tys, header) => {
                let (shape, args) = FnPtrShape::extract_shape(tcx, sig_tys.with(header));
                (DefId::make_synthetic(s, SyntheticItem::FnPtr(shape)), args)
            }
            _ => return None,
        };
        let impl_id = VirtualImplId::new(self_item, vtrait).impl_def_id(s);
        Some(searcher.resolve_item_reference(s, impl_id, self_args, AssocItemResolution::None))
    }
}

impl DefId {
    /// The rustc def_id corresponding to this item, if there is one. Promoted constants don't have
    /// a rustc def_id.
    pub fn as_real_def_id(&self) -> Option<RDefId> {
        match self.base {
            DefIdBase::Real(did) => Some(did),
            _ => None,
        }
    }
    /// The rustc def_id of this item. Panics if this is not a real rustc item.
    pub fn real_rust_def_id(&self) -> RDefId {
        self.as_real_def_id().unwrap()
    }
    /// The def_id of this item or its parent if this is a promoted constant.
    pub fn as_real_or_promoted(&self) -> Option<RDefId> {
        match self.base {
            DefIdBase::Real(did) | DefIdBase::Promoted(did, ..) => Some(did),
            _ => None,
        }
    }
    pub fn promoted_id(&self) -> Option<PromotedId> {
        match self.base {
            DefIdBase::Promoted(_, promoted) => Some(promoted),
            _ => None,
        }
    }
    /// Returns the [`SyntheticItem`] encoded by this hax [`DefId`], if any.
    pub fn as_synthetic<'tcx>(&self, _s: &impl BaseState<'tcx>) -> Option<SyntheticItem> {
        match self.base {
            DefIdBase::Synthetic(v) => Some(v),
            _ => None,
        }
    }
    /// The rustc item this one is derived from. For virtual impls and their methods, it's the
    /// `Self` type, otherwise it's this same item.
    pub fn origin(&self) -> &DefId {
        self.as_virtual_impl().map_or(self, |id| &id.self_item)
    }
    /// The item whose late-bound regions this item binds: the item itself for a function or
    /// closure, the self item for a virtual impl or its method.
    pub fn late_bound_owner(&self) -> Option<&DefId> {
        let origin = self.origin();
        matches!(
            origin.kind,
            DefKind::Fn | DefKind::FnPtr | DefKind::AssocFn | DefKind::Closure | DefKind::Ctor(..)
        )
        .then_some(origin)
    }
    /// If this is a virtual impl or its method, returns the corresponding [`VirtualImplId`].
    pub fn as_virtual_impl(&self) -> Option<&VirtualImplId> {
        match &self.base {
            DefIdBase::VirtualImpl(id) | DefIdBase::VirtualAssocFn(id) => Some(id),
            _ => None,
        }
    }

    pub fn is_local(&self) -> bool {
        match self.base {
            DefIdBase::Real(did) | DefIdBase::Promoted(did, ..) => did.is_local(),
            DefIdBase::ImplAssocItem(id) => id.trait_impl_id.is_local(),
            DefIdBase::Synthetic(..) => false,
            DefIdBase::Alloc(..) => true,
            DefIdBase::VirtualImpl(ref id) | DefIdBase::VirtualAssocFn(ref id) => {
                id.self_item.is_local()
            }
        }
    }
    pub fn is_typeck_child<'tcx>(&self, s: &impl BaseState<'tcx>) -> bool {
        match self.base {
            DefIdBase::Real(did) => s.base().tcx.is_typeck_child(did),
            _ => false,
        }
    }

    fn make<'tcx, S: BaseState<'tcx>>(s: &S, def_id: RDefId) -> Self {
        let base = DefIdBase::Real(def_id);
        let tcx = s.base().tcx;
        let contents = DefIdContents {
            base,
            kind: get_def_kind(tcx, def_id).sinto(s),
        };
        contents.make_def_id(s)
    }

    pub fn make_synthetic<'tcx, S: BaseState<'tcx>>(s: &S, synthetic: SyntheticItem) -> Self {
        let kind = match synthetic {
            SyntheticItem::FnPtr(_) => DefKind::FnPtr,
            _ => DefKind::Struct,
        };
        let contents = DefIdContents {
            base: DefIdBase::Synthetic(synthetic),
            kind,
        };
        contents.make_def_id(s)
    }

    /// Construct a hax `DefId` for the nth promoted constant of the current item. That `DefId` has
    /// no corresponding rustc `DefId`.
    pub fn make_promoted_child<'tcx, S: BaseState<'tcx>>(
        &self,
        s: &S,
        promoted_id: PromotedId,
    ) -> Self {
        let contents = DefIdContents {
            base: DefIdBase::Promoted(self.real_rust_def_id(), promoted_id),
            kind: DefKind::PromotedConst,
        };
        contents.make_def_id(s)
    }

    pub fn make_assoc_item_impl<'tcx, S: BaseState<'tcx>>(
        s: &S,
        vitem: VirtualImplAssocItem,
    ) -> Self {
        let tcx = s.base().tcx;
        let contents = DefIdContents {
            base: DefIdBase::ImplAssocItem(vitem),
            kind: get_def_kind(tcx, vitem.item_decl_id).sinto(s),
        };
        contents.make_def_id(s)
    }

    /// The global standing for an anonymous allocation.
    pub fn make_anon_alloc<'tcx, S: BaseState<'tcx>>(s: &S, alloc_id: RAllocId) -> Self {
        let tcx = s.base().tcx;
        s.with_global_cache(|cache| cache.anon_allocs.insert(alloc_id));
        let mutability = GlobalRef::Alloc(alloc_id).mutability(tcx);
        let contents = DefIdContents {
            base: DefIdBase::Alloc(alloc_id),
            kind: DefKind::Static {
                safety: Safety::Safe,
                mutability,
                nested: true,
            },
        };
        contents.make_def_id(s)
    }
}

impl DefId {
    fn crate_name_and_disambig<'tcx>(&self, s: &impl BaseState<'tcx>) -> (Symbol, u32) {
        let tcx = s.base().tcx;
        match &self.base {
            DefIdBase::Real(def_id)
            | DefIdBase::Promoted(def_id, ..)
            | DefIdBase::ImplAssocItem(VirtualImplAssocItem {
                trait_impl_id: def_id,
                ..
            }) => s.with_global_cache(|cache| cache.crate_name(tcx, def_id.krate)),
            DefIdBase::VirtualImpl(id) | DefIdBase::VirtualAssocFn(id) => {
                id.self_item.crate_name_and_disambig(s)
            }
            DefIdBase::Synthetic(..) => (Symbol::intern(SYNTHETIC_CRATE_NAME), 0),
            DefIdBase::Alloc(..) => {
                s.with_global_cache(|cache| cache.crate_name(tcx, rustc_hir::def_id::LOCAL_CRATE))
            }
        }
    }

    pub fn crate_name<'tcx>(&self, s: &impl BaseState<'tcx>) -> Symbol {
        self.crate_name_and_disambig(s).0
    }

    /// Get the span of the definition of this item. This is the span used in diagnostics when
    /// referring to the item.
    pub fn def_span<'tcx>(&self, s: &impl BaseState<'tcx>) -> Span {
        use DefKind::*;
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => {
                if let ForeignMod = &self.kind {
                    // This kind causes `def_span` to panic.
                    rustc_span::DUMMY_SP
                } else if let Some(ldid) = def_id.as_local()
                    && let hir_id = tcx.local_def_id_to_hir_id(ldid)
                    && matches!(tcx.hir_node(hir_id), rustc_hir::Node::Synthetic)
                {
                    // This kind causes `def_span` to panic.
                    rustc_span::DUMMY_SP
                } else {
                    tcx.def_span(def_id)
                }
            }
            DefIdBase::ImplAssocItem(id) => tcx.def_span(id.item_impl_id),
            DefIdBase::Synthetic(..) | DefIdBase::Alloc(..) => rustc_span::DUMMY_SP,
            DefIdBase::VirtualImpl(ref id) | DefIdBase::VirtualAssocFn(ref id) => {
                return id.self_item.def_span(s);
            }
        }
        .sinto(s)
    }

    /// The `PathItem` corresponding to this item.
    pub fn path_item<'tcx>(&self, s: &impl BaseState<'tcx>) -> DisambiguatedDefPathItem {
        match &self.base {
            DefIdBase::Real(def_id) => {
                let tcx = s.base().tcx;
                // Set the def_id so the `CrateRoot` path item can fetch the crate name.
                let s = &s.with_hax_owner(self);
                tcx.def_path(*def_id)
                    .data
                    .last()
                    .map(|x| x.sinto(s))
                    .unwrap_or_else(|| {
                        let (name, disambiguator) = self.crate_name_and_disambig(s);
                        DisambiguatedDefPathItem {
                            disambiguator,
                            data: DefPathItem::CrateRoot { name },
                        }
                    })
            }
            DefIdBase::Promoted(_, id) => DisambiguatedDefPathItem {
                data: DefPathItem::PromotedConst,
                // Reuse the promoted id as disambiguator, like for inline consts.
                disambiguator: id.as_u32(),
            },
            DefIdBase::ImplAssocItem(id) => {
                let s = &s.with_hax_owner(self);
                s.base()
                    .tcx
                    .def_path(id.item_decl_id)
                    .data
                    .last()
                    .map(|x| x.sinto(s))
                    .unwrap()
            }
            DefIdBase::Synthetic(synthetic) => DisambiguatedDefPathItem {
                disambiguator: 0,
                data: DefPathItem::TypeNs(Symbol::intern(&synthetic.name())),
            },
            DefIdBase::Alloc(alloc_id) => DisambiguatedDefPathItem {
                data: DefPathItem::PromotedConst,
                // Number anonymous allocations in the order we encountered them.
                disambiguator: s.with_global_cache(|cache| {
                    cache.anon_allocs.get_index_of(alloc_id).unwrap() as u32
                }),
            },
            DefIdBase::VirtualImpl(_) => DisambiguatedDefPathItem {
                data: DefPathItem::Impl,
                disambiguator: 0,
            },
            DefIdBase::VirtualAssocFn(id) => DisambiguatedDefPathItem {
                data: DefPathItem::ValueNs(Symbol::intern(id.method_name())),
                disambiguator: 0,
            },
        }
    }

    pub fn parent<'tcx>(&self, s: &impl BaseState<'tcx>) -> Option<DefId> {
        match &self.base {
            DefIdBase::Real(def_id) => s.tcx().opt_parent(*def_id),
            DefIdBase::Promoted(def_id, _) => Some(*def_id),
            DefIdBase::ImplAssocItem(id) => Some(id.trait_impl_id),
            DefIdBase::VirtualImpl(id) => return id.self_item.parent(s),
            DefIdBase::VirtualAssocFn(id) => return Some(id.impl_def_id(s)),
            DefIdBase::Synthetic(..) | DefIdBase::Alloc(..) => {
                Some(rustc_span::def_id::CRATE_DEF_ID.to_def_id())
            }
        }
        .sinto(s)
    }
}

impl DefId {
    pub fn can_have_generics<'tcx>(&self, s: &impl BaseState<'tcx>) -> bool {
        match self.base {
            DefIdBase::Real(..) | DefIdBase::ImplAssocItem(..) => can_have_generics(&self.kind),
            DefIdBase::VirtualImpl(..) | DefIdBase::VirtualAssocFn(..) => true,
            DefIdBase::Promoted(def_id, ..) => def_id.sinto(s).can_have_generics(s),
            DefIdBase::Synthetic(synthetic) => synthetic.can_have_generics(s),
            DefIdBase::Alloc(..) => false,
        }
    }

    /// Whether the item has generic parameters, its parents' included.
    pub fn has_generics<'tcx>(&self, s: &impl BaseState<'tcx>) -> bool {
        self.can_have_generics(s) && self.generics_of(s).count() != 0
    }

    pub fn generics_of<'tcx>(&self, s: &impl BaseState<'tcx>) -> &'tcx ty::Generics {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) => tcx.generics_of(def_id),
            DefIdBase::Synthetic(synthetic) => synthetic.generics_of(s),
            DefIdBase::VirtualImpl(ref id) | DefIdBase::VirtualAssocFn(ref id) => {
                // These inherit the generics of their parent (`ItemRef::typing_parent` special cases it).
                let parent_count = id.self_item.generics_of(s).count();
                s.with_item_cache(self, |cache| {
                    *cache.virtual_generics.get_or_insert_with(|| {
                        Box::leak(Box::new(ty::Generics {
                            parent: None,
                            parent_count,
                            own_params: Default::default(),
                            param_def_id_to_index: Default::default(),
                            has_self: false,
                            has_arg_pos_consts: false,
                            has_late_bound_regions: None,
                        }))
                    })
                })
            }
            DefIdBase::Promoted(..) | DefIdBase::Alloc(..) => s.with_item_cache(self, |cache| {
                if let Some(generics) = cache.virtual_generics {
                    return generics;
                }
                let parent = match self.base {
                    DefIdBase::Promoted(def_id, ..) => Some(def_id),
                    _ => None,
                };
                let generics = Box::leak(Box::new(ty::Generics {
                    parent,
                    parent_count: parent.map_or(0, |p| tcx.generics_of(p).count()),
                    own_params: Default::default(),
                    param_def_id_to_index: Default::default(),
                    has_self: false,
                    has_arg_pos_consts: false,
                    has_late_bound_regions: None,
                }));
                cache.virtual_generics = Some(generics);
                generics
            }),
            DefIdBase::ImplAssocItem(id) => s.with_item_cache(self, |cache| {
                if let Some(generics) = cache.virtual_generics {
                    return generics;
                }
                // We build a custom environment here.
                let impl_generics = tcx.generics_of(id.item_impl_id);
                let decl_generics = tcx.generics_of(id.item_decl_id);
                let parent_count = tcx.generics_of(id.trait_impl_id).count();
                let own_params = decl_generics
                    .own_params
                    .iter()
                    .cloned()
                    .enumerate()
                    .map(|(i, mut param)| {
                        param.index = parent_count as u32 + i as u32;
                        param
                    })
                    .collect_vec();
                let param_def_id_to_index = own_params
                    .iter()
                    .map(|param| (param.def_id, param.index))
                    .collect();
                let generics = Box::leak(Box::new(ty::Generics {
                    parent: Some(id.trait_impl_id),
                    parent_count,
                    own_params,
                    param_def_id_to_index,
                    has_self: impl_generics.has_self,
                    has_arg_pos_consts: decl_generics.has_arg_pos_consts,
                    has_late_bound_regions: impl_generics.has_late_bound_regions,
                }));
                cache.virtual_generics = Some(generics);
                generics
            }),
        }
    }

    pub fn identity_args<'tcx>(&self, s: &impl BaseState<'tcx>) -> ty::GenericArgs<'tcx> {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => {
                if self.can_have_generics(s) {
                    identity_args_with_inferred(tcx, def_id)
                } else {
                    ty::GenericArgs::default()
                }
            }
            DefIdBase::Synthetic(synthetic) => synthetic.identity_args(s),
            DefIdBase::Alloc(..) => ty::GenericArgs::default(),
            DefIdBase::VirtualImpl(ref id) | DefIdBase::VirtualAssocFn(ref id) => {
                id.self_item.identity_args(s)
            }
            DefIdBase::ImplAssocItem(_) => panic!(
                "virtual trait impl associated items do not have a \
                sensible `identity_args`. consider `identity_args_for_item_decl`"
            ),
        }
    }

    /// The identity arguments, with any erased lifetimes replaced with placeholders regions.
    pub fn identity_args_with_extra_regions<'tcx>(
        &self,
        s: &impl UnderOwnerState<'tcx>,
    ) -> (ty::GenericArgs<'tcx>, Vec<ty::PlaceholderRegion<'tcx>>) {
        if let Some(id) = self.as_virtual_impl() {
            return id.self_item.identity_args_with_extra_regions(s);
        }
        let args = self.identity_args(s);
        // Only typeck children have erased regions in their identity args.
        if self.is_typeck_child(s) {
            let name = rustc_span::Symbol::intern(&format!("__unerased_region_{self:?}"));
            unerase_lifetimes(s, args, name)
        } else {
            (args, Vec::new())
        }
    }

    pub fn param_env<'tcx>(&self, s: &impl BaseState<'tcx>) -> ty::ParamEnv<'tcx> {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::ImplAssocItem(id) => {
                let item_args = id.identity_args_for_item_decl(s);
                let impl_predicates = tcx
                    .param_env(id.trait_impl_id)
                    .caller_bounds()
                    .all_clauses_interned(tcx)
                    .iter();
                let item_predicates = tcx
                    .clauses_of(id.item_decl_id)
                    .instantiate_own(tcx, item_args)
                    .map(|(predicate, _)| predicate.skip_normalization());
                param_env_from_clauses(tcx, impl_predicates.chain(item_predicates))
            }
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => {
                if self.can_have_generics(s) {
                    tcx.param_env(def_id)
                } else {
                    ty::ParamEnv::empty()
                }
            }
            DefIdBase::Synthetic(synthetic) => synthetic.param_env(s),
            DefIdBase::Alloc(..) => ty::ParamEnv::empty(),
            DefIdBase::VirtualImpl(ref id) | DefIdBase::VirtualAssocFn(ref id) => {
                id.self_item.param_env(s)
            }
        }
    }

    pub fn typing_env<'tcx>(&self, s: &impl BaseState<'tcx>) -> ty::TypingEnv<'tcx> {
        ty::TypingEnv::new(self.param_env(s), ty::TypingMode::PostAnalysis)
    }

    pub fn required_predicates<'tcx, S: BaseState<'tcx>>(
        &self,
        s: &S,
    ) -> ItemPredicates<'tcx, Self> {
        let state = s.base_state();
        ItemPredicates::required(s.base().elab_ctx, &state, self.clone())
    }

    pub fn type_of<'tcx, S: BaseState<'tcx>>(&self, s: &S) -> ty::EarlyBinder<'tcx, ty::Ty<'tcx>> {
        let tcx: ty::TyCtxt<'tcx> = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => tcx.type_of(def_id),
            DefIdBase::Synthetic(synthetic) => synthetic.type_of(s),
            DefIdBase::ImplAssocItem(id) => tcx.type_of(id.item_decl_id),
            DefIdBase::Alloc(alloc_id) => s.with_global_cache(|cache| {
                ty::EarlyBinder::bind(tcx, cache.const_reader_state.ty_or_default(tcx, alloc_id))
            }),
            DefIdBase::VirtualImpl(..) | DefIdBase::VirtualAssocFn(..) => {
                panic!("virtual impls don't have a type")
            }
        }
    }
}

impl DefId {
    /// Gets the visibility (`pub` or not) of the definition. Returns `None` for defs that don't have a
    /// meaningful visibility.
    pub fn visibility<'tcx>(&self, tcx: ty::TyCtxt<'tcx>) -> Option<bool> {
        use DefKind::*;
        if let DefIdBase::VirtualAssocFn(id) = &self.base {
            return id.self_item.visibility(tcx);
        }
        match self.kind {
            AssocConst { .. }
            | AssocFn
            | Const { .. }
            | Enum
            | Field
            | Fn
            | ForeignTy
            | Macro { .. }
            | Mod
            | Static { .. }
            | Struct
            | Trait
            | TraitAlias
            | TyAlias { .. }
            | Union
            | Use
            | Variant => {
                let def_id = self.as_real_def_id()?;
                Some(tcx.visibility(def_id).is_public())
            }
            // These kinds don't have visibility modifiers (which would cause `visibility` to panic).
            AnonConst
            | AssocTy
            | Closure
            | ConstParam
            | Ctor { .. }
            | ExternCrate
            | ForeignMod
            | GlobalAsm
            | Impl { .. }
            | PromotedConst
            | FnPtr
            | LifetimeParam
            | OpaqueTy
            | SyntheticCoroutineBody
            | TestBinderConstraints
            | TyParam => None,
        }
    }

    /// Gets the attributes of the definition.
    pub fn attrs<'tcx>(&self, tcx: ty::TyCtxt<'tcx>) -> &'tcx [rustc_attr_ir::Attribute] {
        use DefKind::*;
        if let DefIdBase::VirtualAssocFn(id) = &self.base {
            return id.self_item.attrs(tcx);
        }
        let Some(def_id) = self.as_real_def_id() else {
            return &[];
        };
        if let Some(ldid) = def_id.as_local() {
            tcx.hir_attrs(tcx.local_def_id_to_hir_id(ldid))
        } else if matches!(
            self.kind,
            TyParam
                | LifetimeParam
                | ForeignMod
                | ExternCrate
                | AnonConst
                | OpaqueTy
                | Static { nested: true, .. }
                | GlobalAsm
                | TestBinderConstraints
        ) {
            // Rustc doesn't store the attributes of these kinds of definitions in crate
            // metadata; asking for them panics.
            &[]
        } else {
            let attrs = tcx.attrs_for_def(def_id);

            // Restore the attributes that aren't encoded in crate metadata.
            let restored = if matches!(self.kind, Fn | AssocFn | Static { .. }) {
                use rustc_attr_ir::AttributeKind::*;
                let codegen_attrs = tcx.codegen_fn_attrs(def_id);
                let span = tcx.def_span(def_id);

                // get the target features attributes
                use rustc_middle::middle::codegen_fn_attrs::TargetFeatureKind;
                let target_features = [
                    (TargetFeatureKind::Enabled, false),
                    (TargetFeatureKind::Forced, true),
                ]
                .into_iter()
                .map(|(kind, was_forced)| TargetFeature {
                    features: codegen_attrs
                        .target_features
                        .iter()
                        .filter(|feature| feature.kind == kind)
                        .map(|feature| (feature.name, span))
                        .collect(),
                    attr_span: span,
                    was_forced,
                })
                .filter(
                    |attr| !matches!(attr, TargetFeature { features, .. } if features.is_empty()),
                );

                // get the allocator attributes
                use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
                let allocator_flags = [
                    (CodegenFnAttrFlags::ALLOCATOR, RustcAllocator),
                    (CodegenFnAttrFlags::DEALLOCATOR, RustcDeallocator),
                    (CodegenFnAttrFlags::REALLOCATOR, RustcReallocator),
                    (CodegenFnAttrFlags::ALLOCATOR_ZEROED, RustcAllocatorZeroed),
                ]
                .into_iter()
                .filter(|(flag, _)| codegen_attrs.flags.contains(*flag))
                .map(|(_, attr)| attr);

                // get the linkage attribute
                let linkage = codegen_attrs
                    .import_linkage
                    .or(codegen_attrs.linkage)
                    .map(|linkage| Linkage(linkage, span));

                allocator_flags
                    .chain(target_features)
                    .chain(linkage)
                    .map(rustc_attr_ir::Attribute::Parsed)
                    .collect_vec()
            } else {
                vec![]
            };

            if restored.is_empty() {
                attrs
            } else {
                tcx.arena
                    .alloc_from_iter(attrs.iter().cloned().chain(restored))
            }
        }
    }
}

impl std::ops::Deref for DefId {
    type Target = DefIdContents;
    fn deref(&self) -> &Self::Target {
        &self.contents
    }
}

impl std::fmt::Debug for DefId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.base {
            DefIdBase::Real(def_id) => write!(f, "{def_id:?}"),
            DefIdBase::Promoted(def_id, promoted) => {
                write!(f, "{def_id:?}::promoted#{}", promoted.as_u32())
            }
            DefIdBase::Synthetic(item) => write!(f, "{}", item.name()),
            DefIdBase::Alloc(alloc_id) => write!(f, "{alloc_id:?}"),
            DefIdBase::ImplAssocItem(id) => {
                write!(f, "{:?}::{:?}", id.trait_impl_id, id.item_decl_id)
            }
            DefIdBase::VirtualImpl(ref id) => {
                write!(f, "{:?}::<impl {:?}>", id.self_item, id.trait_)
            }
            DefIdBase::VirtualAssocFn(ref id) => write!(
                f,
                "{:?}::<impl {:?}>::{}",
                id.self_item,
                id.trait_,
                id.method_name()
            ),
        }
    }
}

impl std::hash::Hash for DefId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.base.hash(state);
    }
}

/// Gets the kind of the definition. Can't use `def_kind` directly because this crashes on the
/// crate root.
pub(crate) fn get_def_kind<'tcx>(tcx: ty::TyCtxt<'tcx>, def_id: RDefId) -> hir::def::DefKind {
    if def_id == rustc_span::def_id::CRATE_DEF_ID.to_def_id() {
        // Horrible hack: without this, `def_kind` crashes on the crate root. Presumably some table
        // isn't properly initialized otherwise.
        let _ = tcx.def_span(def_id);
    };
    tcx.def_kind(def_id)
}

impl<'s, S: BaseState<'s>> SInto<S, DefId> for RDefId {
    fn sinto(&self, s: &S) -> DefId {
        if let Some(def_id) = s.with_global_cache(|cache| cache.def_ids.get(self).cloned()) {
            return def_id;
        }
        let def_id = DefId::make(s, *self);
        s.with_global_cache(|cache| {
            cache.def_ids.insert(*self, def_id.clone());
        });
        def_id
    }
}

impl<S> SInto<S, DefId> for DefId {
    fn sinto(&self, _s: &S) -> DefId {
        self.clone()
    }
}

/// Reflects [`rustc_hir::definitions::DefPathData`]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[derive(AdtInto)]
#[args(<'ctx, S: UnderOwnerState<'ctx>>, from: rustc_hir::definitions::DefPathData, state: S as s)]
pub enum DefPathItem {
    CrateRoot {
        #[value(s.owner().crate_name(s))]
        name: Symbol,
    },
    Impl,
    ForeignMod,
    Use,
    GlobalAsm,
    TypeNs(Symbol),
    ValueNs(Symbol),
    MacroNs(Symbol),
    LifetimeNs(Symbol),
    Closure,
    TestBinderConstraints,
    Ctor,
    AnonConst,
    #[disable_mapping]
    PromotedConst,
    OpaqueTy,
    OpaqueLifetime(Symbol),
    AnonAssocTy(Symbol),
    SyntheticCoroutineBody,
    NestedStatic,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[derive(AdtInto)]
#[args(<'a, S: UnderOwnerState<'a>>, from: rustc_hir::definitions::DisambiguatedDefPathData, state: S as s)]
/// Reflects [`rustc_hir::definitions::DisambiguatedDefPathData`]
pub struct DisambiguatedDefPathItem {
    pub data: DefPathItem,
    pub disambiguator: u32,
}
