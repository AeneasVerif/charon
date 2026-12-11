//! This module contains the type definition for `DefId` and the types
//! `DefId` depends on.

use crate::frontend::AdtInto;
use crate::frontend::prelude::*;
use charon_lib::ast::HashConsed;

use itertools::Itertools;
use rustc_hash::FxHashSet as HashSet;
pub use rustc_middle::mir::Promoted as PromotedId;
pub use rustc_middle::mir::interpret::AllocId as RAllocId;
use rustc_middle::ty::CallerBoundsIterator;
use rustc_span::DUMMY_SP;
use rustc_trait_elaboration::{GenericParams, param_env_from_clauses};
use {rustc_hir as hir, rustc_hir::def_id::DefId as RDefId, rustc_middle::ty};

sinto_reexport!(
    hir::Safety,
    hir::Mutability,
    hir::def::CtorKind,
    hir::def::MacroKinds,
    hir::def::CtorOf,
    rustc_span::symbol::Symbol,
    rustc_span::symbol::ByteSymbol
);

/// The kind of an ADT declaration.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum AdtKind {
    Struct,
    Union,
    Enum,
    /// We sometimes pretend arrays are an ADT and generate a `FullDef` for them.
    Array,
    /// We sometimes pretend slices are an ADT and generate a `FullDef` for them.
    Slice,
    /// Tuples, seen as a struct.
    Tuple,
    /// `str`, seen as a transparent wrapper struct around `[u8]`.
    Str,
    /// The struct that represents the vtable for a trait.
    VTable,
}

/// The kind of a parameter.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum ParamKind {
    /// Type parameter: the `T` in `fn foo<T> { ... }`.
    Ty,
    /// Lifetime parameter: the `'a` in `fn foo<'a> { ... }`.
    Lifetime,
    /// Constant generic parameter: `fn foo<const N: usize> { ... }`.
    Const,
}

/// The kind of a constant item.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum ConstKind {
    /// Top-level constant: `const CONST: usize = 42;`.
    TopLevel,
    /// Associated constant in a trait or inherent impl.
    Assoc,
    /// Anonymous constant, e.g. the `1 + 2` in `[u8; 1 + 2]`, or `const { 1 + 2 }`.
    AnonConst,
    /// A promoted constant, e.g. the `1 + 2` in `&(1 + 2)`.
    PromotedConst,
    /// Constructor constant automatically created by a unit struct/variant. Its parent is the
    /// corresponding variant.
    Ctor(CtorOf),
}

/// The kind of a function item.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum FnKind {
    /// Top-level function: `fn foo() -> usize { 42 }`.
    TopLevel,
    /// Associated function in a trait or inherent impl.
    Assoc,
    /// Constructor function automatically created by a tuple struct/variant. Its parent is the
    /// corresponding variant.
    Ctor(CtorOf),
}

/// The kind of a type item.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum TyDefKind {
    /// Top-level type alias: `type Foo = Option<u32>`.
    Alias,
    /// Associated type in a trait or inherent impl.
    Assoc,
    /// Opaque type: `impl Iterator<Item=u32>` in return or type alias position.
    Opaque,
    /// Foreign type declaration, in an `extern` block.
    Foreign,
    /// Fictitious type representing a particular function pointer shape: stands for e.g. `type
    /// Fn2To1<A, B, C> = fn(A, B) -> C`.
    FnPtr,
}

/// Reflects [`rustc_hir::def::DefKind`]
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum DefKind {
    Param(ParamKind),
    Adt(AdtKind),
    AdtVariant,
    AdtField,
    Closure,
    SyntheticCoroutineBody,
    Const(ConstKind),
    Static {
        /// Whether this is an anonymous static generated for a nested allocation.
        nested: bool,
    },
    Fn(FnKind),
    Ty(TyDefKind),
    Trait,
    TraitImpl,
    InherentImpl,
    Mod {
        _extern: bool,
    },
    Macro,
    ExternCrate,
    Use,
    GlobalAsm,
}

impl<S> SInto<S, DefKind> for RDefKind {
    fn sinto(&self, _: &S) -> DefKind {
        match *self {
            RDefKind::Mod => DefKind::Mod { _extern: false },
            RDefKind::ForeignMod => DefKind::Mod { _extern: true },
            RDefKind::Struct => DefKind::Adt(AdtKind::Struct),
            RDefKind::Union => DefKind::Adt(AdtKind::Union),
            RDefKind::Enum => DefKind::Adt(AdtKind::Enum),
            RDefKind::Variant => DefKind::AdtVariant,
            RDefKind::Field => DefKind::AdtField,
            RDefKind::Trait | RDefKind::TraitAlias => DefKind::Trait,
            RDefKind::TyAlias => DefKind::Ty(TyDefKind::Alias),
            RDefKind::ForeignTy => DefKind::Ty(TyDefKind::Foreign),
            RDefKind::AssocTy => DefKind::Ty(TyDefKind::Assoc),
            RDefKind::OpaqueTy => DefKind::Ty(TyDefKind::Opaque),
            RDefKind::TyParam => DefKind::Param(ParamKind::Ty),
            RDefKind::ConstParam => DefKind::Param(ParamKind::Const),
            RDefKind::LifetimeParam => DefKind::Param(ParamKind::Lifetime),
            RDefKind::Fn => DefKind::Fn(FnKind::TopLevel),
            RDefKind::AssocFn => DefKind::Fn(FnKind::Assoc),
            RDefKind::Const => DefKind::Const(ConstKind::TopLevel),
            RDefKind::AssocConst => DefKind::Const(ConstKind::Assoc),
            RDefKind::AnonConst => DefKind::Const(ConstKind::AnonConst),
            RDefKind::Ctor(of, CtorKind::Fn) => DefKind::Fn(FnKind::Ctor(of)),
            RDefKind::Ctor(of, CtorKind::Const) => DefKind::Const(ConstKind::Ctor(of)),
            RDefKind::Static { nested, .. } => DefKind::Static { nested },
            RDefKind::Impl { of_trait: true } => DefKind::TraitImpl,
            RDefKind::Impl { of_trait: false } => DefKind::InherentImpl,
            RDefKind::Closure => DefKind::Closure,
            RDefKind::SyntheticCoroutineBody => DefKind::SyntheticCoroutineBody,
            RDefKind::Macro(_) => DefKind::Macro,
            RDefKind::ExternCrate => DefKind::ExternCrate,
            RDefKind::Use => DefKind::Use,
            RDefKind::GlobalAsm => DefKind::GlobalAsm,
            RDefKind::TestBinderConstraints => unreachable!("unexpected test binder item"),
        }
    }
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
    pub kind: crate::frontend::DefKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DefIdBase {
    Real(RDefId),
    /// An item with the same definition as `DefId`, but interpreted differently. E.g. the
    /// initializer of a global, or the blanket impl of a trait alias.
    DerivedItem(DefId, DerivedItemKind),
    /// A promoted constant coming from the body of `RDefId`.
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
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DerivedItemKind {
    /// The single variant of a struct or union. The `DefId` is that of the struct or union.
    SingleVariant,
    /// A function with no arguments and the body of a constant/static, working as its initializer.
    /// The `DefId` is that of the constant/static.
    Initializer,
    /// A function that holds the fallback body of an intrinsic, for intrinsics that have one. The
    /// `DefId` is that of the intrinsic.
    IntrinsicFallback,
    /// A function that casts a stateless closure to a function pointer. The `DefId` is that of the
    /// closure.
    ClosureAsFnCast,
    /// The blanket impl we generate for a trait alias. The `DefId` is that of the trait alias.
    TraitAliasImpl,
    /// A fictitious `impl<T> Marker for T {}` impl for marker traits like `Send`. This
    /// is used only for vtable generation. The `DefId` is that of the trait.
    MarkerImpl,
    /// The ficticions `drop_glue` method we add to the `Destruct` trait. The `DefId` is that of
    /// the trait.
    DropGlueMethodDef,
    /// An associated item of one of our built-in impls. The base `DefId` is that of the impl, and
    /// the argument `DefId` is that of the item declaration.
    BuiltinAssocItemImpl(DefId),
    /// A fictitious `impl Destruct for Type` whose `drop_glue` method contains the drop glue code
    /// for `Type`: it calls `Drop::drop` for the type and then drops its fields. The `DefId` is
    /// that of the ADT or closure.
    DestructImpl,
    /// An impl of the appropriate `Fn*` trait for a closure, function item or function pointer.
    /// The `DefId` is that of the closure or synthetic `FnPtr` `DefId`.
    FnImpl(ClosureKind),
    /// A built-in impl whose only generated method is a rustc shim.
    ShimImpl(ShimTrait),
    /// The impl of `Coroutine`, `Future`, `Iterator` or `AsyncIterator` for a coroutine.
    /// The `DefId` is that of the coroutine.
    CoroutineImpl,
    /// A struct that defines the vtable for a trait. It has fields for the methods and supertraits
    /// of the trait. The `DefId` is that of the trait.
    VTableDef,
    /// A `static` that contains the vtable value for a specific impl. The `DefId` is that of the
    /// impl.
    VTableImpl,
    /// A standalone function used to store a method in a vtable; given a method with `self:
    /// Ptr<Self>` argument, this takes a `Ptr<dyn Trait>` and casts it to `Ptr<Self>` before
    /// calling the method. The `DefId` is that of the method implementation.
    VTableMethodShim,
    /// A standalone function that stores the drop glue for a vtable. It's a function that takes
    /// `&mut dyn Trait` and casts it to `&mut Self` before calling the drop glue on it. The
    /// `DefId` is that of the impl the vtable is for.
    // FIXME: record `Destruct` as a supertrait instead.
    VTableDropShim,
}

/// A trait whose built-in impls have a single required method, implemented by a rustc shim.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ShimTrait {
    /// The `Clone` impl that rustc provides for closures, tuples, function items and function
    /// pointers. The `DefId` is that of the closure, function, or synthetic `Tuple`/`FnPtr` `DefId`.
    Clone,
    /// The `FnAddr` impl that rustc provides for function items and function pointers. The
    /// `DefId` is that of the function or synthetic `FnPtr` `DefId`.
    FnAddr,
    /// The `FnPtr` impl that rustc provides for function pointers. The `DefId` is the synthetic
    /// `FnPtr` `DefId`.
    FnPtr,
}

impl DerivedItemKind {
    pub fn def_kind(&self) -> DefKind {
        match self {
            DerivedItemKind::SingleVariant => DefKind::AdtVariant,
            DerivedItemKind::Initializer
            | DerivedItemKind::IntrinsicFallback
            | DerivedItemKind::ClosureAsFnCast
            | DerivedItemKind::VTableMethodShim
            | DerivedItemKind::VTableDropShim => DefKind::Fn(FnKind::TopLevel),
            DerivedItemKind::VTableDef => DefKind::Adt(AdtKind::VTable),
            DerivedItemKind::VTableImpl => DefKind::Static { nested: false },
            DerivedItemKind::DropGlueMethodDef => DefKind::Fn(FnKind::Assoc),
            DerivedItemKind::BuiltinAssocItemImpl(decl) => decl.kind,
            DerivedItemKind::TraitAliasImpl
            | DerivedItemKind::MarkerImpl
            | DerivedItemKind::DestructImpl
            | DerivedItemKind::FnImpl(_)
            | DerivedItemKind::ShimImpl(_)
            | DerivedItemKind::CoroutineImpl => DefKind::TraitImpl,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VirtualImplAssocItem {
    /// The trait impl.
    pub trait_impl_id: DefId,
    /// The item declaration.
    pub item_decl_id: DefId,
    /// The item implementation.
    pub item_impl_id: DefId,
}

impl VirtualImplAssocItem {
    pub fn new(trait_impl_id: DefId, item_decl_id: DefId, item_impl_id: DefId) -> Self {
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
        DefId::make_assoc_item_impl(s, self.clone())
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
        let impl_trait_ref = self
            .trait_impl_id
            .impl_trait_ref(s)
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

    fn predicate_owner(&self) -> Self {
        match &self.base {
            DefIdBase::DerivedItem(_, kind)
                if matches!(
                    kind.def_kind(),
                    DefKind::Fn(FnKind::Assoc)
                        | DefKind::Ty(TyDefKind::Assoc)
                        | DefKind::AdtVariant
                ) || matches!(
                    kind,
                    DerivedItemKind::VTableDropShim
                        | DerivedItemKind::TraitAliasImpl
                        | DerivedItemKind::MarkerImpl
                ) =>
            {
                self.clone()
            }
            DefIdBase::DerivedItem(base, _) => base.predicate_owner(),
            _ => self.clone(),
        }
    }

    fn generics_of<'tcx>(&self, s: &Self::State<'tcx>) -> GenericParams<'tcx, Self> {
        DefId::generics_of(self, s)
    }

    fn predicates_defined_on<'tcx>(
        &self,
        s: &Self::State<'tcx>,
        direction: PredicateDirection,
    ) -> ItemPredicates<'tcx, Self> {
        let mut predicates = self.own_predicates_defined_on(s, direction);
        if s.base().elab_ctx.bounds_options().add_destruct_bounds {
            self.add_destruct_bounds(s, direction, &mut predicates);
        }
        predicates
    }

    fn self_pred<'tcx>(&self, s: &Self::State<'tcx>) -> Option<ty::PolyTraitRef<'tcx>> {
        let tcx = s.base().tcx;
        match &self.base {
            DefIdBase::Real(def_id) => def_id.self_pred(&tcx),
            DefIdBase::DerivedItem(_, kind)
                if matches!(
                    kind.def_kind(),
                    DefKind::Fn(FnKind::Assoc)
                        | DefKind::Ty(TyDefKind::Assoc)
                        | DefKind::AdtVariant
                ) || matches!(
                    kind,
                    DerivedItemKind::TraitAliasImpl | DerivedItemKind::MarkerImpl
                ) =>
            {
                None
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.self_pred(s),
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
        match &self.base {
            DefIdBase::Real(def_id) => def_id.typeck_parent(&tcx).map(|def_id| def_id.sinto(s)),
            DefIdBase::DerivedItem(_, kind)
                if matches!(
                    kind.def_kind(),
                    DefKind::Fn(FnKind::Assoc)
                        | DefKind::Ty(TyDefKind::Assoc)
                        | DefKind::AdtVariant
                ) || *kind == DerivedItemKind::VTableDropShim =>
            {
                None
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.typeck_parent(s),
            DefIdBase::Promoted(def_id, ..) => Some(tcx.typeck_root_def_id(*def_id).sinto(s)),
            DefIdBase::ImplAssocItem(..) | DefIdBase::Synthetic(..) | DefIdBase::Alloc(..) => None,
        }
    }

    fn parent_of_assoc<'tcx>(&self, s: &Self::State<'tcx>) -> Option<Self> {
        let tcx = s.base().tcx;
        match &self.base {
            DefIdBase::Real(def_id) => def_id.parent_of_assoc(&tcx).map(|def_id| def_id.sinto(s)),
            DefIdBase::DerivedItem(_, kind)
                if matches!(
                    kind.def_kind(),
                    DefKind::Fn(FnKind::Assoc) | DefKind::Ty(TyDefKind::Assoc)
                ) =>
            {
                self.typing_parent(s)
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.parent_of_assoc(s),
            DefIdBase::ImplAssocItem(id) => Some(id.trait_impl_id.clone()),
            _ => None,
        }
    }

    fn parent_for_clauses<'tcx>(&self, s: &Self::State<'tcx>) -> Option<Self> {
        let tcx = s.base().tcx;
        match &self.base {
            DefIdBase::Real(_)
                if matches!(
                    self.kind,
                    DefKind::Fn(FnKind::Ctor(_))
                        | DefKind::Const(ConstKind::Ctor(_))
                        | DefKind::AdtField
                ) =>
            {
                self.parent(s)
            }
            DefIdBase::Real(def_id) => def_id
                .parent_for_clauses(&tcx)
                .map(|def_id| def_id.sinto(s)),
            DefIdBase::DerivedItem(_, kind)
                if matches!(
                    kind.def_kind(),
                    DefKind::Fn(FnKind::Assoc)
                        | DefKind::Ty(TyDefKind::Assoc)
                        | DefKind::AdtVariant
                ) || *kind == DerivedItemKind::VTableDropShim =>
            {
                self.typing_parent(s)
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.parent_for_clauses(s),
            DefIdBase::ImplAssocItem(id) => Some(id.trait_impl_id.clone()),
            DefIdBase::Promoted(def_id, _) => Some(def_id.sinto(s)),
            DefIdBase::Synthetic(..) | DefIdBase::Alloc(..) => None,
        }
    }

    fn takes_explicit_self_clause<'tcx>(&self, s: &Self::State<'tcx>) -> bool {
        let tcx = s.base().tcx;
        match &self.base {
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => {
                def_id.takes_explicit_self_clause(&tcx)
            }
            DefIdBase::DerivedItem(_, kind)
                if matches!(
                    kind.def_kind(),
                    DefKind::Fn(FnKind::Assoc) | DefKind::Ty(TyDefKind::Assoc)
                ) =>
            {
                true
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.takes_explicit_self_clause(s),
            DefIdBase::ImplAssocItem(id) => id.item_decl_id.takes_explicit_self_clause(s),
            DefIdBase::Synthetic(..) | DefIdBase::Alloc(..) => false,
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
        if let DefIdBase::DerivedItem(_, kind) = &trait_impl.base {
            match (kind, &self.kind) {
                (
                    DerivedItemKind::FnImpl(_)
                    | DerivedItemKind::DestructImpl
                    | DerivedItemKind::MarkerImpl,
                    DefKind::Fn(FnKind::Assoc),
                )
                | (DerivedItemKind::FnImpl(ClosureKind::FnOnce), DefKind::Ty(TyDefKind::Assoc)) => {
                }
                (DerivedItemKind::ShimImpl(shim), DefKind::Fn(FnKind::Assoc))
                    if self.is_lang_item(tcx, shim.method_lang_item()) => {}
                (DerivedItemKind::CoroutineImpl, DefKind::Ty(TyDefKind::Assoc)) => {}
                (DerivedItemKind::CoroutineImpl, DefKind::Fn(FnKind::Assoc))
                    if let Some(kind) =
                        tcx.coroutine_kind(trait_impl.derived_base().real_rust_def_id())
                        && self.is_lang_item(tcx, coroutine_lang_items(kind).1) => {}
                _ => return None,
            };
            let item = trait_impl
                .clone()
                .make_derived(DerivedItemKind::BuiltinAssocItemImpl(self.clone()));
            // These items don't have early params of their own.
            return Some((item, impl_generics, true));
        }
        match self.base {
            DefIdBase::Real(def_id) => {
                let trait_impl = trait_impl.as_real_def_id()?;
                def_id
                    .find_in_impl(&tcx, typing_env, &trait_impl, impl_generics)
                    .map(|(item, generics, is_final)| (item.sinto(s), generics, is_final))
            }
            _ => None,
        }
    }

    fn has_default_value<'tcx>(&self, s: &Self::State<'tcx>) -> bool {
        let tcx = s.base().tcx;
        match self.base {
            DefIdBase::Real(def_id) => def_id.has_default_value(&tcx),
            _ => false,
        }
    }
}

impl DefId {
    /// The predicates defined on this item, without the `Destruct` bounds added by
    /// `add_destruct_bounds`.
    fn own_predicates_defined_on<'tcx>(
        &self,
        s: &StateWithBase<'tcx>,
        direction: PredicateDirection,
    ) -> ItemPredicates<'tcx, Self> {
        let tcx = s.base().tcx;
        match &self.base {
            // We give extra clauses to type aliases so that we can resolve the trait refs they mention.
            DefIdBase::Real(def_id)
                if self.kind == DefKind::Ty(TyDefKind::Alias)
                    && direction == PredicateDirection::Required =>
            {
                let predicates: ItemPredicates<'tcx, Self> =
                    ItemPredicates::defined_on(tcx, s, *def_id, direction);
                ItemPredicates::new(
                    self.clone(),
                    direction,
                    predicates
                        .iter()
                        .map(|pred| (pred.clause, pred.span))
                        .chain(
                            self.extra_ty_alias_clauses(s)
                                .into_iter()
                                .map(|clause| (clause, tcx.def_span(*def_id))),
                        ),
                )
            }
            DefIdBase::Real(def_id) => ItemPredicates::defined_on(tcx, s, *def_id, direction),
            DefIdBase::DerivedItem(base, DerivedItemKind::TraitAliasImpl) => {
                // The blanket impl requires exactly the predicates the alias promises.
                let predicates = if direction == PredicateDirection::Required {
                    base.own_predicates_defined_on(s, PredicateDirection::Implied)
                } else {
                    ItemPredicates::default()
                };
                ItemPredicates::new(
                    self.clone(),
                    direction,
                    predicates.iter().map(|pred| (pred.clause, pred.span)),
                )
            }
            DefIdBase::DerivedItem(_, kind)
                if matches!(
                    kind.def_kind(),
                    DefKind::Fn(FnKind::Assoc)
                        | DefKind::Ty(TyDefKind::Assoc)
                        | DefKind::AdtVariant
                ) || matches!(
                    kind,
                    DerivedItemKind::VTableDropShim | DerivedItemKind::MarkerImpl
                ) =>
            {
                ItemPredicates::new(self.clone(), direction, [])
            }
            DefIdBase::DerivedItem(base, DerivedItemKind::ShimImpl(ShimTrait::Clone))
                if let DefIdBase::Synthetic(SyntheticItem::Tuple(_)) = base.base =>
            {
                // The built-in `Clone` impl of tuples requires the fields to be `Clone`.
                let mut predicates = base
                    .own_predicates_defined_on(s, direction)
                    .iter()
                    .map(|pred| (pred.clause, pred.span))
                    .collect_vec();
                if direction == PredicateDirection::Required {
                    use ty::Upcast;
                    let clone_trait = tcx.lang_items().clone_trait().unwrap();
                    predicates.extend(base.identity_args(s).types().map(|ty| {
                        let ty_is_clone = ty::TraitRef::new(tcx, clone_trait, [ty]);
                        (ty_is_clone.upcast(tcx), DUMMY_SP)
                    }));
                }
                ItemPredicates::new(self.clone(), direction, predicates)
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.own_predicates_defined_on(s, direction),
            DefIdBase::ImplAssocItem(id) => {
                let item_args = id.identity_args_for_item_decl(s);
                id.item_decl_id
                    .own_predicates_defined_on(s, direction)
                    .instantiate(tcx, item_args)
            }
            DefIdBase::Synthetic(synthetic) => {
                synthetic.predicates_defined_on(s, self.clone(), direction)
            }
            DefIdBase::Promoted(..) | DefIdBase::Alloc(..) => {
                ItemPredicates::new_unmapped(DUMMY_SP, [])
            }
        }
    }

    /// Add `T: Destruct` bounds (the `add_destruct_bounds` option) to the predicates of this item.
    fn add_destruct_bounds<'tcx>(
        &self,
        s: &StateWithBase<'tcx>,
        direction: PredicateDirection,
        predicates: &mut ItemPredicates<'tcx, Self>,
    ) {
        use rustc_attr_ir::LangItem;
        use ty::Upcast;
        let tcx = s.base().tcx;
        match direction {
            // Add a `T: Destruct` bound for every generic. For traits we consider these predicates
            // implied instead of required.
            PredicateDirection::Required => {
                if self.self_pred(s).is_none()
                    // Closures and inline consts have fictitious weird type parameters in their
                    // `own_args` that we don't want to add `Destruct` bounds for.
                    && self.typeck_parent(s).is_none()
                    // The builtin `impl<T> Destruct for T` is what proves `T: Destruct` so it can't
                    // require it.
                    && !self.in_builtin_destruct_impl(s)
                {
                    predicates.add_destruct_bounds(tcx, s, self.clone());
                }
            }
            PredicateDirection::Implied => {
                if let Some(pred) = self.self_pred(s) {
                    // Add a `T: Destruct` bound for every generic, unless the current trait is
                    // `Destruct` itself, or a built-in marker trait that we know doesn't need the
                    // bound.
                    if !matches!(
                        tcx.as_lang_item(pred.def_id()),
                        Some(
                            LangItem::Destruct
                                | LangItem::Sized
                                | LangItem::MetaSized
                                | LangItem::PointeeSized
                                | LangItem::DiscriminantKind
                                | LangItem::PointeeTrait
                                | LangItem::Tuple
                        )
                    ) {
                        predicates.add_destruct_bounds(tcx, s, self.clone());
                    }
                } else if let Some(ty) = self.as_identity_assoc_ty(s) {
                    // Add a `Destruct` bound to the associated type itself.
                    let destruct_trait = tcx.lang_items().destruct_trait().unwrap();
                    let tref = ty::Binder::dummy(ty::TraitRef::new(tcx, destruct_trait, [ty]));
                    predicates.add_synthetic_predicates(self.clone(), [tref.upcast(tcx)]);
                }
            }
        }
    }

    pub fn in_builtin_destruct_impl<'tcx>(&self, s: &impl BaseState<'tcx>) -> bool {
        match &self.base {
            DefIdBase::DerivedItem(base, DerivedItemKind::MarkerImpl) => {
                base.is_lang_item(s.base().tcx, rustc_attr_ir::LangItem::Destruct)
            }
            DefIdBase::DerivedItem(base, _) => base.in_builtin_destruct_impl(s),
            _ => false,
        }
    }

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
    /// Returns the [`DerivedItemKind`] of this item, if it is derived.
    pub fn as_derived(&self) -> Option<&DerivedItemKind> {
        match &self.base {
            DefIdBase::DerivedItem(_, kind) => Some(kind),
            _ => None,
        }
    }
    /// Returns the [`SyntheticItem`] encoded by this frontend [`DefId`], if any.
    pub fn as_synthetic<'tcx>(&self, _s: &impl BaseState<'tcx>) -> Option<SyntheticItem> {
        match self.base {
            DefIdBase::Synthetic(v) => Some(v),
            _ => None,
        }
    }

    /// Remove one derived-item layer, if any.
    pub fn peel_derived(&self) -> &Self {
        match &self.base {
            DefIdBase::DerivedItem(base, _) => base,
            _ => self,
        }
    }

    /// Return the (recursive) base item if this item is derived.
    pub fn derived_base(&self) -> &Self {
        match &self.base {
            DefIdBase::DerivedItem(base, _) => base.derived_base(),
            _ => self,
        }
    }

    pub fn is_local(&self) -> bool {
        match &self.base {
            DefIdBase::Real(did) | DefIdBase::Promoted(did, ..) => did.is_local(),
            DefIdBase::DerivedItem(def_id, _) => def_id.is_local(),
            DefIdBase::ImplAssocItem(id) => id.trait_impl_id.is_local(),
            DefIdBase::Synthetic(..) => false,
            DefIdBase::Alloc(..) => true,
        }
    }
    pub fn is_typeck_child<'tcx>(&self, s: &impl BaseState<'tcx>) -> bool {
        match self.base {
            DefIdBase::Real(did) => s.base().tcx.is_typeck_child(did),
            _ => false,
        }
    }
    pub fn is_lang_item(&self, tcx: ty::TyCtxt<'_>, item: rustc_attr_ir::LangItem) -> bool {
        self.as_real_def_id()
            .is_some_and(|id| tcx.is_lang_item(id, item))
    }
    pub fn is_auto_trait(&self, tcx: ty::TyCtxt<'_>) -> bool {
        self.as_real_def_id()
            .is_some_and(|id| tcx.trait_is_auto(id))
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

    /// Construct a derived item based on this one.
    pub fn make_derived(self, kind: DerivedItemKind) -> Self {
        let def_kind = kind.def_kind();
        Self {
            contents: HashConsed::new(DefIdContents {
                base: DefIdBase::DerivedItem(self, kind),
                kind: def_kind,
            }),
        }
    }

    pub fn make_synthetic<'tcx, S: BaseState<'tcx>>(s: &S, synthetic: SyntheticItem) -> Self {
        let kind = match synthetic {
            SyntheticItem::FnPtr(_) => DefKind::Ty(TyDefKind::FnPtr),
            SyntheticItem::Array => DefKind::Adt(AdtKind::Array),
            SyntheticItem::Slice => DefKind::Adt(AdtKind::Slice),
            SyntheticItem::Tuple(_) => DefKind::Adt(AdtKind::Tuple),
            SyntheticItem::Str => DefKind::Adt(AdtKind::Str),
        };
        let contents = DefIdContents {
            base: DefIdBase::Synthetic(synthetic),
            kind,
        };
        contents.make_def_id(s)
    }

    /// Construct a frontend `DefId` for the nth promoted constant of the current item. That `DefId` has
    /// no corresponding rustc `DefId`.
    pub fn make_promoted_child<'tcx, S: BaseState<'tcx>>(
        &self,
        s: &S,
        promoted_id: PromotedId,
    ) -> Self {
        let contents = DefIdContents {
            base: DefIdBase::Promoted(self.real_rust_def_id(), promoted_id),
            kind: DefKind::Const(ConstKind::PromotedConst),
        };
        contents.make_def_id(s)
    }

    pub fn make_assoc_item_impl<'tcx, S: BaseState<'tcx>>(
        s: &S,
        vitem: VirtualImplAssocItem,
    ) -> Self {
        let contents = DefIdContents {
            kind: vitem.item_decl_id.kind,
            base: DefIdBase::ImplAssocItem(vitem),
        };
        contents.make_def_id(s)
    }

    /// The global standing for an anonymous allocation.
    pub fn make_anon_alloc<'tcx, S: BaseState<'tcx>>(s: &S, alloc_id: RAllocId) -> Self {
        s.with_global_cache(|cache| cache.anon_allocs.insert(alloc_id));
        let contents = DefIdContents {
            base: DefIdBase::Alloc(alloc_id),
            kind: DefKind::Static { nested: true },
        };
        contents.make_def_id(s)
    }
}

impl DefId {
    fn crate_name_and_disambig<'tcx>(&self, s: &impl BaseState<'tcx>) -> (Symbol, u32) {
        let tcx = s.base().tcx;
        match &self.base {
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => {
                s.with_global_cache(|cache| cache.crate_name(tcx, def_id.krate))
            }
            DefIdBase::ImplAssocItem(id) => id.trait_impl_id.crate_name_and_disambig(s),
            DefIdBase::DerivedItem(def_id, _) => def_id.crate_name_and_disambig(s),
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
        match &self.base {
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => {
                if let Mod { _extern: true } = &self.kind {
                    // This kind causes `def_span` to panic.
                    rustc_span::DUMMY_SP
                } else if let Some(ldid) = def_id.as_local()
                    && let hir_id = tcx.local_def_id_to_hir_id(ldid)
                    && matches!(tcx.hir_node(hir_id), rustc_hir::Node::Synthetic)
                {
                    // This kind causes `def_span` to panic.
                    rustc_span::DUMMY_SP
                } else {
                    tcx.def_span(*def_id)
                }
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.def_span(s),
            DefIdBase::ImplAssocItem(id) => id.item_impl_id.def_span(s),
            DefIdBase::Synthetic(..) | DefIdBase::Alloc(..) => rustc_span::DUMMY_SP,
        }
    }

    /// The `PathItem` corresponding to this item.
    pub fn path_item<'tcx>(&self, s: &impl BaseState<'tcx>) -> DisambiguatedDefPathItem {
        match &self.base {
            DefIdBase::Real(def_id) => {
                let tcx = s.base().tcx;
                // Set the def_id so the `CrateRoot` path item can fetch the crate name.
                let s = &s.with_frontend_owner(self);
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
            // We can't change the item parent right now as it's entangled with generics, so we let
            // Charon handle names for now.
            DefIdBase::DerivedItem(def_id, _) => def_id.path_item(s),
            DefIdBase::Promoted(_, id) => DisambiguatedDefPathItem {
                data: DefPathItem::PromotedConst,
                // Reuse the promoted id as disambiguator, like for inline consts.
                disambiguator: id.as_u32(),
            },
            DefIdBase::ImplAssocItem(id) => id.item_decl_id.path_item(s),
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
        }
    }

    /// The syntactic parent of this item.
    pub fn parent<'tcx>(&self, s: &impl BaseState<'tcx>) -> Option<DefId> {
        match &self.base {
            DefIdBase::Real(def_id)
                if matches!(
                    self.kind,
                    DefKind::Fn(FnKind::Ctor(_))
                        | DefKind::Const(ConstKind::Ctor(_))
                        | DefKind::AdtField
                ) =>
            {
                // For rustc, the parent of struct/union constructors/fields is the adt itself. We
                // instead make a derived item to represent the single variant.
                let parent: DefId = s.tcx().parent(*def_id).sinto(s);
                if matches!(parent.kind, DefKind::Adt(AdtKind::Struct | AdtKind::Union)) {
                    Some(parent.make_derived(DerivedItemKind::SingleVariant))
                } else {
                    Some(parent)
                }
            }
            DefIdBase::Real(def_id) => s.tcx().opt_parent(*def_id).sinto(s),
            DefIdBase::DerivedItem(def_id, DerivedItemKind::SingleVariant) => Some(def_id.clone()),
            DefIdBase::DerivedItem(def_id, _) => def_id.parent(s),
            DefIdBase::Promoted(def_id, _) => Some(*def_id).sinto(s),
            DefIdBase::ImplAssocItem(id) => Some(id.trait_impl_id.clone()),
            DefIdBase::Synthetic(..) | DefIdBase::Alloc(..) => {
                Some(rustc_span::def_id::CRATE_DEF_ID.to_def_id().sinto(s))
            }
        }
    }

    /// The semantic parent of this item, i.e. parent if they share typing contexts.
    pub fn typing_parent<'tcx>(&self, s: &impl BaseState<'tcx>) -> Option<DefId> {
        match self.as_derived() {
            Some(
                DerivedItemKind::SingleVariant
                | DerivedItemKind::DropGlueMethodDef
                | DerivedItemKind::BuiltinAssocItemImpl(_)
                | DerivedItemKind::VTableDropShim,
            ) => {
                return Some(self.peel_derived().clone());
            }
            Some(DerivedItemKind::VTableMethodShim) => return self.peel_derived().typing_parent(s),
            _ => {}
        }
        // The other derived items inherit the generic context of their base.
        let base = self.derived_base();
        match base.kind {
            DefKind::Ty(TyDefKind::Assoc)
            | DefKind::Fn(FnKind::Assoc)
            | DefKind::Const(ConstKind::Assoc | ConstKind::AnonConst | ConstKind::PromotedConst)
            | DefKind::Closure => base.generics_of(s).parent,
            DefKind::Fn(FnKind::Ctor(_))
            | DefKind::Const(ConstKind::Ctor(_))
            | DefKind::AdtVariant
            | DefKind::AdtField => Some(self.parent(s).unwrap()),
            _ => None,
        }
    }
}

impl DefId {
    pub fn can_have_generics<'tcx>(&self, s: &impl BaseState<'tcx>) -> bool {
        match &self.base {
            DefIdBase::Real(..) | DefIdBase::ImplAssocItem(..) => can_have_generics(&self.kind),
            DefIdBase::DerivedItem(def_id, _) => def_id.can_have_generics(s),
            DefIdBase::Promoted(def_id, ..) => def_id.sinto(s).can_have_generics(s),
            DefIdBase::Synthetic(synthetic) => synthetic.can_have_generics(s),
            DefIdBase::Alloc(..) => false,
        }
    }

    /// Whether the item has generic parameters, its parents' included.
    pub fn has_generics<'tcx>(&self, s: &impl BaseState<'tcx>) -> bool {
        self.can_have_generics(s) && self.generics_of(s).count() != 0
    }

    pub fn generics_of<'tcx>(&self, s: &impl BaseState<'tcx>) -> GenericParams<'tcx, Self> {
        let tcx = s.base().tcx;
        match &self.base {
            DefIdBase::Real(def_id) => {
                let mut generics =
                    GenericParams::from_rustc(&s.base_state(), tcx.generics_of(*def_id));
                if matches!(
                    self.kind,
                    DefKind::Fn(FnKind::Ctor(_))
                        | DefKind::Const(ConstKind::Ctor(_))
                        | DefKind::AdtField
                ) {
                    generics.parent = self.parent(s);
                }
                generics
            }
            DefIdBase::Synthetic(synthetic) => {
                GenericParams::from_rustc(&s.base_state(), synthetic.generics_of(s))
            }
            DefIdBase::DerivedItem(_, kind)
                if matches!(
                    kind.def_kind(),
                    DefKind::Fn(FnKind::Assoc)
                        | DefKind::Ty(TyDefKind::Assoc)
                        | DefKind::AdtVariant
                ) || *kind == DerivedItemKind::VTableDropShim =>
            {
                let parent = self.typing_parent(s).unwrap();
                GenericParams {
                    parent_count: parent.generics_of(s).count(),
                    parent: Some(parent),
                    own_params: &[],
                }
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.generics_of(s),
            DefIdBase::Promoted(..) | DefIdBase::Alloc(..) => {
                let parent: Option<DefId> = match self.base {
                    DefIdBase::Promoted(def_id, ..) => Some(def_id.sinto(s)),
                    _ => None,
                };
                GenericParams {
                    parent_count: parent.as_ref().map_or(0, |p| p.generics_of(s).count()),
                    parent,
                    own_params: &[],
                }
            }
            DefIdBase::ImplAssocItem(id) => s.with_item_cache(self, |cache| {
                if let Some(generics) = &cache.virtual_generics {
                    return generics.clone();
                }
                // We build a custom environment here.
                let decl_generics = id.item_decl_id.generics_of(s);
                let parent_count = id.trait_impl_id.generics_of(s).count();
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
                let generics = GenericParams {
                    parent: Some(id.trait_impl_id.clone()),
                    parent_count,
                    own_params: Box::leak(own_params.into_boxed_slice()),
                };
                cache.virtual_generics = Some(generics.clone());
                generics
            }),
        }
    }

    pub fn identity_args<'tcx>(&self, s: &impl BaseState<'tcx>) -> ty::GenericArgs<'tcx> {
        let tcx = s.base().tcx;
        match &self.base {
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => {
                if self.can_have_generics(s) {
                    identity_args_with_inferred(tcx, *def_id)
                } else {
                    ty::GenericArgs::default()
                }
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.identity_args(s),
            DefIdBase::Synthetic(synthetic) => synthetic.identity_args(s),
            DefIdBase::Alloc(..) => ty::GenericArgs::default(),
            DefIdBase::ImplAssocItem(_) => panic!(
                "virtual trait impl associated items do not have a \
                sensible `identity_args`. consider `identity_args_for_item_decl`"
            ),
        }
    }

    /// The identity arguments, with any erased lifetimes replaced with placeholders regions.
    pub fn identity_args_with_extra_regions<'tcx>(
        &self,
        s: &impl BaseState<'tcx>,
    ) -> (ty::GenericArgs<'tcx>, Vec<ty::PlaceholderRegion<'tcx>>) {
        let this = self.derived_base();
        let args = this.identity_args(s);
        // Only typeck children have erased regions in their identity args.
        if this.is_typeck_child(s) {
            let name = rustc_span::Symbol::intern(&format!("__unerased_region_{this:?}"));
            unerase_lifetimes(s, args, name)
        } else {
            (args, Vec::new())
        }
    }

    /// Additional clauses we add to type aliases to make them well-formed.
    fn extra_ty_alias_clauses<'tcx>(&self, s: &impl BaseState<'tcx>) -> Vec<ty::Clause<'tcx>> {
        let DefIdBase::Real(def_id) = self.base else {
            unreachable!()
        };
        let tcx = s.base().tcx;
        s.with_item_cache(self, |cache| {
            cache
                .alias_clauses
                .get_or_insert_with(|| {
                    let alias_ty = tcx
                        .type_of(def_id)
                        .instantiate_identity()
                        .skip_normalization();
                    let mut clauses = type_alias_trait_clauses(tcx, alias_ty);
                    let existing: HashSet<_> = tcx
                        .param_env(def_id)
                        .caller_bounds()
                        .all_clauses_interned(tcx)
                        .iter()
                        .map(|clause| tcx.anonymize_bound_vars(clause.kind()))
                        .collect();
                    clauses.retain(|clause| {
                        !existing.contains(&tcx.anonymize_bound_vars(clause.kind()))
                    });
                    clauses
                })
                .clone()
        })
    }

    pub fn param_env<'tcx>(&self, s: &impl BaseState<'tcx>) -> ty::ParamEnv<'tcx> {
        let tcx = s.base().tcx;
        match &self.base {
            DefIdBase::Real(def_id) if self.kind == DefKind::Ty(TyDefKind::Alias) => {
                let param_env = tcx.param_env(*def_id);
                param_env_from_clauses(
                    tcx,
                    param_env
                        .caller_bounds()
                        .all_clauses_interned(tcx)
                        .iter()
                        .chain(self.extra_ty_alias_clauses(s)),
                )
            }
            DefIdBase::Real(def_id) | DefIdBase::Promoted(def_id, ..) => {
                if self.can_have_generics(s) {
                    tcx.param_env(*def_id)
                } else {
                    ty::ParamEnv::empty()
                }
            }
            DefIdBase::DerivedItem(
                _,
                DerivedItemKind::TraitAliasImpl | DerivedItemKind::MarkerImpl,
            ) => {
                let predicates =
                    self.own_predicates_defined_on(&s.base_state(), PredicateDirection::Required);
                param_env_from_clauses(tcx, predicates.iter().map(|pred| pred.clause))
            }
            DefIdBase::DerivedItem(base, DerivedItemKind::ShimImpl(ShimTrait::Clone))
                if let DefIdBase::Synthetic(SyntheticItem::Tuple(_)) = base.base =>
            {
                let predicates =
                    self.own_predicates_defined_on(&s.base_state(), PredicateDirection::Required);
                param_env_from_clauses(tcx, predicates.iter().map(|pred| pred.clause))
            }
            DefIdBase::DerivedItem(def_id, _) => def_id.param_env(s),
            DefIdBase::ImplAssocItem(id) => {
                let item_args = id.identity_args_for_item_decl(s);
                let impl_predicates = id
                    .trait_impl_id
                    .param_env(s)
                    .caller_bounds()
                    .all_clauses_interned(tcx)
                    .iter();
                let item_predicates = id
                    .item_decl_id
                    .own_predicates_defined_on(&s.base_state(), PredicateDirection::Required)
                    .instantiate(tcx, item_args);
                param_env_from_clauses(
                    tcx,
                    impl_predicates.chain(item_predicates.iter().map(|pred| pred.clause)),
                )
            }
            DefIdBase::Synthetic(synthetic) => synthetic.param_env(s),
            DefIdBase::Alloc(..) => ty::ParamEnv::empty(),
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
        match &self.base {
            DefIdBase::Real(def_id) => tcx.type_of(*def_id),
            DefIdBase::Promoted(def_id, promoted) => {
                let ty = rustc_const_uneval::promoted_body(tcx, *def_id, *promoted, |body| {
                    body.local_decls[rustc_middle::mir::RETURN_PLACE].ty
                });
                ty::EarlyBinder::bind(tcx, ty)
            }
            DefIdBase::DerivedItem(parent, DerivedItemKind::BuiltinAssocItemImpl(decl))
                if decl.kind == DefKind::Ty(TyDefKind::Assoc) =>
            {
                let trait_ref = parent
                    .impl_trait_ref(s)
                    .instantiate_identity()
                    .skip_normalization();
                ty::EarlyBinder::bind(
                    tcx,
                    ty::Ty::new_projection(
                        tcx,
                        ty::IsRigid::No,
                        decl.real_rust_def_id(),
                        trait_ref.args,
                    ),
                )
            }
            DefIdBase::DerivedItem(..) => unimplemented!("`DerivedItem::type_of`"),
            DefIdBase::Synthetic(synthetic) => synthetic.type_of(s),
            DefIdBase::ImplAssocItem(id) => id.item_decl_id.type_of(s),
            DefIdBase::Alloc(alloc_id) => s.with_global_cache(|cache| {
                ty::EarlyBinder::bind(tcx, cache.const_reader_state.ty_or_default(tcx, *alloc_id))
            }),
        }
    }
}

impl DefId {
    /// Gets the visibility (`pub` or not) of the definition. Returns `None` for defs that don't have a
    /// meaningful visibility.
    pub fn visibility<'tcx>(&self, tcx: ty::TyCtxt<'tcx>) -> Option<bool> {
        use DefKind::*;
        let base = self.derived_base();
        match base.kind {
            Adt(_)
            | AdtField
            | AdtVariant
            | Const(ConstKind::TopLevel | ConstKind::Assoc)
            | Fn(FnKind::TopLevel | FnKind::Assoc)
            | Ty(TyDefKind::Alias | TyDefKind::Foreign)
            | Macro
            | Mod { _extern: false }
            | Static { .. }
            | Trait
            | Use => {
                let def_id = base.as_real_def_id()?;
                Some(tcx.visibility(def_id).is_public())
            }
            // These kinds don't have visibility modifiers (which would cause `visibility` to panic).
            Const(ConstKind::AnonConst | ConstKind::PromotedConst | ConstKind::Ctor(_))
            | Fn(FnKind::Ctor(_))
            | Ty(TyDefKind::Assoc | TyDefKind::Opaque | TyDefKind::FnPtr)
            | Closure
            | Param(_)
            | ExternCrate
            | Mod { _extern: true }
            | GlobalAsm
            | TraitImpl
            | InherentImpl
            | SyntheticCoroutineBody => None,
        }
    }

    /// Gets the attributes of the definition.
    pub fn attrs<'tcx>(&self, tcx: ty::TyCtxt<'tcx>) -> &'tcx [rustc_attr_ir::Attribute] {
        let base = self.derived_base();
        let Some(def_id) = base.as_real_def_id() else {
            return &[];
        };
        let attrs = rustc_attrs(tcx, def_id, &base.kind);
        restore_codegen_attrs(tcx, def_id, &base.kind, attrs)
    }
}

/// Gets the attributes rustc keeps for this definition.
/// For foreign items, this list lacks some codegen-related attributes. These can be restored
/// with `restore_codegen_attrs`.
pub fn rustc_attrs<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    def_id: RDefId,
    kind: &DefKind,
) -> &'tcx [rustc_attr_ir::Attribute] {
    use DefKind::*;
    if let Some(ldid) = def_id.as_local() {
        tcx.hir_attrs(tcx.local_def_id_to_hir_id(ldid))
    } else if matches!(
        kind,
        Param(..)
            | Mod { _extern: true }
            | ExternCrate
            | Const(ConstKind::AnonConst)
            | Ty(TyDefKind::Opaque)
            | Static { nested: true }
            | GlobalAsm
    ) {
        // Rustc doesn't store the attributes of these kinds of definitions in crate
        // metadata; asking for them panics.
        &[]
    } else {
        tcx.attrs_for_def(def_id)
    }
}

/// Restore the attributes of a foreign item that aren't encoded with the other attributes.
fn restore_codegen_attrs<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    def_id: RDefId,
    kind: &DefKind,
    attrs: &'tcx [rustc_attr_ir::Attribute],
) -> &'tcx [rustc_attr_ir::Attribute] {
    use DefKind::*;
    if def_id.is_local()
        || !matches!(
            kind,
            Fn(FnKind::TopLevel | FnKind::Assoc) | Static { nested: false }
        )
    {
        return attrs;
    }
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
    .filter(|attr| !matches!(attr, TargetFeature { features, .. } if features.is_empty()));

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

    let restored = allocator_flags
        .chain(target_features)
        .chain(linkage)
        .map(rustc_attr_ir::Attribute::Parsed)
        .collect_vec();
    if restored.is_empty() {
        attrs
    } else {
        tcx.arena
            .alloc_from_iter(attrs.iter().cloned().chain(restored))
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
        match &self.base {
            DefIdBase::Real(def_id) => write!(f, "{def_id:?}"),
            DefIdBase::DerivedItem(def_id, kind) => write!(f, "{def_id:?}::{kind:?}"),
            DefIdBase::Promoted(def_id, promoted) => {
                write!(f, "{def_id:?}::promoted#{}", promoted.as_u32())
            }
            DefIdBase::Synthetic(item) => write!(f, "{}", item.name()),
            DefIdBase::Alloc(alloc_id) => write!(f, "{alloc_id:?}"),
            DefIdBase::ImplAssocItem(id) => {
                write!(f, "{:?}::{:?}", id.trait_impl_id, id.item_decl_id)
            }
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
