use crate::ast::*;
use crate::ids::IndexVec;
use derive_generic_visitor::*;
use enum_as_inner::EnumAsInner;
use serde_state::{DeserializeState, SerializeState};

/// A proof of a trait predicate.
///
/// This type is hash-consed, `TraitRefContents` contains the actual data.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(state_implements = DedupSerializerState)] // Avoid corecursive impls due to perfect derive
pub struct TraitRef(pub HashConsed<WithCachedTypeInfo<TraitRefContents>>);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct TraitRefContents {
    pub kind: TraitRefKind,
    /// The predicate that is proven by that trait proof.
    // FIXME: rename to `pred`
    pub trait_decl_ref: TraitDeclRef,
}

/// A proof of a higher-ranked trait predicate.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct PolyTraitRef(pub RegionBinder<TraitRef>);

/// Identifier of a trait instance.
/// This is derived from the trait resolution.
///
/// Should be read as a path inside the trait clauses which apply to the current
/// definition. Note that every path designated by `TraitInstanceId` refers
/// to a *trait instance*, which is why the [`TraitRefKind::Clause`] variant may seem redundant
/// with some of the other variants.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub enum TraitRefKind {
    /// A specific top-level implementation item.
    TraitImpl(TraitImplRef),

    /// One of the local clauses, instantiated with the given region arguments.
    ///
    /// Example:
    /// ```text
    /// fn f<T>(...) where T : Foo
    ///                    ^^^^^^^
    ///                    Clause(0)
    /// ```
    Clause(ClauseDbVar, RegionArgs),

    /// A parent clause
    ///
    /// Example:
    /// ```text
    /// trait Foo1 {}
    /// trait Foo2 { fn f(); }
    ///
    /// trait Bar : Foo1 + Foo2 {}
    ///             ^^^^   ^^^^
    ///                    parent clause 1
    ///     parent clause 0
    ///
    /// fn g<T : Bar>(x : T) {
    ///   x.f()
    ///   ^^^^^
    ///   Parent(Clause(0), 1)::f(x)
    ///                     ^
    ///                     parent clause 1 of clause 0
    /// }
    /// ```
    ParentClause(TraitRef, TraitClauseId, RegionArgs),

    /// A clause defined on an associated type.
    ///
    /// Example:
    /// ```text
    /// trait Foo {
    ///   type W<X>: Bar0 + Bar1 // Bar1 contains a method bar1
    ///                     ^^^^
    ///               this is the clause 1 applying to W
    /// }
    ///
    /// fn f<T: Foo>(x : T::W<u32>) {
    ///   x.bar1();
    ///   ^^^^^^
    ///   ItemClause {
    ///       trait_ref: Clause(0), // start with the `T: Foo` clause
    ///       type_id: W, // look at the item `W`
    ///       generics: [u32], // with these args
    ///       clause_id: 1, // and take the clause 1 of this item
    ///       clause_args: [],
    ///   }
    /// }
    /// ```
    ///
    /// For associated types without arguments, we turn such clauses into parent clauses of the
    /// trait, in the `lift_associated_item_clauses` pass.
    ItemClause {
        trait_ref: TraitRef,
        type_id: AssocTypeId,
        /// Generic arguments for the associated type.
        generics: GenericArgs,
        /// Id of the clause among those for this item.
        clause_id: TraitClauseId,
        /// Region arguments that instantiate the higher-ranked item clause.
        clause_args: RegionArgs,
    },

    /// The implicit `Self: Trait` clause. Present inside trait declarations, including trait
    /// method declarations. Not present in trait implementations as we can use `TraitImpl` intead.
    #[cfg_attr(feature = "charon_on_charon", charon::rename("Self"))]
    SelfId,

    /// A trait implementation that is computed by the compiler, such as for built-in trait
    /// `Sized`. This morally points to an invisible `impl` block; as such it contains
    /// the information we may need from one.
    ///
    /// Also used as a placeholder for trait clauses that were stripped by the
    /// `--remove-adt-clauses` pass: the original `Clause` reference is replaced with a
    /// `BuiltinOrAuto { builtin_data: RemovedAdtClause, .. }`. See
    /// [`BuiltinImplData::RemovedAdtClause`].
    BuiltinOrAuto {
        /// Metadata that identifies this impl.
        builtin_data: BuiltinImplData,
        /// Exactly like the same field on `TraitImpl`: the `TraitRef`s required to satisfy the
        /// implied predicates on the trait declaration. E.g. since `FnMut: FnOnce`, a built-in `T:
        /// FnMut` impl would have a `TraitRef` for `T: FnOnce`.
        parent_trait_refs: IndexVec<TraitClauseId, PolyTraitRef>,
        /// The values of the associated types for this trait.
        types: IndexMap<AssocTypeId, TraitAssocTyImpl>,
        /// The vtable value for this builtin implementation, if we generated one.
        vtable: Option<GlobalDeclRef>,
    },

    /// The automatically-generated implementation for `dyn Trait`.
    Dyn,

    /// For error reporting.
    #[cfg_attr(feature = "charon_on_charon", charon::rename("UnknownTrait"))]
    Unknown(String),
}

/// Describes a built-in impl. Mostly lists the implemented trait, sometimes with more details
/// about the contents of the implementation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("Builtin"))]
pub enum BuiltinImplData {
    /// Auto traits (defined with `auto trait ...`, also `Unpin`).
    Auto,

    Sized,
    MetaSized,
    PointeeSized,

    Copy,
    Clone,

    Tuple,
    Transmute,
    Unsize,

    Pointee,
    DiscriminantKind,

    Fn,
    FnMut,
    FnOnce,
    FnAddr,
    FnPtr,
    AsyncFn,
    AsyncFnMut,
    AsyncFnOnce,
    Coroutine,
    Future,

    /// Auto-trait used for `try_as_dyn` (see https://github.com/rust-lang/rust/issues/144361)
    TryAsDynCompatible,

    /// An impl of `Destruct` for a type with no drop glue.
    NoopDestruct,
    /// An impl of `Destruct` for a type parameter, which we could not resolve because
    /// `--add-drop-bounds` was not set.
    UntrackedDestruct,

    /// Placeholder used by the `--remove-adt-clauses` pass when it strips a trait clause from a
    /// type declaration. References to the removed clause are rewritten as
    /// `BuiltinOrAuto { builtin_data: RemovedAdtClause, .. }`.
    RemovedAdtClause,
}

impl TraitRef {
    pub fn new(kind: TraitRefKind, trait_decl_ref: TraitDeclRef) -> Self {
        TraitRefContents {
            kind,
            trait_decl_ref,
        }
        .intern()
    }

    pub fn trait_id(&self) -> TraitDeclId {
        self.trait_decl_ref.id
    }

    /// Get mutable access to the contents. This cloned the value and will re-intern the modified
    /// value at the end of the function.
    pub fn with_contents_mut<R>(&mut self, f: impl FnOnce(&mut TraitRefContents) -> R) -> R {
        self.0.with_inner_mut(|contents| contents.with_value_mut(f))
    }

    /// Construct a proof of the chosen parent clause. Returns `None` if the crate is missing the
    /// data we need.
    pub fn project_parent_clause(
        self,
        krate: &TranslatedCrate,
        clause_id: TraitClauseId,
    ) -> Option<PolyTraitRef> {
        let trait_decl = krate.trait_decls.get(self.trait_id())?;
        let trait_decl_ref = trait_decl.implied_clauses[clause_id]
            .trait_
            .clone()
            .substitute_with_tref(&self);
        let regions = trait_decl_ref.identity_region_args();
        Some(PolyTraitRef(trait_decl_ref.map(|pred| {
            let kind = TraitRefKind::ParentClause(self.move_under_binder(), clause_id, regions);
            TraitRef::new(kind, pred)
        })))
    }

    /// The proof this one was projected from through `ParentClause`s.
    pub fn strip_parent_clauses(&self) -> &TraitRef {
        match &self.kind {
            TraitRefKind::ParentClause(parent, ..) => parent.strip_parent_clauses(),
            _ => self,
        }
    }

    pub fn vtable_ref<'a>(&'a self, krate: &'a TranslatedCrate) -> Option<&'a GlobalDeclRef> {
        match &self.kind {
            TraitRefKind::TraitImpl(impl_ref) => krate
                .trait_impls
                .get(impl_ref.id)
                .and_then(|timpl| timpl.vtable.as_v_table()),
            TraitRefKind::BuiltinOrAuto { vtable, .. } => vtable.as_ref(),
            _ => None,
        }
    }
}

impl PolyTraitRef {
    /// Build a proof of a higher-ranked predicate.
    pub fn new(kind: TraitRefKind, trait_decl_ref: PolyTraitDeclRef) -> Self {
        Self(
            trait_decl_ref
                .map(|trait_decl_ref| TraitRef::new(kind.move_under_binder(), trait_decl_ref)),
        )
    }

    /// Wrap a non-higher-ranked proof in an empty binder.
    pub fn empty(trait_ref: TraitRef) -> Self {
        Self(RegionBinder::empty(trait_ref))
    }

    /// Extract the non-higher-ranked traitproof when we now the binder binds nothing.
    #[track_caller]
    pub fn no_bound_vars(self) -> TraitRef {
        self.0.no_bound_vars()
    }

    /// Instantiate the bound regions with the given arguments.
    pub fn apply(self, args: RegionArgs) -> TraitRef {
        self.0.apply(args)
    }

    /// Instantiate the bound regions with erased regions.
    pub fn erase(self) -> TraitRef {
        self.0.erase()
    }

    pub fn trait_id(&self) -> TraitDeclId {
        self.0.skip_binder.trait_id()
    }

    pub fn pred(&self) -> PolyTraitDeclRef {
        self.0.map_ref(|tref| tref.trait_decl_ref.clone())
    }

    pub fn vtable_ref<'a>(&'a self, krate: &'a TranslatedCrate) -> Option<GlobalDeclRef> {
        Some(
            self.0
                .map_ref_opt(|tref| tref.vtable_ref(krate).cloned())?
                .erase(),
        )
    }
}

impl PolyTraitDeclRef {
    /// The region arguments at depth 0 corresponding to this tref's bound regions.
    pub fn identity_region_args(&self) -> RegionArgs {
        RegionArgs::new(
            self.regions
                .map_ref_indexed(|id, _| Region::Var(DeBruijnVar::bound(DeBruijnId::ZERO, id))),
        )
    }
}

impl TraitRefContents {
    pub fn intern(self) -> TraitRef {
        TraitRef(HashConsed::new(WithCachedTypeInfo::new(self)))
    }
}

impl BuiltinImplData {
    pub fn as_closure_kind(&self) -> Option<ClosureKind> {
        match self {
            BuiltinImplData::FnOnce => Some(ClosureKind::FnOnce),
            BuiltinImplData::FnMut => Some(ClosureKind::FnMut),
            BuiltinImplData::Fn => Some(ClosureKind::Fn),
            _ => None,
        }
    }
}

impl std::ops::Deref for TraitRef {
    type Target = WithCachedTypeInfo<TraitRefContents>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
