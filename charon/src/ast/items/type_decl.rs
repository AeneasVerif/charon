use derive_generic_visitor::*;
use enum_as_inner::EnumAsInner;
use serde::{Deserialize, Serialize};
use serde_state::{DeserializeState, SerializeState};

use crate::ast::*;
use crate::ids::IndexVec;
use crate::utils::serialize_map_to_array::SeqHashMapToArray;

/// A type declaration.
///
/// Types can be opaque or transparent.
///
/// Transparent types are local types not marked as opaque.
/// Opaque types are the others: local types marked as opaque, and non-local
/// types (coming from external dependencies).
///
/// In case the type is transparent, the declaration also contains the
/// type definition (see [TypeDeclKind]).
///
/// A type can only be an ADT (structure or enumeration), as type aliases are
/// inlined in MIR.
#[derive(Debug, Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(state_implements = DedupSerializerState)]
pub struct TypeDecl {
    pub def_id: TypeDeclId,
    /// Meta information associated with the item.
    pub item_meta: ItemMeta,
    pub generics: GenericParams,
    /// The context of the type: distinguishes top-level items from closure-related items etc.
    pub src: TypeSource,
    /// The type kind: enum, struct, or opaque.
    pub kind: TypeDeclKind,
    /// The layout of the type for each target. Information may be partial because of generics or
    /// dynamically-sized types. If we cannot compute a layout, the target has no entry.
    pub layout: TargetLayouts,
    /// The layouts of the monomorphic instances of this type that were reached while translating.
    /// This is empty in monomorphic mode, or when the type is already monomorphic; just use `layout` instead.
    #[serde(with = "SeqHashMapToArray::<GenericArgs, TargetLayouts>")]
    pub monomorphic_layouts: SeqHashMap<GenericArgs, TargetLayouts>,
    /// The metadata associated with a pointer to the type.
    pub ptr_metadata: PtrMetadata,
    /// Which built-in marker traits are implemented by this type. This is only known for
    /// monomorphic types.
    pub marker_traits: Option<Box<ImplementsMarkerTraits>>,
}

generate_index_type!(VariantId, "Variant");
generate_index_type!(FieldId, "Field");

#[derive(Debug, Clone)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub enum TypeDeclKind {
    Struct(IndexVec<FieldId, Field>),
    Enum(IndexVec<VariantId, Variant>),
    Union(IndexVec<FieldId, Field>),
    /// An opaque type.
    ///
    /// Either a local type marked as opaque, or an external type.
    Opaque,
    /// An alias to another type. This only shows up in the top-level list of items, as rustc
    /// inlines uses of type aliases everywhere else.
    Alias(Ty),
    /// Used if an error happened during the extraction, and we don't panic
    /// on error.
    #[cfg_attr(feature = "charon_on_charon", charon::rename("TDeclError"))]
    Error(String),
}

#[derive(Debug, Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(stateless)]
pub struct Variant {
    pub id: VariantId,
    pub span: Span,
    pub attr_info: AttrInfo,
    #[cfg_attr(feature = "charon_on_charon", charon::rename("variant_name"))]
    pub name: String,
    #[serde_state(stateful)]
    pub fields: IndexVec<FieldId, Field>,
    /// The discriminant value outputted by `std::mem::discriminant` for this variant. This can be
    /// different than the value stored in memory (called `tag`); that one is described by
    /// [`Discriminator`] and [`VariantLayout::tagger`].
    pub discriminant: IntegerValue,
}

#[derive(Debug, Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(stateless)]
pub struct Field {
    pub span: Span,
    pub attr_info: AttrInfo,
    #[cfg_attr(feature = "charon_on_charon", charon::rename("field_name"))]
    pub name: String,
    /// Whether this field is positional, as in a tuple struct, tuple variant, or closure. If so,
    /// its name is based on its position, such as `_0`; otherwise, it is a user-provided name.
    pub is_positional: bool,
    #[cfg_attr(feature = "charon_on_charon", charon::rename("field_ty"))]
    #[serde_state(stateful)]
    pub ty: Ty,
}

/// The metadata stored in a pointer. That's the information stored in pointers alongside
/// their address. It's empty for `Sized` types, and interesting for unsized
/// aka dynamically-sized types.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(default_state = ())]
pub enum PtrMetadata {
    /// Types that need no metadata, namely `T: Sized` types.
    #[cfg_attr(feature = "charon_on_charon", charon::rename("NoMetadata"))]
    None,
    /// Metadata for `[T]` and `str`, and user-defined types
    /// that directly or indirectly contain one of the two.
    /// Of type `usize`.
    /// Notably, length for `[T]` denotes the number of elements in the slice.
    /// While for `str` it denotes the number of bytes in the string.
    Length,
    /// Metadata for `dyn Trait`, referring to the vtable struct. Has type `&'static vtable`
    VTable(TypeDeclRef),
    /// Unknown due to generics, but will inherit from the given type.
    /// This is consistent with `<Ty as Pointee>::Metadata`.
    /// Of type `TyKind::Metadata(Ty)`.
    InheritFrom(Ty),
}

/// Where a given type came from.
#[derive(Debug, Clone)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_suffix("Type"))]
pub enum TypeSource {
    /// A normal type declaration.
    Normal,
    /// The struct that carries the captured variables of a closure.
    Closure { info: ClosureInfo },
    /// The enum that carries the state of a coroutine's state machine.
    Coroutine { info: CoroutineInfo },
    /// Defines the vtable struct for a trait.
    VTable {
        /// The `dyn Trait` predicate implemented by this vtable.
        dyn_predicate: DynPredicate,
        /// Record what each vtable field means.
        field_map: IndexVec<FieldId, VTableField>,
        /// For each implied clause that is also a supertrait clause, records which field of the
        /// vtable corresponds to it.
        supertrait_map: IndexVec<TraitClauseId, Option<FieldId>>,
    },
    /// A type declaration synthesised for a builtin ADT.
    Builtin(BuiltinAdt),
}

/// Which marker traits this type implements.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(stateless)]
pub struct ImplementsMarkerTraits {
    pub is_sized: bool,
    pub is_send: bool,
    pub is_sync: bool,
    pub is_freeze: bool,
    pub is_unpin: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("VTable"))]
pub enum VTableField {
    Size,
    Align,
    Drop,
    Method(TraitMethodId, #[serde_state(stateless)] MetadataPath),
    SuperTrait(TraitClauseId),
}

/// Additional information for closures.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct ClosureInfo {
    #[serde_state(stateless)]
    pub kind: ClosureKind,
    /// The `FnFoo::call` method that contains the closure body.
    pub closure_body: FunDeclRef,
    /// The `FnOnce` implementation of this closure -- always exists.
    pub fn_once_impl: RegionBinder<TraitImplRef>,
    /// The `FnMut` implementation of this closure, if any.
    pub fn_mut_impl: Option<RegionBinder<TraitImplRef>>,
    /// The `Fn` implementation of this closure, if any.
    pub fn_impl: Option<RegionBinder<TraitImplRef>>,
    /// The signature of the function that this closure represents.
    pub signature: RegionBinder<FunSig>,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub enum ClosureKind {
    Fn,
    FnMut,
    FnOnce,
}

// A local of a coroutine body that is live across a suspension point; it's therefore stored in the
// coroutine enum, in at least one variant.
generate_index_type!(CoroutineSavedLocalId, "SavedLocal");
// A variable captured by a coroutine. It is accessible in all states of the coroutine's state
// machine, so it is at the same offset in all variants of it.
generate_index_type!(CoroutineUpvarId, "Upvar");

/// Additional information for coroutines.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct CoroutineInfo {
    #[serde_state(stateless)]
    pub kind: CoroutineKind,
    #[serde_state(stateless)]
    pub movability: Movability,
    /// For each variant of the coroutine enum, what each of its fields stores.
    #[serde_state(stateless)]
    pub variant_fields: IndexVec<VariantId, IndexVec<FieldId, CoroutineField>>,
    /// For each saved local, the saved locals whose storage is live at the same time as its own.
    /// This means they can't share memory and must be disjoint in the layout! Note this is a
    /// symmetric relation.
    #[serde_state(stateless)]
    pub storage_conflicts: IndexVec<CoroutineSavedLocalId, Vec<CoroutineSavedLocalId>>,
    /// The method that resumes the coroutine, i.e. its `Coroutine::resume`, `Future::poll`,
    /// `Iterator::next` or `AsyncIterator::poll_next` method depending on `kind`.
    pub resume: FunDeclRef,
    /// The implementation of `Coroutine`, `Future`, `Iterator` or `AsyncIterator` (depending on
    /// `kind`) for this coroutine.
    pub trait_impl: TraitImplRef,
}

/// What a field of a coroutine enum variant stores.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub enum CoroutineField {
    /// A captured variable. Every variant stores all the captured variables.
    Upvar(CoroutineUpvarId),
    /// A saved local of the coroutine body.
    SavedLocal(CoroutineSavedLocalId),
}

/// What a coroutine was written as.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub enum CoroutineKind {
    /// A `#[coroutine]` closure; implements `Coroutine`.
    Coroutine,
    /// An `async` block or function; implements `Future`.
    Async,
    /// A `gen` block or function; implements `Iterator`.
    Gen,
    /// An `async gen` block or function; implements `AsyncIterator`.
    AsyncGen,
}

/// Whether a coroutine can be moved after it has been resumed.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_suffix("Coroutine"))]
pub enum Movability {
    /// The coroutine body may hold references to its own locals across a suspension point. The
    /// coroutine therefore doesn't implement `Unpin`, and must stay at the same address once it
    /// has been resumed.
    Static,
    /// The coroutine body never holds references to its own locals across a suspension point, so
    /// the coroutine can be moved at any time. It always implements `Unpin`.
    Movable,
}

impl TypeDecl {
    pub fn get_fields(&self, variant: Option<VariantId>) -> Option<&IndexVec<FieldId, Field>> {
        match &self.kind {
            TypeDeclKind::Struct(fields) | TypeDeclKind::Union(fields) => Some(fields),
            TypeDeclKind::Enum(variants) => Some(&variants[variant.unwrap()].fields),
            _ => None,
        }
    }

    pub fn get_field(&self, variant: Option<VariantId>, field: FieldId) -> Option<&Field> {
        self.get_fields(variant)?.get(field)
    }

    pub fn get_field_by_name(
        &self,
        variant: Option<VariantId>,
        field_name: &str,
    ) -> Option<(FieldId, &Field)> {
        let fields = match &self.kind {
            TypeDeclKind::Struct(fields) | TypeDeclKind::Union(fields) => fields,
            TypeDeclKind::Enum(variants) => &variants[variant.unwrap()].fields,
            _ => return None,
        };
        fields
            .iter_enumerated()
            .find(|(_, field)| field.name == field_name)
    }

    /// Returns a `TypeDeclRef` that refers to this type declaration, with identity generic arguments.
    pub fn self_ref(&self) -> TypeDeclRef {
        TypeDeclRef {
            id: self.def_id,
            generics: Box::new(self.generics.identity_args()),
            builtin: self.src.as_builtin().cloned(),
        }
    }
}

impl Variant {
    /// The new name for this variant, as suggested by the `#[charon::rename]` and
    /// `#[charon::variants_prefix]` attributes.
    pub fn renamed_name(&self) -> &str {
        self.attr_info
            .rename
            .as_deref()
            .unwrap_or(self.name.as_ref())
    }

    /// Whether this variant has a `#[charon::opaque]` annotation.
    pub fn is_opaque(&self) -> bool {
        self.attr_info
            .attributes
            .iter()
            .any(|attr| attr.is_opaque())
    }
}

impl Field {
    /// The new name for this field, as suggested by the `#[charon::rename]` attribute.
    pub fn renamed_name(&self) -> &str {
        self.attr_info.rename.as_deref().unwrap_or(&self.name)
    }

    /// Whether this field has a `#[charon::opaque]` annotation.
    pub fn is_opaque(&self) -> bool {
        self.attr_info
            .attributes
            .iter()
            .any(|attr| attr.is_opaque())
    }
}

impl ClosureKind {
    // pub fn trait_name(self) -> &'static str {}
    pub fn method_name(self) -> &'static str {
        match self {
            ClosureKind::FnOnce => "call_once",
            ClosureKind::FnMut => "call_mut",
            ClosureKind::Fn => "call",
        }
    }
}

impl CoroutineKind {
    /// The name of the trait method implemented by the resume function of the coroutine.
    pub fn method_name(self) -> &'static str {
        match self {
            CoroutineKind::Coroutine => "resume",
            CoroutineKind::Async => "poll",
            CoroutineKind::Gen => "next",
            CoroutineKind::AsyncGen => "poll_next",
        }
    }
}

impl PtrMetadata {
    pub fn into_type(self) -> Ty {
        match self {
            PtrMetadata::None => Ty::mk_unit(),
            PtrMetadata::Length => Ty::mk_usize(),
            PtrMetadata::VTable(type_decl_ref) => Ty::new(TyKind::Ref(
                Region::Static,
                Ty::new(TyKind::Adt(type_decl_ref)),
                RefKind::Shared,
            )),
            PtrMetadata::InheritFrom(ty) => Ty::new(TyKind::PtrMetadata(ty)),
        }
    }
}
