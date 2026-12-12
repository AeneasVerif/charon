use std::fmt;

use derive_generic_visitor::{Drive, DriveMut, DriveTwo};
use index_vec::Idx;
use itertools::Itertools;
use serde::{Deserialize, Serialize};
use serde_state::{DeserializeState, SerializeState};

use crate::ast::*;
use crate::formatter::{FmtCtx, IntoFormatter, Output};
use crate::ids::{IndexMap, IndexVec};
use crate::pretty::print::{Pretty, pretty};
use crate::utils::serialize_map_to_array::SeqHashMapToArray;
use enum_as_inner::EnumAsInner;

/// A target triple, e.g. `x86_64-unknown-linux-gnu`.
pub type TargetTriple = String;

/// Target-dependent data, for each target we translated for (see `--targets`).
#[derive(Debug, Clone)]
#[derive(Drive, DriveMut, DriveTwo)]
pub struct TargetMap<T>(pub SeqHashMap<TargetTriple, T>);

// Manual impls because the derives don't support `serde(with)` on a generic field.
impl<State: ?Sized, T: SerializeState<State>> SerializeState<State> for TargetMap<T> {
    fn serialize_state<S: serde::Serializer>(
        &self,
        state: &State,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        SeqHashMapToArray::serialize_state(&self.0, state, serializer)
    }
}
impl<'de, State: ?Sized, T: DeserializeState<'de, State>> DeserializeState<'de, State>
    for TargetMap<T>
{
    fn deserialize_state<D: serde::Deserializer<'de>>(
        state: &State,
        deserializer: D,
    ) -> Result<Self, D::Error> {
        SeqHashMapToArray::deserialize_state(state, deserializer).map(TargetMap)
    }
}

impl<T> Default for TargetMap<T> {
    fn default() -> Self {
        Self(SeqHashMap::default())
    }
}
impl<T> std::ops::Deref for TargetMap<T> {
    type Target = SeqHashMap<TargetTriple, T>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl<T> std::ops::DerefMut for TargetMap<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}
impl<T> FromIterator<(TargetTriple, T)> for TargetMap<T> {
    fn from_iter<I: IntoIterator<Item = (TargetTriple, T)>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}

/// The complete data of a Rust crate.
///
/// A crate is mainly composed of 5 kinds of items:
/// - Functions;
/// - Type definitions;
/// - Globals (constants and statics);
/// - Trait declarations;
/// - Trait implementations.
///
/// These can each be found in the corresponding `IndexVec`. They are in an unspecified (though
/// deterministic) order.
/// If you need a more robust order, see `ordered_decls`.
///
/// To get a `TranslatedCrate`, run `charon cargo` inside a Rust crate, then deserialize
/// the resulting `crate_name.llbc` file using [`crate::deserialize_llbc`].
#[derive(Default, Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(state_implements = DedupSerializerState)]
pub struct TranslatedCrate {
    /// The name of the crate.
    pub crate_name: String,

    /// The preset used when calling Charon. Can be used to check that Charon was called with the
    /// preset that a given consumer requires.
    #[serde_state(stateless)]
    pub preset: Option<crate::options::Preset>,

    /// Information about each target platform for which the crate was translated. When translating
    /// a crate normally this will have a single entry; when using `--targets` this will have one
    /// entry per chosen target.
    pub target_information: TargetMap<TargetInfo>,
    /// Values of the runtime checks enabled for this crate.
    #[serde_state(stateless)]
    pub runtime_checks: RuntimeChecks,

    /// The source files composing the crate and its dependencies. Each [`Span`] refers to a byte
    /// range within one of these files.
    // This field must come before any field containing spans, as the OCaml deserialization of
    // spans requires the files to be deserialized already.
    #[serde_state(stateless)]
    pub files: IndexVec<FileId, File>,

    /// The names of all the registered associated items. Available so we can know the names even
    /// of items that failed to translate.
    /// Invariant: after translation, any existing `AssocItemId` must have an associated name, even
    /// if the corresponding item wasn't translated.
    pub assoc_item_names: IndexMap<TraitDeclId, AssocItemNames>,
    /// Short names, for items whose last PathElem is unique.
    #[serde(with = "SeqHashMapToArray::<ItemId, Name>")]
    pub short_names: SeqHashMap<ItemId, Name>,

    /// The type definitions (structs, enums, ...).
    pub type_decls: ItemMap<TypeDeclId, TypeDecl>,
    /// The function definitions.
    ///
    /// Each item with a body becomes a function: actual functions, methods, and unevaluated
    /// consts/statics.
    pub fun_decls: ItemMap<FunDeclId, FunDecl>,
    /// The global definitions, which are constants, statics, and thread locals.
    pub global_decls: ItemMap<GlobalDeclId, GlobalDecl>,
    /// The trait declarations.
    pub trait_decls: ItemMap<TraitDeclId, TraitDecl>,
    /// The trait implementations.
    pub trait_impls: ItemMap<TraitImplId, TraitImpl>,

    /// For binary crates only, the function that runs when the program starts.
    pub entry_point: Option<FunDeclRef>,
    /// The statics that the target runs as constructors at program startup (e.g. those placed in
    /// `.init_array` on ELF). Only computed with `--start-from-global-ctors`.
    pub global_ctors: TargetMap<Vec<GlobalDeclId>>,

    /// This contains a list of all the reachable items in the crate in a stable, logical order
    /// based on crate and file order, then further grouped and sorted such that every item comes
    /// after the items it depends on.
    /// Mutually-dependent groups of items are identified as such.
    /// This is meant for code-generation tools that want a stable output order.
    ///
    /// Not all the items in the `TranslatedCrate` are included: some trait impls are never
    /// referred to by reachable items so could in principle be removed from the crate, but we keep
    /// them around to be able to tell method implementations apart.
    ///
    /// `Some` after translation unless `--no-reorder-decls` is passed.
    #[serde_state(stateless)]
    pub ordered_decls: Option<Vec<DeclarationGroup>>,
}

#[derive(Debug, Default, Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub struct RuntimeChecks {
    pub ub_checks: bool,
    pub overflow_checks: bool,
    pub contract_checks: bool,
}

/// A (group of) top-level declaration(s), properly reordered.
/// "G" stands for "generic"
#[derive(Debug, Clone)]
#[derive(EnumAsInner)]
#[derive(Serialize, Deserialize)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_suffix("Group"))]
pub enum GDeclarationGroup<Id> {
    /// A non-recursive declaration
    NonRec(Id),
    /// A (group of mutually) recursive declaration(s)
    Rec(Vec<Id>),
}

/// A (group of) top-level declaration(s), properly reordered.
#[derive(Debug, Clone)]
#[derive(EnumAsInner)]
#[derive(Serialize, Deserialize)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_suffix("Group"))]
pub enum DeclarationGroup {
    /// A type declaration group
    Type(GDeclarationGroup<TypeDeclId>),
    /// A function declaration group
    Fun(GDeclarationGroup<FunDeclId>),
    /// A global declaration group
    Global(GDeclarationGroup<GlobalDeclId>),
    TraitDecl(GDeclarationGroup<TraitDeclId>),
    TraitImpl(GDeclarationGroup<TraitImplId>),
    /// Anything that doesn't fit into these categories.
    Mixed(GDeclarationGroup<ItemId>),
}

#[derive(Default, Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct AssocItemNames {
    pub types: IndexVec<AssocTypeId, TraitItemName>,
    pub methods: IndexVec<TraitMethodId, TraitItemName>,
    pub consts: IndexVec<AssocConstId, TraitItemName>,
}

impl TranslatedCrate {
    pub fn assoc_item_name(
        &self,
        trait_id: TraitDeclId,
        id: impl Into<AssocItemId>,
    ) -> TraitItemName {
        let names = &self.assoc_item_names[trait_id];
        match id.into() {
            AssocItemId::Type(id) => names.types[id],
            AssocItemId::Method(id) => names.methods[id],
            AssocItemId::Const(id) => names.consts[id],
        }
    }

    pub fn item_short_name(&self, id: impl Into<ItemId>) -> &Name {
        let id = id.into();
        self.short_names
            .get(&id)
            .unwrap_or_else(|| self.item_name(id))
    }

    pub fn all_items_with_ids(&self) -> impl Iterator<Item = (ItemId, ItemRef<'_>)> {
        self.all_items().map(|item| (item.id(), item))
    }

    /// Iterate over all reachable items in dependency order. Panics if `--no-reorder-decls` cas
    /// passed to Charon.
    pub fn in_dependency_order(&self) -> impl Iterator<Item = ItemId> + '_ {
        self.ordered_decls
            .as_ref()
            .expect(
                "`in_dependency_order` no available if \
                `--no-reorder-decls` was passed to Charon",
            )
            .iter()
            .flat_map(DeclarationGroup::get_ids)
    }

    /// When translating without `--target`, there's only one target information; this method
    /// retrieves it.
    /// Panics if this crate was translated in multi-target mode.
    pub fn the_target_information(&self) -> &TargetInfo {
        self.target_information
            .values()
            .exactly_one()
            .expect("called `the_target_information` on a multi-target crate")
    }
}

impl fmt::Display for TranslatedCrate {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let fmt: &FmtCtx = &self.into_fmt();
        Output::write_into(f, |out| self.pretty(fmt, out))
    }
}

impl Pretty for TranslatedCrate {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            if let Some(entry_point) = &self.entry_point {
                "// Entry point: ", entry_point, "\n\n",
            },
            for (target, ctors) in self.global_ctors.iter() {
                if !ctors.is_empty() {
                    "// Global ctors for ", target, ": ",
                    for id in ctors join with ", " { id }, "\n\n",
                },
            },
        }
        match &self.ordered_decls {
            None => {
                // We do simple: types, globals, traits, functions
                pretty! {
                    for d in self.type_decls.iter() { d, "\n\n" },
                    for d in self.global_decls.iter() { d, "\n\n" },
                    for d in self.trait_decls.iter() { d, "\n\n" },
                    for d in self.trait_impls.iter() { d, "\n\n" },
                    for d in self.fun_decls.iter() { d, "\n\n" },
                }
            }
            Some(ordered_decls) => pretty! {
                for gr in ordered_decls {
                    for id in gr.get_ids() {
                        match self.get_item(id) {
                            Some(decl) => pretty! { decl, "\n\n" },
                            None => pretty! { "Missing decl: ", id, "\n\n" },
                        },
                    },
                },
            },
        }
    }
}

impl<'a> IntoFormatter for &'a TranslatedCrate {
    type C = FmtCtx<'a>;

    fn into_fmt(self) -> Self::C {
        FmtCtx {
            translated: Some(self),
            ..Default::default()
        }
    }
}

pub trait HasIdxMapOf<Id: Idx>: std::ops::Index<Id, Output: Sized> {
    fn get_idx_map(&self) -> &ItemMap<Id, Self::Output>;
    fn get_idx_map_mut(&mut self) -> &mut ItemMap<Id, Self::Output>;
}

/// Delegate `Index` implementations to subfields.
/// Also defines the methods on `TranslatedCrate` that dispatch on the kind of an item.
macro_rules! mk_index_impls_and_fns {
    ($($ty:ident.$field:ident[$idx:ty]: $output:ty, $variant:ident),* $(,)?) => {
        $(
            impl std::ops::Index<$idx> for $ty {
                type Output = $output;
                fn index(&self, index: $idx) -> &Self::Output {
                    &self.$field[index]
                }
            }
            impl std::ops::IndexMut<$idx> for $ty {
                fn index_mut(&mut self, index: $idx) -> &mut Self::Output {
                    &mut self.$field[index]
                }
            }
            impl HasIdxMapOf<$idx> for $ty {
                fn get_idx_map(&self) -> &ItemMap<$idx, Self::Output> {
                    &self.$field
                }
                fn get_idx_map_mut(&mut self) -> &mut ItemMap<$idx, Self::Output> {
                    &mut self.$field
                }
            }
            impl HasItemMeta for $output {
                fn item_meta(&self) -> &ItemMeta {
                    &self.item_meta
                }
                fn item_meta_mut(&mut self) -> &mut ItemMeta {
                    &mut self.item_meta
                }
            }
        )*

        impl TranslatedCrate {
            /// Get the name of this item.
            pub fn item_name(&self, id: impl Into<ItemId>) -> &Name {
                match id.into() {
                    $(ItemId::$variant(id) => self.$field.get_slot(id).item_name(),)*
                }
            }
            pub fn item_name_mut(&mut self, id: ItemId) -> &mut Name {
                match id {
                    $(ItemId::$variant(id) => self.$field.get_slot_mut(id).item_name_mut(),)*
                }
            }
            /// Iterate over the names of all the items, whether they were translated or not.
            pub fn all_item_names(&self) -> impl Iterator<Item = (ItemId, &Name)> {
                std::iter::empty()
                    $(.chain(self.$field.iter_names().map(|(id, name)| (ItemId::$variant(id), name))))*
            }

            pub fn get_item(&self, id: impl Into<ItemId>) -> Option<ItemRef<'_>> {
                match id.into() {
                    $(ItemId::$variant(id) => self.$field.get(id).map(ItemRef::$variant),)*
                }
            }
            pub fn get_item_mut(&mut self, id: ItemId) -> Option<ItemRefMut<'_>> {
                match id {
                    $(ItemId::$variant(id) => self.$field.get_mut(id).map(ItemRefMut::$variant),)*
                }
            }

            /// Remove this item from the crate. This can also be used to modify an item whilst
            /// being able to access the rest of the crate: put the item back using
            /// [`TranslatedCrate::put_item_back`].
            pub fn remove_item(&mut self, id: ItemId) -> Option<ItemByVal> {
                match id {
                    $(ItemId::$variant(id) => self.$field.remove(id).map(ItemByVal::$variant),)*
                }
            }
            /// If the item with this id wasn't translated, get why.
            pub fn not_translated_reason(&self, id: ItemId) -> Option<&NotTranslatedReason> {
                match id {
                    $(ItemId::$variant(id) => Some(&self.$field.get_slot(id).as_ref().err()?.reason),)*
                }
            }
            /// If the item with this id wasn't translated, record why.
            pub fn set_not_translated_reason(&mut self, id: ItemId, reason: NotTranslatedReason) {
                match id {
                    $(ItemId::$variant(id) => self.$field.set_not_translated_reason(id, reason),)*
                }
            }
            /// Insert the item into the corresponding slot, e.g. after getting it with
            /// [`TranslatedCrate::remove_item`].
            pub fn put_item_back(&mut self, id: ItemId, item: impl Into<ItemByVal>) {
                match (id, item.into()) {
                    $((ItemId::$variant(id), ItemByVal::$variant(decl)) => self.$field.set_slot(id, decl),)*
                    _ => panic!("the item doesn't have the kind of its id"),
                }
            }

            pub fn all_ids(&self) -> impl Iterator<Item = ItemId> + use<> {
                std::iter::empty()$(.chain(self.$field.indices().map(ItemId::$variant)))*
            }
            pub fn all_items(&self) -> impl Iterator<Item = ItemRef<'_>> {
                std::iter::empty()$(.chain(self.$field.iter().map(ItemRef::$variant)))*
            }
            pub fn all_items_mut(&mut self) -> impl Iterator<Item = ItemRefMut<'_>> {
                std::iter::empty()$(.chain(self.$field.iter_mut().map(ItemRefMut::$variant)))*
            }
            /// Iterate over all the entries, whether the item was translated or not.
            pub fn all_slots_mut(
                &mut self,
            ) -> impl Iterator<Item = (ItemId, Result<ItemRefMut<'_>, &mut NotTranslated>)> {
                std::iter::empty()$(.chain(
                    self.$field
                        .iter_mut_slots_indexed()
                        .map(|(id, slot)| (ItemId::$variant(id), slot.map(ItemRefMut::$variant)))
                ))*
            }
        }
    };
}
mk_index_impls_and_fns!(
    TranslatedCrate.type_decls[TypeDeclId]: TypeDecl, Type,
    TranslatedCrate.trait_decls[TraitDeclId]: TraitDecl, TraitDecl,
    TranslatedCrate.trait_impls[TraitImplId]: TraitImpl, TraitImpl,
    TranslatedCrate.global_decls[GlobalDeclId]: GlobalDecl, Global,
    TranslatedCrate.fun_decls[FunDeclId]: FunDecl, Fun,
);
