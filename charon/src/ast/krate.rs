use std::fmt;

use derive_generic_visitor::{Drive, DriveMut, DriveTwo};
use index_vec::{Idx, IdxSliceIndex};
use itertools::Itertools;
use serde::{Deserialize, Serialize};
use serde_state::{DeserializeState, SerializeState};

use crate::ast::*;
use crate::formatter::{AstFormatter, FmtCtx, IntoFormatter};
use crate::ids::{IndexMap, IndexVec};
use crate::pretty::FmtWithCtx;
use crate::utils::serialize_map_to_array::SeqHashMapToArray;
use enum_as_inner::EnumAsInner;

/// A target triple, e.g. `x86_64-unknown-linux-gnu`.
pub type TargetTriple = String;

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
    #[serde(with = "SeqHashMapToArray::<TargetTriple, TargetInfo>")]
    pub target_information: SeqHashMap<TargetTriple, TargetInfo>,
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

#[derive(Debug, Default, Copy, Clone, PartialEq, Eq)]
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

/// Why an item that we registered wasn't translated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub enum NotTranslatedReason {
    /// Nothing needed the contents of this item.
    NotUsed,
    /// The item was excluded.
    Excluded,
    /// Translating the item failed.
    Error,
    /// A transformation pass removed the item.
    Removed,
}

/// An item that we registered but didn't translate.
#[derive(Debug, Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct NotTranslated {
    pub name: Name,
    #[serde_state(stateless)]
    pub reason: NotTranslatedReason,
}

/// The items of one kind, indexed by their id.
#[derive(Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct ItemMap<I: Idx, T>(IndexMap<I, Result<T, NotTranslated>>);

/// The kinds of items stored in an [`ItemMap`].
pub trait HasItemMeta {
    fn item_meta(&self) -> &ItemMeta;
    fn item_meta_mut(&mut self) -> &mut ItemMeta;
}
impl<I: Idx, T> Default for ItemMap<I, T> {
    fn default() -> Self {
        Self(IndexMap::default())
    }
}

impl<I: Idx, T: HasItemMeta> ItemMap<I, T> {
    /// Get the item with this id, if it was translated.
    pub fn get(&self, id: I) -> Option<&T> {
        self.0.get(id)?.as_ref().ok()
    }
    pub fn get_mut(&mut self, id: I) -> Option<&mut T> {
        self.0.get_mut(id)?.as_mut().ok()
    }

    /// Iterate over the translated items.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &T> + Clone {
        self.0.iter().filter_map(|x| x.as_ref().ok())
    }
    pub fn iter_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut T> {
        self.0.iter_mut().filter_map(|x| x.as_mut().ok())
    }
    pub fn iter_indexed(&self) -> impl Iterator<Item = (I, &T)> {
        self.0
            .iter_indexed()
            .filter_map(|(id, x)| Some((id, x.as_ref().ok()?)))
    }
    pub fn iter_mut_indexed(&mut self) -> impl Iterator<Item = (I, &mut T)> {
        self.0
            .iter_mut_indexed()
            .filter_map(|(id, x)| Some((id, x.as_mut().ok()?)))
    }
    pub fn reserve_slot(&mut self) -> I {
        self.0.reserve_slot()
    }
    /// Fill this slot with a translated item.
    pub fn set_slot(&mut self, id: I, item: T) {
        self.0.insert(id, Ok(item));
    }
    /// Record that the item with this id wasn't translated.
    pub fn set_not_translated(&mut self, id: I, name: Name, reason: NotTranslatedReason) {
        self.0.insert(id, Err(NotTranslated { name, reason }));
    }
    /// If the item with this id wasn't translated, record why.
    pub fn set_not_translated_reason(&mut self, id: I, reason: NotTranslatedReason) {
        if let Some(Err(not_translated)) = self.0.get_mut(id) {
            not_translated.reason = reason;
        }
    }
    pub fn push_with(&mut self, f: impl FnOnce(I) -> T) -> I {
        self.0.push_with(|id| Ok(f(id)))
    }
    /// Remove this item if it was translated, keeping its name.
    pub fn remove(&mut self, id: I) -> Option<T>
    where
        T: HasItemMeta,
    {
        let entry = self.0.get_mut(id)?;
        let name = entry.as_ref().ok()?.item_meta().name.clone();
        let reason = NotTranslatedReason::Removed;
        std::mem::replace(entry, Err(NotTranslated { name, reason })).ok()
    }
    /// Remove the translated items that match the predicate, keeping their names.
    pub fn extract(&mut self, mut f: impl FnMut(I, &mut T) -> bool) -> impl Iterator<Item = (I, T)>
    where
        T: HasItemMeta,
    {
        let ids = self
            .iter_mut_indexed()
            .filter_map(|(id, item)| f(id, item).then_some(id))
            .collect_vec();
        ids.into_iter().map(|id| (id, self.remove(id).unwrap()))
    }
    pub fn extend_from_other(&mut self, other: Self) {
        self.0.extend_from_other(other.0)
    }
    /// Remove all traces of the item with this id.
    pub fn remove_entry(&mut self, id: I) -> Option<Result<T, NotTranslated>> {
        self.0.remove(id)
    }

    /// Map each slot to a new value, keeping the same ids. `f` gets `None` for the empty slots and
    /// the items that weren't translated.
    pub fn map_ref_opt<'a, U>(
        &'a self,
        mut f: impl FnMut(Option<&'a T>) -> Option<U>,
    ) -> IndexMap<I, U> {
        self.0.map_ref_opt(|x| f(x.and_then(|x| x.as_ref().ok())))
    }

    /// The name of the item with this id, whether it was translated or not.
    pub fn name(&self, id: I) -> Option<&Name> {
        match self.0.get(id)? {
            Ok(item) => Some(&item.item_meta().name),
            Err(not_translated) => Some(&not_translated.name),
        }
    }
    pub fn name_mut(&mut self, id: I) -> Option<&mut Name> {
        match self.0.get_mut(id)? {
            Ok(item) => Some(&mut item.item_meta_mut().name),
            Err(not_translated) => Some(&mut not_translated.name),
        }
    }
    /// Iterate over the names of all the items, whether they were translated or not.
    pub fn iter_names(&self) -> impl Iterator<Item = (I, &Name)> {
        self.0.iter_indexed().map(|(id, entry)| match entry {
            Ok(item) => (id, &item.item_meta().name),
            Err(not_translated) => (id, &not_translated.name),
        })
    }
}

/// Gives access to all the slots, including empty ones and items that weren't translated.
impl<I: Idx, T> std::ops::Deref for ItemMap<I, T> {
    type Target = IndexMap<I, Result<T, NotTranslated>>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<'a, I: Idx, T: HasItemMeta> IntoIterator for &'a ItemMap<I, T> {
    type Item = &'a T;
    type IntoIter = Box<dyn DoubleEndedIterator<Item = &'a T> + 'a>;
    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}
impl<'a, I: Idx, T: HasItemMeta> IntoIterator for &'a mut ItemMap<I, T> {
    type Item = &'a mut T;
    type IntoIter = Box<dyn DoubleEndedIterator<Item = &'a mut T> + 'a>;
    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter_mut())
    }
}

impl<I, R, T> std::ops::Index<R> for ItemMap<I, T>
where
    I: Idx,
    R: IdxSliceIndex<
            I,
            Option<Result<T, NotTranslated>>,
            Output = Option<Result<T, NotTranslated>>,
        >,
{
    type Output = T;
    #[track_caller]
    fn index(&self, index: R) -> &T {
        self.0[index].as_ref().expect("item was not translated")
    }
}
impl<I, R, T> std::ops::IndexMut<R> for ItemMap<I, T>
where
    I: Idx,
    R: IdxSliceIndex<
            I,
            Option<Result<T, NotTranslated>>,
            Output = Option<Result<T, NotTranslated>>,
        >,
{
    #[track_caller]
    fn index_mut(&mut self, index: R) -> &mut T {
        self.0[index].as_mut().expect("item was not translated")
    }
}

impl TranslatedCrate {
    pub fn item_name(&self, id: impl Into<ItemId>) -> &Name {
        // `unwrap` is ok because we record the item name as soon as we create a new item id.
        self.get_item_name(id).unwrap()
    }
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
        self.fmt_with_ctx(fmt, f)
    }
}

impl<C: AstFormatter> FmtWithCtx<C> for TranslatedCrate {
    fn fmt_with_ctx(&self, fmt: &C, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(entry_point) = &self.entry_point {
            writeln!(f, "// Entry point: {}\n", entry_point.with_ctx(fmt))?
        }
        match &self.ordered_decls {
            None => {
                // We do simple: types, globals, traits, functions
                for d in &self.type_decls {
                    writeln!(f, "{}\n", d.with_ctx(fmt))?
                }
                for d in &self.global_decls {
                    writeln!(f, "{}\n", d.with_ctx(fmt))?
                }
                for d in &self.trait_decls {
                    writeln!(f, "{}\n", d.with_ctx(fmt))?
                }
                for d in &self.trait_impls {
                    writeln!(f, "{}\n", d.with_ctx(fmt))?
                }
                for d in &self.fun_decls {
                    writeln!(f, "{}\n", d.with_ctx(fmt))?
                }
            }
            Some(ordered_decls) => {
                for gr in ordered_decls {
                    for id in gr.get_ids() {
                        match self.get_item(id) {
                            Some(decl) => writeln!(f, "{}\n", decl.with_ctx(fmt))?,
                            None => {
                                let name = self.item_short_name(id).with_ctx(fmt);
                                writeln!(f, "Missing decl: {id:?} ({name})\n")?;
                            }
                        }
                    }
                }
            }
        }
        fmt::Result::Ok(())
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
            /// The name of the item with this id, whether it was translated or not.
            pub fn get_item_name(&self, id: impl Into<ItemId>) -> Option<&Name> {
                match id.into() {
                    $(ItemId::$variant(id) => self.$field.name(id),)*
                }
            }
            pub fn item_name_mut(&mut self, id: ItemId) -> Option<&mut Name> {
                match id {
                    $(ItemId::$variant(id) => self.$field.name_mut(id),)*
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

            /// Remove this item from the crate, including the name information about it.
            ///
            /// See also [`TranslatedCrate::remove_item_temporarily`].
            pub fn remove_item(&mut self, id: ItemId) -> Option<ItemByVal> {
                self.short_names.swap_remove(&id);
                match id {
                    $(ItemId::$variant(id) => self.$field.remove_entry(id)?.ok().map(ItemByVal::$variant),)*
                }
            }
            /// Record that the item with this id wasn't translated.
            pub fn set_not_translated(&mut self, id: ItemId, name: Name, reason: NotTranslatedReason) {
                match id {
                    $(ItemId::$variant(id) => self.$field.set_not_translated(id, name, reason),)*
                }
            }
            /// If the item with this id wasn't translated, record why.
            pub fn set_not_translated_reason(&mut self, id: ItemId, reason: NotTranslatedReason) {
                match id {
                    $(ItemId::$variant(id) => self.$field.set_not_translated_reason(id, reason),)*
                }
            }
            /// Remove this item from the crate without touching the name maps.
            /// Useful for modifying items whilst being able to access the rest of the crate.
            /// Put the item back using [`TranslatedCrate::put_item_back`].
            ///
            /// See also [`TranslatedCrate::remove_item`].
            pub fn remove_item_temporarily(&mut self, id: ItemId) -> Option<ItemByVal> {
                match id {
                    $(ItemId::$variant(id) => self.$field.remove(id).map(ItemByVal::$variant),)*
                }
            }
            /// Insert the item into the corresponding slot without recording its name in the name map.
            /// Only use if the item already has its name registered, e.g. if you got it using
            /// [`TranslatedCrate::remove_item_temporarily`].
            pub fn put_item_back(&mut self, id: ItemId, item: impl Into<ItemByVal>) {
                match (id, item.into()) {
                    $((ItemId::$variant(id), ItemByVal::$variant(decl)) => self.$field.set_slot(id, decl),)*
                    _ => panic!("the item doesn't have the kind of its id"),
                }
            }

            pub fn all_ids(&self) -> impl Iterator<Item = ItemId> + use<> {
                std::iter::empty()$(.chain(self.$field.all_indices().map(ItemId::$variant)))*
            }
            pub fn all_items(&self) -> impl Iterator<Item = ItemRef<'_>> {
                std::iter::empty()$(.chain(self.$field.iter().map(ItemRef::$variant)))*
            }
            pub fn all_items_mut(&mut self) -> impl Iterator<Item = ItemRefMut<'_>> {
                std::iter::empty()$(.chain(self.$field.iter_mut().map(ItemRefMut::$variant)))*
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
