use derive_generic_visitor::{Drive, DriveMut, DriveTwo};
use index_vec::{Idx, IdxSliceIndex};
use serde::{Deserialize, Serialize};
use serde_state::{DeserializeState, SerializeState};

use crate::ast::*;
use crate::ids::{IndexMap, IndexVec};

/// Why an item that we registered wasn't translated.
#[derive(Debug, Clone, PartialEq, Eq)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub enum NotTranslatedReason {
    /// Nothing needed the contents of this item.
    NotUsed,
    /// The item was excluded in the command-line options (see `--exclude`).
    Excluded,
    /// Translating the item failed.
    Error(Error),
    /// A transformation pass removed the item.
    Removed(RemovedCause),
}

/// Why a transformation pass removed an item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub enum RemovedCause {
    /// The function was inlined into its callers (see `inline_selected_functions`).
    Inlined,
    /// The anonymous constant was replaced by calls to its initializer function (see
    /// `anon_const_to_call`).
    ReplacedByInitializer,
    /// When merging several crates or targets into one, this item turned out to be a copy of
    /// another one, which we kept instead.
    Duplicate,
    /// After merging several crates or targets into one, nothing used this method anymore (see
    /// `remove_unmentioned_methods`).
    Unreachable,
    /// The item is temporarily taken out of the crate while a pass modifies it. It will be put
    /// back once the pass is done with it.
    BeingModified,
}

/// An item that we registered but didn't translate.
#[derive(Debug, Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct NotTranslated {
    pub name: Name,
    #[serde_state(stateless)]
    pub reason: NotTranslatedReason,
}

/// A map from item ids to the items themselves, or an error if the item was not translated.
#[derive(Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct ItemMap<I: Idx, T>(IndexVec<I, Result<T, NotTranslated>>);

/// Trait implemented by all our item kinds, for use in the methods of [`ItemMap`].
pub trait HasItemMeta {
    fn item_meta(&self) -> &ItemMeta;
    fn item_meta_mut(&mut self) -> &mut ItemMeta;
}

/// Methods on the entries of an [`ItemMap`].
pub trait ItemSlot {
    type Item;
    /// Get the name of this item.
    fn item_name(&self) -> &Name;
    fn item_name_mut(&mut self) -> &mut Name;
    /// Remove this item if it was translated.
    fn remove(&mut self, reason: NotTranslatedReason) -> Option<Self::Item>;
}

impl<T: HasItemMeta> ItemSlot for Result<T, NotTranslated> {
    type Item = T;
    fn item_name(&self) -> &Name {
        match self {
            Ok(item) => &item.item_meta().name,
            Err(not_translated) => &not_translated.name,
        }
    }
    fn item_name_mut(&mut self) -> &mut Name {
        match self {
            Ok(item) => &mut item.item_meta_mut().name,
            Err(not_translated) => &mut not_translated.name,
        }
    }
    fn remove(&mut self, reason: NotTranslatedReason) -> Option<T> {
        let name = self.as_ref().ok()?.item_meta().name.clone();
        std::mem::replace(self, Err(NotTranslated { name, reason })).ok()
    }
}

impl<I: Idx, T> Default for ItemMap<I, T> {
    fn default() -> Self {
        Self(IndexVec::default())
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
    pub fn get_slot(&self, id: I) -> Option<&Result<T, NotTranslated>> {
        self.0.get(id)
    }
    pub fn get_slot_mut(&mut self, id: I) -> Option<&mut Result<T, NotTranslated>> {
        self.0.get_mut(id)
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
            .iter_enumerated()
            .filter_map(|(id, x)| Some((id, x.as_ref().ok()?)))
    }
    pub fn iter_mut_indexed(&mut self) -> impl Iterator<Item = (I, &mut T)> {
        self.0
            .iter_mut_enumerated()
            .filter_map(|(id, x)| Some((id, x.as_mut().ok()?)))
    }
    /// Iterate over all the entries, regardless of it the item was translated.
    pub fn iter_mut_slots_indexed(
        &mut self,
    ) -> impl Iterator<Item = (I, Result<&mut T, &mut NotTranslated>)> {
        self.0.iter_mut_enumerated().map(|(id, x)| (id, x.as_mut()))
    }
    /// Add an entry for an item that isn't translated (yet).
    pub fn push_not_translated(&mut self, name: Name, reason: NotTranslatedReason) -> I {
        self.0.push(Err(NotTranslated { name, reason }))
    }
    /// Fill this slot with a translated item.
    pub fn set_slot(&mut self, id: I, item: T) {
        self.0[id] = Ok(item);
    }
    /// Record that the item with this id wasn't translated.
    pub fn set_not_translated(&mut self, id: I, name: Name, reason: NotTranslatedReason) {
        self.0[id] = Err(NotTranslated { name, reason });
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
    /// Remove this item if it was translated.
    pub fn remove(&mut self, id: I, reason: NotTranslatedReason) -> Option<T> {
        self.0.get_mut(id)?.remove(reason)
    }
    /// Remove the translated items that match the predicate.
    pub fn extract_if(
        &mut self,
        reason: NotTranslatedReason,
        mut f: impl FnMut(I, &mut T) -> bool,
    ) -> impl Iterator<Item = (I, T)> {
        self.0.iter_mut_enumerated().filter_map(move |(id, slot)| {
            let item = slot.as_mut().ok()?;
            f(id, item).then(|| (id, slot.remove(reason.clone()).unwrap()))
        })
    }
    pub fn extend_from_other(&mut self, other: Self) {
        self.0.extend(other.0)
    }

    /// Map each translated item to a new value, keeping the same ids.
    pub fn map_ref<'a, U>(&'a self, mut f: impl FnMut(&'a T) -> U) -> IndexMap<I, U> {
        let mut map = IndexMap::with_capacity(self.0.len());
        map.reserve_slots(self.0.len());
        for (id, item) in self.iter_indexed() {
            map.set_slot(id, f(item));
        }
        map
    }

    /// Iterate over the names of all the items, whether they were translated or not.
    pub fn iter_names(&self) -> impl Iterator<Item = (I, &Name)> {
        self.0
            .iter_enumerated()
            .map(|(id, slot)| (id, slot.item_name()))
    }
}

/// Gives access to all the slots, including empty ones and items that weren't translated.
impl<I: Idx, T> std::ops::Deref for ItemMap<I, T> {
    type Target = IndexVec<I, Result<T, NotTranslated>>;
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
    R: IdxSliceIndex<I, Result<T, NotTranslated>, Output = Result<T, NotTranslated>>,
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
    R: IdxSliceIndex<I, Result<T, NotTranslated>, Output = Result<T, NotTranslated>>,
{
    #[track_caller]
    fn index_mut(&mut self, index: R) -> &mut T {
        self.0[index].as_mut().expect("item was not translated")
    }
}
