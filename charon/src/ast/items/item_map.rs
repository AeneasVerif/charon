use derive_generic_visitor::{Drive, DriveMut, DriveTwo};
use index_vec::{Idx, IdxSliceIndex};
use itertools::Itertools;
use serde::{Deserialize, Serialize};
use serde_state::{DeserializeState, SerializeState};

use crate::ast::*;
use crate::ids::IndexMap;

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
