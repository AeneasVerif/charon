//! A vector with custom index types.
//!
//! This data-structure is mostly meant to be used with the index types defined
//! with [`crate::generate_index_type!`]: by using custom index types, we
//! leverage the type checker to prevent us from mixing them.

use index_vec::{Idx, IdxSliceIndex, IndexVec};
use itertools::Itertools;
use serde::{Deserialize, Serialize, Serializer};
use serde_state::{DeserializeState, SerializeState};
use std::{
    cmp::Ordering,
    iter::{FromIterator, IntoIterator},
    ops::{ControlFlow, Index, IndexMut},
};

use derive_generic_visitor::*;

/// Non-contiguous indexed vector.
/// To prevent accidental id reuse, the vector supports reserving a slot to be filled later. Use
/// `IndexVec` if this is not needed.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(feature = "charon_on_charon", charon::rename("IndexedMap"))]
pub struct IndexMap<I, T>
where
    I: Idx,
{
    vector: IndexVec<I, Option<T>>,
    /// The number of non-`None` elements.
    elem_count: usize,
}

impl<I, T> IndexMap<I, T>
where
    I: Idx,
{
    pub fn new() -> Self {
        IndexMap {
            vector: IndexVec::new(),
            elem_count: 0,
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        IndexMap {
            vector: IndexVec::with_capacity(capacity),
            elem_count: 0,
        }
    }

    pub fn get(&self, i: I) -> Option<&T> {
        self.vector.get(i).and_then(Option::as_ref)
    }

    pub fn get_mut(&mut self, i: I) -> Option<&mut T> {
        self.vector.get_mut(i).and_then(Option::as_mut)
    }

    pub fn is_empty(&self) -> bool {
        self.elem_count == 0
    }

    /// The number of elements stored in the vector.
    pub fn elem_count(&self) -> usize {
        self.elem_count
    }

    /// The number of slots allocated in the vector (empty or not).
    pub fn slot_count(&self) -> usize {
        self.vector.len()
    }

    /// The next id that would be assigned when pushing an element.
    pub fn next_id(&self) -> I {
        self.vector.next_idx()
    }
    /// Reserve a spot in the vector.
    pub fn reserve_slot(&mut self) -> I {
        // Push a `None` to ensure we don't reuse the id.
        self.vector.push(None)
    }
    /// Reserve `n` spots in the vector.
    pub fn reserve_slots(&mut self, n: usize) {
        self.vector.resize_with(self.vector.len() + n, || None);
    }
    /// Ensure there's a slot for this id.
    fn ensure_slot_for(&mut self, id: I) {
        if id.index() >= self.vector.len() {
            self.vector.resize_with(id.index() + 1, || None);
        }
    }

    /// Fill the reserved slot.
    pub fn set_slot(&mut self, id: I, x: T) {
        assert!(self.vector[id].is_none());
        self.vector[id] = Some(x);
        self.elem_count += 1;
    }
    /// Fill the given slot even if it hadn't been reserved before. Panics if the slot already has
    /// a value.
    pub fn set_slot_extend(&mut self, id: I, x: T) {
        self.ensure_slot_for(id);
        self.set_slot(id, x);
    }
    /// Fill the given slot even if it hadn't been reserved before. Returns the old value.
    pub fn insert(&mut self, id: I, x: T) -> Option<T> {
        self.ensure_slot_for(id);
        let old = self.vector[id].replace(x);
        if old.is_none() {
            self.elem_count += 1;
        }
        old
    }

    /// Remove the value from this slot, leaving other ids unchanged.
    pub fn remove(&mut self, id: I) -> Option<T> {
        if id.index() >= self.slot_count() {
            return None;
        }
        if self.vector[id].is_some() {
            self.elem_count -= 1;
        }
        self.vector[id].take()
    }

    /// Remove the value from this slot, shifting other ids as needed.
    pub fn remove_and_shift_ids(&mut self, id: I) -> Option<T> {
        if id.index() >= self.slot_count() {
            return None;
        }
        if self.vector[id].is_some() {
            self.elem_count -= 1;
        }
        self.vector.remove(id)
    }

    /// Remove the last slot.
    pub fn pop(&mut self) -> Option<T> {
        if self.vector.last().is_some() {
            self.elem_count -= 1;
        }
        self.vector.pop().flatten()
    }

    pub fn push(&mut self, x: T) -> I {
        self.elem_count += 1;
        self.vector.push(Some(x))
    }

    pub fn push_with(&mut self, f: impl FnOnce(I) -> T) -> I {
        let id = self.reserve_slot();
        let x = f(id);
        self.set_slot(id, x);
        id
    }

    pub fn extend_from_other(&mut self, other: Self) {
        self.vector.extend(other.vector);
        self.elem_count += other.elem_count;
    }
    pub fn clone_extend_from_other(&mut self, other: &Self)
    where
        T: Clone,
    {
        self.vector.extend_from_slice(&other.vector);
        self.elem_count += other.elem_count;
    }

    /// Insert a value at that index, shifting all the values with equal or larger indices.
    pub fn insert_and_shift_ids(&mut self, id: I, x: T) {
        self.elem_count += 1;
        self.vector.insert(id, Some(x))
    }

    /// Get a mutable reference into the ith element, inserting it if it is missing.
    pub fn get_or_insert_with(&mut self, id: I, f: impl FnOnce() -> T) -> &mut T {
        if self.get(id).is_none() {
            self.insert(id, f());
        }
        self.get_mut(id).unwrap()
    }

    /// Get a mutable reference into the ith element. If the vector is too short, extend it until
    /// it has enough elements. If the element doesn't exist, use the provided function to
    /// initialize it.
    pub fn get_or_insert_with_default(&mut self, id: I) -> &mut T
    where
        T: Default,
    {
        self.get_or_insert_with(id, Default::default)
    }

    /// Map each entry to a new one, keeping the same ids.
    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> IndexMap<I, U> {
        IndexMap {
            vector: self
                .vector
                .into_iter()
                .map(|x_opt| x_opt.map(&mut f))
                .collect(),
            elem_count: self.elem_count,
        }
    }

    /// Map each entry to a new one, keeping the same ids.
    pub fn map_ref<'a, U>(&'a self, mut f: impl FnMut(&'a T) -> U) -> IndexMap<I, U> {
        IndexMap {
            vector: self
                .vector
                .iter()
                .map(|x_opt| x_opt.as_ref().map(&mut f))
                .collect(),
            elem_count: self.elem_count,
        }
    }

    /// Map each entry to a new one, keeping the same ids.
    pub fn map_ref_mut<'a, U>(&'a mut self, mut f: impl FnMut(&'a mut T) -> U) -> IndexMap<I, U> {
        IndexMap {
            vector: self
                .vector
                .iter_mut()
                .map(|x_opt| x_opt.as_mut().map(&mut f))
                .collect(),
            elem_count: self.elem_count,
        }
    }

    /// Map each entry to a new one, keeping the same ids.
    pub fn map_indexed<U>(self, mut f: impl FnMut(I, T) -> U) -> IndexMap<I, U> {
        IndexMap {
            vector: self
                .vector
                .into_iter_enumerated()
                .map(|(i, x_opt)| x_opt.map(|x| f(i, x)))
                .collect(),
            elem_count: self.elem_count,
        }
    }

    /// Map each entry to a new one, keeping the same ids.
    pub fn map_ref_indexed<'a, U>(&'a self, mut f: impl FnMut(I, &'a T) -> U) -> IndexMap<I, U> {
        IndexMap {
            vector: self
                .vector
                .iter_enumerated()
                .map(|(i, x_opt)| x_opt.as_ref().map(|x| f(i, x)))
                .collect(),
            elem_count: self.elem_count,
        }
    }

    /// Map each entry to a new one, keeping the same ids. Includes empty slots.
    pub fn map_opt<U>(self, f: impl FnMut(Option<T>) -> Option<U>) -> IndexMap<I, U> {
        IndexMap {
            vector: self.vector.into_iter().map(f).collect(),
            elem_count: self.elem_count,
        }
    }

    /// Map each entry to a new one, keeping the same ids. Includes empty slots.
    pub fn map_ref_opt<'a, U>(
        &'a self,
        mut f: impl FnMut(Option<&'a T>) -> Option<U>,
    ) -> IndexMap<I, U> {
        let mut ret = IndexMap {
            vector: self.vector.iter().map(|x_opt| f(x_opt.as_ref())).collect(),
            elem_count: self.elem_count,
        };
        ret.elem_count = ret.iter().count();
        ret
    }

    /// Iter over the nonempty slots.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &T> + Clone {
        self.vector.iter().filter_map(|opt| opt.as_ref())
    }

    pub fn iter_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut T> {
        self.vector.iter_mut().filter_map(|opt| opt.as_mut())
    }

    pub fn iter_enumerated(&self) -> impl Iterator<Item = (I, &T)> {
        self.vector
            .iter_enumerated()
            .flat_map(|(i, opt)| Some((i, opt.as_ref()?)))
    }
    pub fn iter_indexed(&self) -> impl Iterator<Item = (I, &T)> {
        self.iter_enumerated()
    }
    pub fn iter_indexed_values(&self) -> impl Iterator<Item = (I, &T)> {
        self.iter_indexed()
    }

    pub fn iter_mut_enumerated(&mut self) -> impl Iterator<Item = (I, &mut T)> {
        self.vector
            .iter_mut_enumerated()
            .flat_map(|(i, opt)| Some((i, opt.as_mut()?)))
    }
    pub fn iter_mut_indexed(&mut self) -> impl Iterator<Item = (I, &mut T)> {
        self.iter_mut_enumerated()
    }

    pub fn into_iter_enumerated(self) -> impl Iterator<Item = (I, T)> {
        self.vector
            .into_iter_enumerated()
            .flat_map(|(i, opt)| Some((i, opt?)))
    }
    pub fn into_iter_indexed(self) -> impl Iterator<Item = (I, T)> {
        self.into_iter_enumerated()
    }
    pub fn into_iter_indexed_values(self) -> impl Iterator<Item = (I, T)> {
        self.into_iter_indexed()
    }

    /// Iterate over all slots, even empty ones.
    pub fn iter_all_slots(&self) -> impl Iterator<Item = &Option<T>> {
        self.vector.iter()
    }

    pub fn iter_enumerated_all_slots(&self) -> impl Iterator<Item = (I, &Option<T>)> {
        self.vector.iter_enumerated()
    }
    pub fn iter_indexed_all_slots(&self) -> impl Iterator<Item = (I, &Option<T>)> {
        self.iter_enumerated_all_slots()
    }

    pub fn iter_indices(&self) -> impl Iterator<Item = I> + '_ {
        // Reuse `iter_indexed` to filter only the filled indices.
        self.iter_indexed().map(|(id, _)| id)
    }

    pub fn all_indices(&self) -> impl Iterator<Item = I> + use<I, T> {
        self.vector.indices()
    }

    /// Remove matching items and return and iterator over the removed items. This is lazy: items
    /// are only removed as the iterator is consumed.
    pub fn extract<'a, F: FnMut(I, &mut T) -> bool>(
        &'a mut self,
        mut f: F,
    ) -> impl Iterator<Item = (I, T)> + use<'a, I, T, F> {
        let elem_count = &mut self.elem_count;
        self.vector
            .iter_mut_enumerated()
            .filter_map(move |(i, opt)| {
                if f(i, opt.as_mut()?) {
                    *elem_count -= 1;
                    let elem = opt.take()?;
                    Some((i, elem))
                } else {
                    None
                }
            })
    }

    /// Remove the elements that don't match the predicate.
    pub fn retain(&mut self, mut f: impl FnMut(I, &mut T) -> bool) {
        self.extract(|i, x| !f(i, x)).for_each(drop);
    }

    /// Like `Vec::clear`.
    pub fn clear(&mut self) {
        self.vector.clear();
        self.elem_count = 0;
    }
    /// Like `Vec::truncate`.
    pub fn truncate(&mut self, at: usize) {
        self.vector.truncate(at);
        self.elem_count = self.iter().count();
    }
    /// Like `Vec::split_off`.
    pub fn split_off(&mut self, at: usize) -> Self {
        let mut ret = Self {
            vector: self.vector.split_off(I::from_usize(at)),
            elem_count: 0,
        };
        self.elem_count = self.iter().count();
        ret.elem_count = ret.iter().count();
        ret
    }

    pub fn make_contiguous(self) -> crate::ids::IndexVec<I, T> {
        // Ensure that every slot is filled.
        assert_eq!(
            self.elem_count(),
            self.slot_count(),
            "`IndexMap` is not contiguous"
        );
        self.into_iter().collect()
    }
}

impl<I: Idx, T> Default for IndexMap<I, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<I: std::fmt::Debug, T: std::fmt::Debug> std::fmt::Debug for IndexMap<I, T>
where
    I: Idx,
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        <IndexVec<_, _> as std::fmt::Debug>::fmt(&self.vector, f)
    }
}

impl<I, R, T> Index<R> for IndexMap<I, T>
where
    I: Idx,
    R: IdxSliceIndex<I, Option<T>, Output = Option<T>>,
{
    type Output = T;
    #[track_caller]
    fn index(&self, index: R) -> &Self::Output {
        self.vector[index].as_ref().unwrap()
    }
}

impl<I, R, T> IndexMut<R> for IndexMap<I, T>
where
    I: Idx,
    R: IdxSliceIndex<I, Option<T>, Output = Option<T>>,
{
    #[track_caller]
    fn index_mut(&mut self, index: R) -> &mut Self::Output {
        self.vector[index].as_mut().unwrap()
    }
}

impl<'a, I, T> IntoIterator for &'a IndexMap<I, T>
where
    I: Idx,
{
    type Item = &'a T;
    type IntoIter = std::iter::FlatMap<
        <&'a index_vec::IndexVec<I, Option<T>> as IntoIterator>::IntoIter,
        Option<&'a T>,
        fn(&'a Option<T>) -> Option<&'a T>,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.vector.iter().flat_map(|opt| opt.as_ref())
    }
}

impl<'a, I, T> IntoIterator for &'a mut IndexMap<I, T>
where
    I: Idx,
{
    type Item = &'a mut T;
    type IntoIter = std::iter::FlatMap<
        <&'a mut index_vec::IndexVec<I, Option<T>> as IntoIterator>::IntoIter,
        Option<&'a mut T>,
        fn(&'a mut Option<T>) -> Option<&'a mut T>,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.vector.iter_mut().flat_map(|opt| opt.as_mut())
    }
}

impl<I, T> IntoIterator for IndexMap<I, T>
where
    I: Idx,
{
    type Item = T;
    type IntoIter =
        std::iter::Flatten<<index_vec::IndexVec<I, Option<T>> as IntoIterator>::IntoIter>;

    fn into_iter(self) -> Self::IntoIter {
        self.vector.into_iter().flatten()
    }
}

impl<I, T> FromIterator<T> for IndexMap<I, T>
where
    I: Idx,
{
    #[inline]
    fn from_iter<It: IntoIterator<Item = T>>(iter: It) -> IndexMap<I, T> {
        let mut elem_count = 0;
        let vector = IndexVec::from_iter(iter.into_iter().inspect(|_| elem_count += 1).map(Some));
        IndexMap { vector, elem_count }
    }
}

impl<I: Idx, T: Serialize> Serialize for IndexMap<I, T> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        self.vector.serialize(serializer)
    }
}

impl<I: Idx, State, T: SerializeState<State>> SerializeState<State> for IndexMap<I, T> {
    fn serialize_state<S>(&self, state: &State, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        self.vector.as_vec().serialize_state(state, serializer)
    }
}

impl<'de, I: Idx, T: Deserialize<'de>> Deserialize<'de> for IndexMap<I, T> {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let mut ret = Self {
            vector: Deserialize::deserialize(deserializer)?,
            elem_count: 0,
        };
        ret.elem_count = ret.iter().count();
        Ok(ret)
    }
}

impl<'de, I: Idx, State, T: DeserializeState<'de, State>> DeserializeState<'de, State>
    for IndexMap<I, T>
{
    fn deserialize_state<D>(state: &State, deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let vec: Vec<Option<_>> = DeserializeState::deserialize_state(state, deserializer)?;
        let mut ret = Self {
            vector: IndexVec::from(vec),
            elem_count: 0,
        };
        ret.elem_count = ret.iter().count();
        Ok(ret)
    }
}

impl<'s, I: Idx, T, V: Visit<'s, T>> Drive<'s, V> for IndexMap<I, T> {
    fn drive_inner(&'s self, v: &mut V) -> ControlFlow<V::Break> {
        for x in self {
            v.visit(x)?;
        }
        Continue(())
    }
}
impl<'s, I: Idx, T, V: VisitMut<'s, T>> DriveMut<'s, V> for IndexMap<I, T> {
    fn drive_inner_mut(&'s mut self, v: &mut V) -> ControlFlow<V::Break> {
        for x in self {
            v.visit(x)?;
        }
        Continue(())
    }
}
impl<'s, I: Idx, T, V: VisitTwo<'s, T, Break: OrdMismatch>> DriveTwo<'s, V> for IndexMap<I, T> {
    fn drive_two_inner(&'s self, other: &'s Self, v: &mut V) -> ControlFlow<V::Break> {
        use itertools::EitherOrBoth::*;
        for x in self.iter_enumerated().zip_longest(other.iter_enumerated()) {
            match x {
                Both((left_id, left), (right_id, right)) => {
                    V::Break::from_ordering(left_id.cmp(&right_id))?;
                    v.visit(left, right)?;
                }
                Left(_) => return V::Break::from_ordering(Ordering::Greater),
                Right(_) => return V::Break::from_ordering(Ordering::Less),
            }
        }
        Continue(())
    }
}
