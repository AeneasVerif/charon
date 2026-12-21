//! A crate may implement `Index` for arrays with an index type of its own. Indexing an array
//! by `usize` must still become a call to the `Index` implementation of `core`.
use std::ops::{Index, IndexMut};

pub struct Second;

impl<T> Index<Second> for [T; 2] {
    type Output = T;
    fn index(&self, _: Second) -> &T {
        &self[1]
    }
}

impl<T> IndexMut<Second> for [T; 2] {
    fn index_mut(&mut self, _: Second) -> &mut T {
        &mut self[1]
    }
}

pub fn read(a: &[u8; 4], i: usize) -> u8 {
    a[i]
}

pub fn write(a: &mut [u8; 4], i: usize) {
    a[i] = 0;
}

pub fn read_second(a: &[u8; 2]) -> u8 {
    a[Second]
}
