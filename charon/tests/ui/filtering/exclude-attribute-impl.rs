//! Trait impls excluded with `#[charon::exclude]` are removed from the output, but references to
//! them should still print a readable name.
pub trait Trait {}

#[charon::exclude]
impl Trait for u32 {}

#[charon::exclude]
impl<T> Trait for [T; 1] {}

pub struct Wrapper<T: Trait>(T);

#[charon::opaque]
pub fn foo(_: Wrapper<u32>, _: Wrapper<[u8; 1]>) {}
