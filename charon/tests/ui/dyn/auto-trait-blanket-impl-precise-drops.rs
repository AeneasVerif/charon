//@ charon-args=--precise-drops
#![feature(auto_traits)]
auto trait MyAuto {}
impl<T> MyAuto for T {}
