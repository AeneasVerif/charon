//@ charon-args=--mir=elaborated
#![feature(core_intrinsics)]
#![allow(internal_features)]
// The promoted can't be evaluated generically, so we translate its body. 
// It must be elaborated MIR: the intrinsic call should be lowered.
struct S<T>(T);
impl<T> S<T> {
    const X: usize = *&std::intrinsics::wrapping_add(size_of::<T>(), 1);
}
