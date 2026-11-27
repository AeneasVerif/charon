//@ charon-args=--mir=promoted
#![feature(core_intrinsics)]
#![allow(internal_features)]
// Matching on `X` evaluates it, which steals its promoted MIR before we translate it! 
// We want it at the right level, where the intrinsic call isn't lowered.
struct S<T>(T);
impl<T> S<T> {
    const X: usize = *&std::intrinsics::wrapping_add(size_of::<T>(), 1);
}
fn f(x: usize) {
    match x {
        S::<u8>::X => {}
        _ => {}
    }
}
