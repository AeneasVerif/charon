//@ charon-args=--mir=promoted
#![feature(core_intrinsics)]
#![allow(internal_features)]
// We use `wrapping_add` as an indicator for what level this const is translated in:
// it remains a function in promoted MIR, but is inlined in elaborated MIR.
// We want to make sure that with `--mir promoted` we get promoted MIR.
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
