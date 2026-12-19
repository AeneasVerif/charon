//@ known-panic
//@ charon-arg=--monomorphize-mut
//! The trait type constraints of `Tr` mention `Self`.
trait Base {
    type A;
}

trait Tr<T>: Base<A = T> + Iterator<Item = T> {}

fn uses_tr<'a, X: Tr<&'a mut u8>>(_x: X) {}
