//@ known-failure
//@ charon-args=--monomorphize --include=core::marker::Destruct
struct F<T: ?Sized> {
    a: u8,
    c: T,
}
fn main() {
    let x: &F<dyn Send> = &F { a: 0, c: 1i32 };
    let _ = core::mem::size_of_val(x);
}
