//@ known-failure
//! `Bar<T>` and `Bar<U>` coincide in `dyn Foo<u8, u8>`, but rustc still gives that type one
//! projection for each of them.
trait Bar<T> {
    type Item;
}
trait Foo<T, U>: Bar<T> + Bar<U> {}

impl Bar<u8> for () {
    type Item = u32;
}
impl Foo<u8, u8> for () {}

fn f() -> &'static dyn Foo<u8, u8, Item = u32> {
    &()
}
