//@ charon-args=--monomorphize
trait Foo {
    extern "C" fn f(&self);
}
impl Foo for () {
    extern "C" fn f(&self) {}
}
fn main() {
    let x: &dyn Foo = &();
    x.f();
}
