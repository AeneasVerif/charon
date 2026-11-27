//@ revisions=poly,mono
//@ charon-args=--hide-marker-traits --hide-allocator
//@[mono] charon-args=--monomorphize
#![feature(unsized_fn_params)]
trait Super {
    fn method(&self);
    fn by_value(self);
}
trait Sub: Super {
    fn sub_method(&self);
}
trait SubSub: Sub {}

fn call_with_auto_trait(x: &(dyn Super + Send)) {
    x.method()
}
fn call_super_by_value(x: Box<dyn Sub>) {
    (*x).by_value()
}
fn upcast_nested(x: &dyn SubSub) -> &dyn Super {
    x
}
