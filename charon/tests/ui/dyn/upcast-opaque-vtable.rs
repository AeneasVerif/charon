//@ known-failure
//@ charon-args=--opaque crate::opaque

trait Super {
    fn method(&self);
}
mod opaque {
    pub trait Sub: super::Super {}
}
fn upcast(x: &dyn opaque::Sub) -> &dyn Super {
    x
}
