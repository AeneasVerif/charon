//@ revisions=missing,used
//@ known-failure
//@[missing] charon-args=--hide-trait=crate::Missing --hide-trait=missing_crate::Trait
//@[used] charon-args=--hide-trait=crate::Element
pub trait Element: Clone {
    fn zero() -> Self;
}

fn uses_method<T: Element>() -> T {
    T::zero()
}

fn uses_supertrait<T: Element>(x: &T) -> T {
    x.clone()
}
