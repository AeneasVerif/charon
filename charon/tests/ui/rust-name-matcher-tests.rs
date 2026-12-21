//@ no-default-options
//@ charon-args=--hide-allocator
//@ charon-args=--treat-box-as-builtin
//@ charon-args=--ops-to-function-calls
//@ charon-args=--index-to-function-calls
//@ charon-args=--unbind-item-vars
#![feature(register_tool)]
#![register_tool(pattern)]
mod foo {
    #[pattern::fail("test_crate::foo::bar::_")]
    #[pattern::pass("test_crate::foo::bar")]
    #[pattern::pass("test_crate::foo::_")]
    #[pattern::pass("test_crate::foo")]
    #[pattern::pass("test_crate")]
    #[pattern::pass("test_crate::_")]
    #[pattern::pass("test_crate::_::bar")]
    #[pattern::fail("test_crate::_::lsdkfjs")]
    #[pattern::pass("crate::foo::bar")]
    #[pattern::fail("foo::bar")]
    fn bar() {}
}

#[pattern::pass("test_crate::Trait")]
#[pattern::fail("test_crate::Trait<_>")]
#[pattern::pass("test_crate::Trait<_, _>")]
trait Trait<T> {
    #[pattern::pass("test_crate::Trait::method")]
    #[pattern::pass("test_crate::Trait<_>::method")]
    fn method<U>();
}

#[pattern::pass("test_crate::{impl test_crate::Trait<_> for _}")]
#[pattern::pass("_::{impl test_crate::Trait<_> for _}")]
#[pattern::pass("*::{impl test_crate::Trait<_> for _}")]
#[pattern::pass("{impl test_crate::Trait<_> for _}")]
#[pattern::pass("test_crate::{impl test_crate::Trait<_, _>}")]
#[pattern::fail("test_crate::{impl test_crate::Trait<_>}")]
#[pattern::fail("test_crate::{impl test_crate::Trait<_, _> for _}")]
#[pattern::pass(
    "test_crate::{impl test_crate::Trait<core::option::Option<_>> for alloc::boxed::Box<_>}"
)]
#[pattern::pass(
    "test_crate::{impl test_crate::Trait<alloc::boxed::Box<_>, core::option::Option<_>>}"
)]
#[pattern::pass(
    "test_crate::{impl test_crate::Trait<core::option::Option<_>> for alloc::boxed::Box<_>}"
)]
#[pattern::fail("test_crate::{impl test_crate::Trait<Option<_>> for alloc::boxed::Box<_>}")]
#[pattern::fail("test_crate::{impl test_crate::Trait<FooBar<_>> for alloc::boxed::Box<_>}")]
#[pattern::fail("test_crate::{impl test_crate::Trait<core::option::Option<_>> for FooBar<_>}")]
#[pattern::fail("test_crate::{impl Trait<_> for _}")]
#[pattern::fail("test_crate::{impl test_crate::OtherTrait<_> for _}")]
#[pattern::fail("test_crate::Trait<_>")]
impl<T> Trait<Option<T>> for Box<T> {
    #[pattern::pass("test_crate::{impl test_crate::Trait<_> for _}::method")]
    #[pattern::pass("{impl test_crate::Trait<_> for _}::method")]
    #[pattern::pass("test_crate::{impl test_crate::Trait<_> for _}::_")]
    #[pattern::pass("test_crate::{impl test_crate::Trait<_> for _}")]
    #[pattern::pass("test_crate::{impl test_crate::Trait<_, _>}"::method)]
    #[pattern::fail("test_crate::Trait<_>::method")]
    fn method<U>() {}
}

#[pattern::pass("test_crate::{impl test_crate::Trait<_> for Slice<_>}")]
impl<T> Trait<T> for [T] {
    fn method<U>() {}
}

#[pattern::pass("test_crate::{impl test_crate::Trait<_> for &Slice<_>}")]
impl<T> Trait<T> for &[T] {
    fn method<U>() {}
}

#[pattern::pass("test_crate::{impl test_crate::Trait<_> for usize}")]
#[pattern::fail("test_crate::{impl test_crate::Trait<_> for bool}")]
impl Trait<bool> for usize {
    fn method<U>() {}
}

struct Generic<T> {
    value: T,
}

impl<T> Generic<T> {
    #[pattern::pass("test_crate::_::new")]
    #[pattern::pass("_::_::new")]
    #[pattern::pass("test_crate::{impl test_crate::Generic<_>}::new")]
    #[pattern::pass("{impl test_crate::Generic<_>}::new")]
    #[pattern::pass("{impl test_crate::Generic}::new")]
    #[pattern::fail("{impl test_crate::Generic<usize>}::new")]
    #[pattern::fail("{impl test_crate::Trait<_> for test_crate::Generic<_>}::new")]
    fn new(value: T) -> Self {
        Self { value }
    }

    #[pattern::pass("test_crate::_::get")]
    fn get(&self) -> &T {
        &self.value
    }
}

#[pattern::pass("test_crate::use_generic")]
fn use_generic() {
    let _int_generic = Generic::new(42i32);
    let _str_generic = Generic::new("hello");
    let _ = _int_generic.get();
}

trait Outer {
    fn outer();
}

trait Inner {
    fn inner();
}

#[pattern::pass("test_crate::{impl test_crate::Outer for ()}")]
#[pattern::fail("test_crate::{impl test_crate::Outer for (_)}")]
#[pattern::fail("test_crate::{impl test_crate::Outer for (_, _)}")]
impl Outer for () {
    fn outer() {
        struct Local;
        // The name of `inner` contains two impls.
        impl Inner for Local {
            #[pattern::pass("{impl test_crate::Inner for _}::inner")]
            #[pattern::pass("{impl test_crate::Inner for _}")]
            #[pattern::pass("{impl test_crate::Outer for _}::outer")]
            #[pattern::pass("{impl test_crate::Outer for _}")]
            #[pattern::pass("{impl test_crate::Outer for _}::outer::{impl test_crate::Inner for _}::inner")]
            #[pattern::pass("{impl test_crate::Outer for _}::outer::_::inner")]
            #[pattern::fail("{impl test_crate::Outer for _}::inner")]
            #[pattern::fail("{impl test_crate::Inner for _}::outer")]
            #[pattern::fail("{impl test_crate::Outer for _}::{impl test_crate::Inner for _}")]
            #[pattern::fail("{impl test_crate::Trait<_> for _}::outer")]
            fn inner() {}
        }
    }
}
