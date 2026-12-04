//@ revisions=poly,mono
//@ charon-args=--precise-drops --desugar-drops --hide-marker-traits --hide-allocator
//@ charon-args=--include core::ptr::drop_in_place
//@[mono] charon-args=--monomorphize
trait Super {}
trait Sub: Super {}

struct A(dyn Super + Send);
struct B(dyn Sub + Send);
struct C(dyn Sub);

unsafe fn f(a: *mut A, b: *mut B, c: *mut C) {
    std::ptr::drop_in_place(a);
    std::ptr::drop_in_place(b);
    std::ptr::drop_in_place(c);
}
