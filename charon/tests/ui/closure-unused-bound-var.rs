//@ known-failure
fn bar() {}

fn foo(x: &u8) {
    let f: for<'a> fn() = bar;
    let _c = || (x, f);
}
