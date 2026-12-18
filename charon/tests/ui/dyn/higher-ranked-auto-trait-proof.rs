struct S<'a>(&'a u8);
fn foo()
where
    for<'a> S<'a>: Send,
{
}
fn main() {
    foo();
}
