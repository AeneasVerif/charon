#![feature(trait_alias)]
trait Borrowed<'a, 'b> {}
impl<'a, 'b> Borrowed<'a, 'b> for () {}

trait Alias<'a> = for<'b> Borrowed<'a, 'b>;

fn test() -> &'static dyn for<'a> Alias<'a> {
    &()
}

trait Sub: for<'a> Alias<'a> {}
impl Sub for () {}

fn test_supertrait() -> &'static dyn Sub {
    &()
}
