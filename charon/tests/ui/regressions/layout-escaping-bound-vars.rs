//@ charon-args=--collect-instantiated-layouts --print-layouts
// A method returning `Option<&dyn MyError>` desugars to `Option<&'a (dyn MyError + 'a)>`
// with a late-bound lifetime `'a`. Querying `tcx.layout_of` on a type with escaping bound vars
// used to ICE inside rustc's `Binder::dummy`.
pub trait MyError {
    fn source(&self) -> Option<&dyn MyError>;
}
