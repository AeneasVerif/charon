//@ charon-arg=--start-from={crate::Trait<crate::Type>}::method
//@ charon-arg=--start-from={crate::Type}::inherent_method
//@ charon-arg=--start-from={u32}::wrapping_add
// `{Trait<Ty>}` is a shorthand for `{impl Trait for Ty}`, and `{Ty}` names the inherent impls of `Ty`.

struct Type;
impl Type {
    fn inherent_method() {}
    fn dont_translate() {}
}

struct Other;
impl Other {
    fn inherent_method() {}
}

trait Trait {
    fn method();
}
impl Trait for Type {
    fn method() {}
}
impl Trait for Other {
    fn method() {}
}
