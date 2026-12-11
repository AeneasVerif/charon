//@ charon-arg=--start-from={impl crate::Type}::method
//@ charon-arg=--start-from={impl crate::Trait}
//@ charon-arg=--start-from={impl u8}::is_ascii
struct Type;
impl Type {
    fn method() {}
    fn other() {}
}

trait Trait {}
impl Trait for Type {}
