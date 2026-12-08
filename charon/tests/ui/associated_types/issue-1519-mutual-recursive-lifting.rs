//@ charon-args=--lift-associated-types=*

pub trait HasAssoc {
    type Assoc;
}

pub struct NeedsAssoc<T: HasAssoc>(T);

impl HasAssoc for () {
    type Assoc = NeedsAssoc<u8>;
}

impl HasAssoc for u8 {
    type Assoc = NeedsAssoc<()>;
}
