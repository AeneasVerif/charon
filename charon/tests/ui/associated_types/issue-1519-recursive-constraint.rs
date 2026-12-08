//@ charon-args=--lift-associated-types=*

pub trait HasAssoc {
    type Assoc;
}

pub struct NeedsAssoc<T: HasAssoc>(T);

pub fn constrained<T: HasAssoc<Assoc = NeedsAssoc<T>>>() {}
