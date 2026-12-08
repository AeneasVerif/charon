//@ charon-args=--lift-associated-types=*

pub trait HasAssoc {
    type Assoc;
}

pub struct Forward<T>(T);

impl<T: HasAssoc> HasAssoc for Forward<T> {
    type Assoc = Option<T::Assoc>;
}

pub trait HasGat {
    type Assoc;
    type Gat<T>;
}

impl<I: HasGat> HasGat for Forward<I> {
    type Assoc = Option<I::Gat<()>>;
    type Gat<T> = I::Gat<T>;
}
