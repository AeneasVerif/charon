//@ charon-args=--lift-associated-types=*

pub trait First {
    type Assoc;
}

pub trait Second {
    type Assoc;
}

pub struct NeedsFirst<T: First>(T);
pub struct NeedsSecond<T: Second>(T);

impl First for () {
    type Assoc = NeedsSecond<()>;
}

impl Second for () {
    type Assoc = NeedsFirst<()>;
}
