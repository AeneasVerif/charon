//@ charon-args=--start-from=crate::dup
//! The derived `Clone` of a recursive type clones a `Box<Term>` with the impl being derived. When
//! the start items only call the method `clone` directly, the method is the only item that
//! mentions the impl: the impl must still be translated and ordered.
#[derive(Clone)]
pub enum Term {
    Name(u64),
    Pair(Box<Term>, Box<Term>),
}

pub fn dup(t: &Term) -> Term {
    t.clone()
}
