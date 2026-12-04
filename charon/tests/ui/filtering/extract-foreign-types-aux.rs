//@ ignore
#![allow(dead_code)]

pub struct PrivateFields {
    a: u32,
    b: u8,
}

pub struct ExplicitOpaque {
    a: u32,
}

pub fn make() -> (PrivateFields, ExplicitOpaque) {
    (PrivateFields { a: 1, b: 2 }, ExplicitOpaque { a: 3 })
}
