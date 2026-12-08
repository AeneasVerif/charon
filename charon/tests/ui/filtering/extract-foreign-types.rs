//@ aux-crate=extract-foreign-types-aux.rs
//@ charon-args=--extract-foreign-types --opaque=extract_foreign_types_aux::ExplicitOpaque
use extract_foreign_types_aux::*;

pub fn use_foreign() -> (PrivateFields, ExplicitOpaque) {
    make()
}
