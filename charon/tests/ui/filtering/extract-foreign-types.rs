//@ aux-crate=extract-foreign-types-aux.rs
//@ charon-args=--extract-foreign-types --opaque=extract_foreign_types_aux::ExplicitOpaque
// `--extract-foreign-types` translates foreign struct/union fields even when private,
// while keeping foreign functions opaque and respecting explicit `--opaque` flags.
use extract_foreign_types_aux::*;

pub fn use_foreign() -> (PrivateFields, ExplicitOpaque) {
    make()
}
