//@ rustc-args=--crate-type=bin
mod foo {
    pub fn bar() {}
}

use foo::bar as main;
