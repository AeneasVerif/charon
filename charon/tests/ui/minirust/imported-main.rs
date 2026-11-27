//@ output=run-with-minirust
//@ known-failure

unsafe extern "Rust" {
    safe fn minirust_print(value: u32);
}

mod foo {
    pub fn bar() {
        super::minirust_print(42);
    }
}

use foo::bar as main;
