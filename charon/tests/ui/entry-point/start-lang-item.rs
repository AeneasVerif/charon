//@ charon-args=--start-from-entry-point=lang_start
//@ rustc-args=--crate-type=bin -Cpanic=abort
#![feature(lang_items)]
#![no_std]

#[lang = "start"]
fn start<T>(_main: fn() -> T, _argc: isize, _argv: *const *const u8, _sigpipe: u8) -> isize {
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

fn main() {}
