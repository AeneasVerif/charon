//@ revisions=poly,mono
//@[mono] charon-args=--monomorphize
//@ charon-args=--include core::ops::function::FnAddr::addr
#![feature(fn_static)]
use std::ops::FnAddr;

fn foo() {}

pub fn addr(f: fn()) -> usize {
    f.addr()
}

pub fn item_addr() -> usize {
    foo.addr()
}
