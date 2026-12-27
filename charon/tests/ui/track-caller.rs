//@ charon-args=--translate-track-caller --raw-consts
#![feature(core_intrinsics, closure_track_caller, stmt_expr_attributes)]
#![allow(internal_features)]
use std::intrinsics::caller_location;
use std::panic::Location;

type Loc = &'static Location<'static>;

#[track_caller]
fn tracked() -> Loc {
    caller_location()
}

#[track_caller]
fn tracked_nested() -> Loc {
    tracked()
}

unsafe extern "Rust" {
    #[track_caller]
    safe fn tracked_extern() -> Loc;
}

fn fn_ptrs() -> [fn() -> Loc; 2] {
    [tracked, tracked_extern]
}

trait Trait {
    #[track_caller]
    fn tracked_decl(&self) -> Loc;
    fn tracked_impl(&self) -> Loc;
}

impl Trait for () {
    fn tracked_decl(&self) -> Loc {
        caller_location()
    }
    #[track_caller]
    fn tracked_impl(&self) -> Loc {
        caller_location()
    }
}

fn generic<T: Trait>(x: &T) {
    x.tracked_decl();
    x.tracked_impl();
}

fn dynamic() {
    let x: &dyn Trait = &();
    x.tracked_decl();
    x.tracked_impl();
}

fn closure() {
    let c = #[track_caller]
    || caller_location();
    c();
    let _: fn() -> Loc = c;
    let _: &dyn Fn() -> Loc = &c;
}
