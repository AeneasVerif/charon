//@ charon-args=--mir optimized --translate-track-caller --raw-consts
//@ rustc-args=-Zinline-mir
#![feature(core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::caller_location;
use std::panic::Location;

type Loc = &'static Location<'static>;

#[track_caller]
#[inline(always)]
fn tracked_inlined() -> Loc {
    caller_location()
}

#[inline(always)]
fn untracked_inlined() -> Loc {
    tracked_inlined()
}

#[track_caller]
fn tracked() -> (Loc, Loc) {
    (tracked_inlined(), untracked_inlined())
}
