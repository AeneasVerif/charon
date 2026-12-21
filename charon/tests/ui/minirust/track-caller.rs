//@ output=run-with-minirust
//@ known-failure
//@ revisions=elaborated,optimized
//@[optimized] charon-args=--mir optimized
//@[optimized] rustc-args=-Zinline-mir
use std::panic::Location;

unsafe extern "Rust" {
    safe fn minirust_print(value: u32);
}

type Loc = &'static Location<'static>;

#[track_caller]
fn tracked() -> Loc {
    Location::caller()
}

#[track_caller]
fn tracked_nested() -> Loc {
    tracked()
}

trait Trait {
    #[track_caller]
    fn tracked_decl(&self) -> Loc;
    fn tracked_impl(&self) -> Loc;
}

impl Trait for () {
    fn tracked_decl(&self) -> Loc {
        Location::caller()
    }
    #[track_caller]
    fn tracked_impl(&self) -> Loc {
        Location::caller()
    }
}

fn generic<T: Trait>(x: &T) -> Loc {
    x.tracked_impl()
}

fn print(loc: Loc) {
    minirust_print(loc.line());
    minirust_print(loc.column());
}

fn main() {
    print(Location::caller());
    print(tracked());
    print(tracked_nested());
    print(().tracked_decl());
    print(().tracked_impl());
    print(generic(&()));
    let x: &dyn Trait = &();
    print(x.tracked_decl());
    print(x.tracked_impl());
    let f: fn() -> Loc = tracked;
    print(f());
}
