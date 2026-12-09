//@ charon-args=--opaque {crate::Mk<_>}::opaque
//@ charon-args=--opaque {crate::Mk<_>}::opaque_closure::{core::ops::function::FnOnce<_,_>}::call_once
//@ charon-args=--exclude {crate::Mk<_>}::excluded
//@ charon-args=--opaque {crate::Other<_>}::transparent
// The patterns can't contain spaces here, hence no `impl ... for ...` syntax.
//
// Each closure escapes, so its `call_once` method gets translated. It is a subitem of the method
// that defines the closure: a pattern for that method covers it.
pub struct Key {
    pub g: u32,
}

pub trait Mk {
    fn opaque(&self) -> impl FnOnce(u32) -> u32;
    fn opaque_closure(&self) -> impl FnOnce(u32) -> u32;
    fn excluded(&self) -> impl FnOnce(u32) -> u32;
    fn transparent(&self) -> impl FnOnce(u32) -> u32;
}

impl Mk for Key {
    // Opaque, with the `call_once` of its closure.
    fn opaque(&self) -> impl FnOnce(u32) -> u32 {
        let g = self.g;
        move |y| g + y
    }
    // Only the `call_once` of its closure is opaque.
    fn opaque_closure(&self) -> impl FnOnce(u32) -> u32 {
        let g = self.g;
        move |y| g + y
    }
    // Excluded, with the `call_once` of its closure.
    fn excluded(&self) -> impl FnOnce(u32) -> u32 {
        let g = self.g;
        move |y| g + y
    }
    // The pattern on `Other::transparent` matches nothing here.
    fn transparent(&self) -> impl FnOnce(u32) -> u32 {
        let g = self.g;
        move |y| g + y
    }
}

pub trait Other {
    fn transparent(&self) -> u32;
}

impl Other for Key {
    fn transparent(&self) -> u32 {
        self.g
    }
}

pub fn use_closures(k: &Key) -> u32 {
    k.opaque()(1) + k.opaque_closure()(2) + k.excluded()(3) + Mk::transparent(k)(4)
}
