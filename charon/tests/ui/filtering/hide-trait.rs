//@ charon-args=--hide-trait=crate::Element --hide-trait=crate::MaskElement
//! `Simd`, `Element` and `MaskElement` are mutually recursive, like the corresponding items of
//! `core::simd`. Hiding the two traits leaves a plain `Simd` type.

pub struct Simd<T: Element, const N: usize>([T; N]);

pub trait Element: Sized {
    type Mask: MaskElement;
}

pub trait MaskElement: Element {
    fn valid<const N: usize>(values: Simd<Self, N>) -> bool;
}

impl Element for u8 {
    type Mask = i8;
}

impl Element for i8 {
    type Mask = i8;
}

impl MaskElement for i8 {
    fn valid<const N: usize>(_: Simd<Self, N>) -> bool {
        true
    }
}

pub fn from_array<const N: usize>(array: [u8; N]) -> Simd<u8, N> {
    Simd(array)
}

pub fn as_array<T: Element, const N: usize>(simd: &Simd<T, N>) -> &[T; N] {
    &simd.0
}
