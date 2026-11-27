//! This module contains type definitions that have no equivalent in
//! Rustc.
mod full_def;
mod item_ref;
mod synthetic_items;
mod virtual_impls;

pub use full_def::*;
pub use item_ref::*;
pub use synthetic_items::*;
pub use virtual_impls::*;
