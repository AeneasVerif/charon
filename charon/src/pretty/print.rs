//! Pretty-print values, using `Pretty` and the `pretty!` macro.
//! Only a subset of Rust should be used here: no mutable state, and no loops. This ensures
//! that this code can be easily compiled into other languages, to share the printing code.
//! If a function needs unsupported features, implement it in `prim`; all target languages
//! will then have to implement a handwritten version of that same function.
use crate::pretty::formatter::{FmtCtx, Output};
pub use charon_pretty_macro::pretty;

pub mod prim;

/// A value that can be pretty-printed.
pub trait Pretty {
    /// Writes the value into `out`, in the context `c`.
    fn pretty(&self, c: &FmtCtx, out: &mut Output);
}
