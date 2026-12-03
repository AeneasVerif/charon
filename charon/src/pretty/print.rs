//! Pretty-print values, using `Pretty` and the `pretty!` macro.
//! Only a subset of Rust should be used here: no mutable state, and no loops. This ensures
//! that this code can be easily compiled into other languages, to share the printing code.
//! If a function needs unsupported features, implement it in `prim`; all target languages
//! will then have to implement a handwritten version of that same function.
use crate::pretty::formatter::{FmtCtx, Output};
pub use charon_pretty_macro::pretty;
use std::fmt::{self, Display};

pub mod prim;

/// A value that can be pretty-printed.
pub trait Pretty {
    /// Writes the value into `out`, in the context `c`.
    fn pretty(&self, c: &FmtCtx, out: &mut Output);

    /// Returns a value that implements `Display`. This allows the following:
    /// ```text
    ///     println!("{}", self.with_ctx(ctx));
    /// ```
    fn with_ctx<'a>(&'a self, c: &'a FmtCtx) -> impl Display + 'a {
        fmt::from_fn(move |f| Output::write_into(f, |out| self.pretty(c, out)))
    }

    fn to_string_with_ctx(&self, c: &FmtCtx) -> String {
        Output::render(|out| self.pretty(c, out))
    }
}
