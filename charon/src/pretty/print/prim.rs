//! The primitives of the pretty-printer: each target language implements them by hand.
use super::Pretty;
use crate::ast::*;
use crate::pretty::formatter::{AstFormatter, FmtCtx, Output};
use std::borrow::Cow;

impl FmtCtx<'_> {
    /// Writes `f(x)` for each element `x` of `xs`, separated by `sep`.
    pub fn join_with<X>(
        &self,
        out: &mut Output,
        xs: impl IntoIterator<Item = X>,
        sep: &str,
        f: impl Fn(&FmtCtx<'_>, &mut Output<'_>, X),
    ) {
        for (i, x) in xs.into_iter().enumerate() {
            if i > 0 {
                out.write_str(sep);
            }
            f(self, out, x);
        }
    }

    pub fn list<'x, T: Pretty + ?Sized + 'x>(
        &self,
        out: &mut Output,
        sep: &str,
        xs: impl IntoIterator<Item = &'x T>,
    ) {
        self.join_with(out, xs, sep, |c, out, x| x.pretty(c, out))
    }

    /// Writes what `print` writes, as a Rust string literal.
    pub fn quoted(&self, out: &mut Output, print: impl FnOnce(&FmtCtx, &mut Output)) {
        let text = Output::render(|out| print(self, out));
        write!(out, "{text:?}")
    }

    /// The context inside the binder of `params`.
    pub fn push_params<'a>(&'a self, params: &'a GenericParams) -> FmtCtx<'a> {
        self.push_binder(Cow::Borrowed(params))
    }

    /// The context inside the binder of `params`, with all its parameters printed as `_`.
    pub fn push_anonymized_params(&self, params: &GenericParams) -> FmtCtx<'_> {
        let underscore = "_".to_string();
        let params = GenericParams {
            regions: params.regions.map_ref(|x| RegionParam {
                name: Some(underscore.clone()),
                ..*x
            }),
            types: params.types.map_ref(|x| TypeParam {
                name: underscore.clone(),
                ..*x
            }),
            const_generics: params.const_generics.map_ref(|x| ConstGenericParam {
                name: underscore.clone(),
                ty: x.ty.clone(),
                index: x.index,
            }),
            trait_clauses: params.trait_clauses.clone(),
            ..GenericParams::empty()
        };
        self.push_binder(Cow::Owned(params))
    }
}

/// `x` in hexadecimal, e.g. `0x2a`.
pub fn hex_byte(x: u8) -> String {
    format!("{x:#04x}")
}

/// The character as it is written in a Rust character literal.
pub fn escape_char(c: char) -> String {
    c.escape_debug().to_string()
}

/// The string as it is written in a Rust string literal.
pub fn escape_str(s: &str) -> String {
    s.replace("\\", "\\\\").replace("\n", "\\n")
}

impl Pretty for str {
    fn pretty(&self, _c: &FmtCtx, out: &mut Output) {
        out.write_str(self)
    }
}

impl Pretty for String {
    fn pretty(&self, _c: &FmtCtx, out: &mut Output) {
        out.write_str(self)
    }
}

impl Pretty for () {
    fn pretty(&self, _c: &FmtCtx, _out: &mut Output) {}
}

impl<T: Pretty + ?Sized> Pretty for &T {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        (**self).pretty(c, out)
    }
}

/// Types that are printed by their `Display` impl.
macro_rules! pretty_via_display {
    ($($ty:ty),*) => {
        $(impl Pretty for $ty {
            fn pretty(&self, _c: &FmtCtx, out: &mut Output) {
                write!(out, "{self}")
            }
        })*
    };
}
pretty_via_display!(bool, char, u8, u16, u64, u128, usize, i128);

impl Pretty for ustr::Ustr {
    fn pretty(&self, _c: &FmtCtx, out: &mut Output) {
        out.write_str(self.as_str())
    }
}

impl Pretty for from_rustc::LangItem {
    fn pretty(&self, _c: &FmtCtx, out: &mut Output) {
        write!(out, "{self:?}")
    }
}
