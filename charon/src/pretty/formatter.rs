use rustc_hash::FxHashMap as HashMap;
use std::borrow::Cow;
use std::fmt;

use crate::ast::*;
use crate::ids::IndexVec;
use crate::pretty::Pretty;
use crate::utils::TAB_INCR;

pub trait IntoFormatter {
    type C;
    fn into_fmt(self) -> Self::C;
}

/// Context for formatting.
#[derive(Default)]
pub struct FmtCtx<'a> {
    pub translated: Option<&'a TranslatedCrate>,
    pub include_layouts: bool,
    pub include_safety: bool,
    pub hide_storage_statements: bool,
    pub current_type: Option<TypeDeclId>,
    /// Generics form a stack, where each binder introduces a new level. For DeBruijn indices to
    /// work, we keep the innermost parameters at the start of the vector.
    pub generics: BindingStack<Cow<'a, GenericParams>>,
    pub local_names: Option<Cow<'a, IndexVec<LocalId, String>>>,
    pub indent_level: usize,
    pub line_prefix: &'a str,
}

/// Where the printers write.
/// Errors are handled implicitly to make the printer code simpler.
pub struct Output<'a> {
    out: &'a mut dyn fmt::Write,
    result: fmt::Result,
}

impl<'a> Output<'a> {
    /// Writes the output of `print` into `out`.
    pub fn write_into(
        out: &'a mut dyn fmt::Write,
        print: impl FnOnce(&mut Output<'_>),
    ) -> fmt::Result {
        let mut out = Output {
            out,
            result: Ok(()),
        };
        print(&mut out);
        out.result
    }

    pub fn render(print: impl FnOnce(&mut Output<'_>)) -> String {
        let mut text = String::new();
        let _ = Output::write_into(&mut text, print);
        text
    }

    pub fn write_str(&mut self, s: &str) {
        if self.result.is_ok() {
            self.result = self.out.write_str(s);
        }
    }

    pub fn write_fmt(&mut self, args: fmt::Arguments<'_>) {
        if self.result.is_ok() {
            self.result = self.out.write_fmt(args);
        }
    }
}

impl<'c> FmtCtx<'c> {
    pub fn get_crate(&self) -> Option<&'c TranslatedCrate> {
        self.translated
    }

    pub fn include_layouts(&self) -> bool {
        self.include_layouts
    }
    pub fn include_safety(&self) -> bool {
        self.include_safety
    }
    pub fn hide_storage_statements(&self) -> bool {
        self.hide_storage_statements
    }

    pub fn no_generics<'a>(&'a self) -> FmtCtx<'a> {
        FmtCtx {
            generics: BindingStack::empty(),
            ..self.reborrow()
        }
    }
    pub fn set_generics<'a>(&'a self, generics: &'a GenericParams) -> FmtCtx<'a> {
        FmtCtx {
            generics: BindingStack::new(Cow::Borrowed(generics)),
            ..self.reborrow()
        }
    }
    pub fn set_current_type<'a>(&'a self, type_id: TypeDeclId) -> FmtCtx<'a> {
        FmtCtx {
            current_type: Some(type_id),
            ..self.reborrow()
        }
    }
    pub fn set_locals<'a>(&'a self, locals: &'a Locals) -> FmtCtx<'a> {
        FmtCtx {
            local_names: Some(Cow::Owned(compute_local_names(locals))),
            ..self.reborrow()
        }
    }
    pub fn push_binder<'a>(&'a self, new_params: Cow<'a, GenericParams>) -> FmtCtx<'a> {
        let mut ret = self.reborrow();
        ret.generics.push(new_params);
        ret
    }
    pub fn push_bound_regions<'a>(
        &'a self,
        regions: &'a IndexVec<RegionId, RegionParam>,
    ) -> FmtCtx<'a> {
        self.push_binder(Cow::Owned(GenericParams {
            regions: regions.clone(),
            ..Default::default()
        }))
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
    /// Return the depth of binders we're under.
    pub fn binder_depth(&self) -> usize {
        self.generics.len()
    }

    pub fn increase_indent<'a>(&'a self) -> FmtCtx<'a> {
        FmtCtx {
            indent_level: self.indent_level + 1,
            ..self.reborrow()
        }
    }

    pub fn set_line_prefix<'a>(&'a self, line_prefix: &'a str) -> FmtCtx<'a> {
        FmtCtx {
            line_prefix,
            ..self.reborrow()
        }
    }

    /// Starts a new line in `out`, with the context's line prefix and current indentation.
    pub fn newline(&self, out: &mut Output) {
        out.write_str("\n");
        out.write_str(self.line_prefix);
        for _ in 0..self.indent_level {
            out.write_str(TAB_INCR);
        }
    }

    pub fn local_name(&self, id: LocalId) -> Option<&str> {
        Some(&self.local_names.as_ref()?[id])
    }

    pub fn current_variant_name(&self, out: &mut Output, variant_id: VariantId) {
        match self.current_type {
            Some(type_id) => self.enum_variant_name(out, type_id, variant_id),
            None => write!(out, "{variant_id}"),
        }
    }

    pub fn current_field_name(&self, out: &mut Output, variant_id: VariantId, field_id: FieldId) {
        match self.current_type {
            Some(type_id) => self.field_name(out, type_id, Some(variant_id), field_id),
            None => write!(out, "{field_id}"),
        }
    }

    /// The parameter that `var` refers to along with it's index and depth.
    pub fn bound_param<'p, Id: Copy, Param>(
        &'p self,
        var: DeBruijnVar<Id>,
        find: impl Fn(&'p GenericParams, Id) -> Option<&'p Param>,
    ) -> Option<(&'p Param, Id, usize)> {
        if self.generics.is_empty() {
            return None;
        }
        let (dbid, varid) = self.generics.as_bound_var_with_outermost_free(var);
        let param = find(self.generics.get(dbid)?, varid)?;
        Some((param, varid, self.generics.depth().index() - dbid.index()))
    }

    pub fn new() -> Self {
        FmtCtx::default()
    }

    pub fn get_item(&self, id: ItemId) -> Result<ItemRef<'_>, Option<&Name>> {
        let Some(translated) = &self.translated else {
            return Err(None);
        };
        translated
            .get_item(id)
            .ok_or_else(|| Some(translated.item_short_name(id)))
    }

    /// Print the whole definition.
    pub fn format_decl_id(&self, id: impl Into<ItemId>) -> String {
        let id = id.into();
        match self.get_item(id) {
            Ok(d) => d.to_string_with_ctx(self),
            Err(opt_name) => {
                let opt_name = opt_name
                    .map(|n| format!(" ({})", n.with_ctx(self)))
                    .unwrap_or_default();
                format!("Missing decl: {id:?}{opt_name}")
            }
        }
    }

    fn reborrow<'b>(&'b self) -> FmtCtx<'b> {
        FmtCtx {
            translated: self.translated,
            include_layouts: self.include_layouts,
            include_safety: self.include_safety,
            hide_storage_statements: self.hide_storage_statements,
            current_type: self.current_type,
            // Reborrow as `Cow::Borrowed` so a `Cow::Owned` binder is not deep-cloned.
            generics: self.generics.map_ref(|g| Cow::Borrowed(g.as_ref())),
            local_names: self.local_names.as_deref().map(Cow::Borrowed),
            indent_level: self.indent_level,
            line_prefix: self.line_prefix,
        }
    }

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

/// Compute a unique name for each local.
pub fn compute_local_names(locals: &Locals) -> IndexVec<LocalId, String> {
    let mut local_names = locals.locals.map_ref(|local| {
        format!(
            "{}_{}",
            local.name.as_deref().unwrap_or_default(),
            local.index
        )
    });

    let mut name_counts = HashMap::<String, usize>::default();
    for local in &locals.locals {
        *name_counts
            .entry(local_names[local.index].clone())
            .or_default() += 1;
        if let Some(name) = &local.name {
            *name_counts.entry(name.clone()).or_default() += 1;
        }
    }

    for (id, local) in locals.locals.iter_enumerated() {
        if let Some(name) = &local.name
            && !name.is_empty()
            && name_counts[name] == 1
        {
            local_names[id] = name.clone();
        }
    }
    local_names
}
