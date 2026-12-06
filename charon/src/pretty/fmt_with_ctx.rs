//! Utilities for pretty-printing (u)llbc.
use crate::{
    ast,
    formatter::*,
    ids::{Idx, IndexVec},
    llbc_ast::{self as llbc, *},
    pretty::print::{
        Pretty, pretty,
        prim::{escape_char, escape_str, hex_byte},
    },
    transform::utils::GenericsSource,
    ullbc_ast::{self as ullbc, *},
};
use itertools::Itertools;
use std::fmt::{self, Debug, Display};

pub struct WithCtx<'a, C, T: ?Sized> {
    val: &'a T,
    ctx: &'a C,
}

impl<'a, C, T: ?Sized> Display for WithCtx<'a, C, T>
where
    T: FmtWithCtx<C>,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.val.fmt_with_ctx(self.ctx, f)
    }
}

/// Format the AST type as a string.
pub trait FmtWithCtx<C> {
    fn fmt_with_ctx(&self, ctx: &C, f: &mut fmt::Formatter<'_>) -> fmt::Result;

    /// Returns a struct that implements `Display`. This allows the following:
    /// ```text
    ///     println!("{}", self.with_ctx(ctx));
    /// ```
    fn with_ctx<'a>(&'a self, ctx: &'a C) -> WithCtx<'a, C, Self> {
        WithCtx { val: self, ctx }
    }

    fn to_string_with_ctx(&self, ctx: &C) -> String {
        self.with_ctx(ctx).to_string()
    }
}

impl<C: AstFormatter, T: Pretty + ?Sized> FmtWithCtx<C> for T {
    fn fmt_with_ctx(&self, ctx: &C, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Output::write_into(f, |out| self.pretty(&ctx.fmt_ctx(), out))
    }
}

macro_rules! impl_display_via_ctx {
    ($ty:ty) => {
        impl Display for $ty {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.fmt_with_ctx(&FmtCtx::new(), f)
            }
        }
    };
}
macro_rules! impl_debug_via_display {
    ($ty:ty) => {
        impl Debug for $ty {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                <_ as Display>::fmt(self, f)
            }
        }
    };
}
/// Ids that are printed as their index.
macro_rules! pretty_via_index {
    ($($ty:ty),*) => {
        $(impl Pretty for $ty {
            fn pretty(&self, c: &FmtCtx, out: &mut Output) {
                pretty! { Idx::index(*self) }
            }
        })*
    };
}
pretty_via_index!(
    AssocConstId,
    AssocTypeId,
    ConstGenericVarId,
    Disambiguator,
    FieldId,
    RegionId,
    TraitClauseId,
    TraitMethodId,
    TraitTypeConstraintId,
    TypeVarId,
    ullbc_ast::BlockId,
    VariantId
);

//------- Impls, sorted by name --------

impl Pretty for AbortKind {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match self {
                AbortKind::Panic => "panic",
                AbortKind::UndefinedBehavior => "undefined_behavior",
                AbortKind::UnwindTerminate(UnwindTerminateReason::Abi) => "unwind_terminate(abi)",
                AbortKind::UnwindTerminate(UnwindTerminateReason::InCleanup) => {
                    "unwind_terminate(in_cleanup)"
                }
            },
        }
    }
}

impl Pretty for from_rustc::ExternAbi {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.rust_name() }
    }
}

impl Pretty for BuiltinAssertKind {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match self {
                BuiltinAssertKind::BoundsCheck { .. } => "bounds_check",
                BuiltinAssertKind::Overflow(..) => "overflow",
                BuiltinAssertKind::OverflowNeg(..) => "overflow_neg",
                BuiltinAssertKind::DivisionByZero(..) => "division_by_zero",
                BuiltinAssertKind::RemainderByZero(..) => "remainder_by_zero",
                BuiltinAssertKind::MisalignedPointerDereference { .. } => {
                    "misaligned_pointer_dereference"
                }
                BuiltinAssertKind::NullPointerDereference => "null_pointer_dereference",
                BuiltinAssertKind::NullReferenceCreated => "null_reference_created",
                BuiltinAssertKind::InvalidEnumConstruction(..) => "invalid_enum_construction",
                BuiltinAssertKind::ResumedAfterReturn => "resumed_after_return",
                BuiltinAssertKind::ResumedAfterDrop => "resumed_after_drop",
                BuiltinAssertKind::ResumedAfterPanic => "resumed_after_panic",
            },
        }
    }
}

impl Pretty for ItemId {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match c.get_crate() {
            None => match self {
                ItemId::Type(x) => pretty! { "@Adt", x.index() },
                ItemId::Fun(x) => pretty! { "@Fun", x.index() },
                ItemId::Global(x) => pretty! { "@Global", x.index() },
                ItemId::TraitDecl(x) => pretty! { "@TraitDecl", x.index() },
                ItemId::TraitImpl(x) => pretty! { "@TraitImpl", x.index() },
            },
            Some(translated) => pretty! { translated.item_short_name(*self) },
        }
    }
}

impl_display_via_ctx!(ItemId);

impl Pretty for MaybeAssocItemId {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            MaybeAssocItemId::Free(id) => pretty! { id },
            MaybeAssocItemId::Assoc(trait_id, item_id) => pretty! {
                ItemId::TraitDecl(*trait_id), "::", c.assoc_item_name(out, *trait_id, *item_id),
            },
        }
    }
}

impl<C: AstFormatter> FmtWithCtx<C> for ItemRef<'_> {
    fn fmt_with_ctx(&self, ctx: &C, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ItemRef::Type(d) => write!(f, "{}", d.with_ctx(ctx)),
            ItemRef::Fun(d) => write!(f, "{}", d.with_ctx(ctx)),
            ItemRef::Global(d) => write!(f, "{}", d.with_ctx(ctx)),
            ItemRef::TraitDecl(d) => write!(f, "{}", d.with_ctx(ctx)),
            ItemRef::TraitImpl(d) => write!(f, "{}", d.with_ctx(ctx)),
        }
    }
}

impl Pretty for Assert {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            "assert(", self.cond, " == ", self.expected, ")",
            if let Some(kind) = &self.check_kind { " (", kind, ")" },
        }
    }
}

impl<T> Binder<T> {
    /// Format the parameters of this binder, followed by its contents formatted by
    /// `pretty_inner`.
    fn pretty_with(
        &self,
        c: &FmtCtx,
        out: &mut Output,
        pretty_inner: impl FnOnce(&FmtCtx, &mut Output, &T),
    ) {
        let c = &c.push_params(&self.params);
        pretty! { self.params.pretty_single_line(c, out), pretty_inner(c, out, &self.skip_binder) }
    }
}

impl_display_via_ctx!(OverflowMode);
impl Pretty for OverflowMode {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            OverflowMode::Panic => pretty! { "panic" },
            OverflowMode::Wrap => pretty! { "wrap" },
            OverflowMode::UB => pretty! { "ub" },
        }
    }
}

impl_display_via_ctx!(BinOp);
impl Pretty for BinOp {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            BinOp::BitXor => pretty! { "^" },
            BinOp::BitAnd => pretty! { "&" },
            BinOp::BitOr => pretty! { "|" },
            BinOp::Eq => pretty! { "==" },
            BinOp::Lt => pretty! { "<" },
            BinOp::Le => pretty! { "<=" },
            BinOp::Ne => pretty! { "!=" },
            BinOp::Ge => pretty! { ">=" },
            BinOp::Gt => pretty! { ">" },
            BinOp::Add(mode) => pretty! { mode, ".+" },
            BinOp::Sub(mode) => pretty! { mode, ".-" },
            BinOp::Mul(mode) => pretty! { mode, ".*" },
            BinOp::Div(mode) => pretty! { mode, "./" },
            BinOp::Rem(mode) => pretty! { mode, ".%" },
            BinOp::Shl(mode) => pretty! { mode, ".<<" },
            BinOp::Shr(mode) => pretty! { mode, ".>>" },
            BinOp::Cmp => pretty! { "cmp" },
        }
    }
}

impl Pretty for llbc::Block {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { for st in &self.statements { if st.is_printed(c) { nl, st } } }
    }
}

const LLBC_UNWIND_PREFIX: &str = "↳⚡ ";

/// Prints the block after the prefix, and indents its other lines.
fn unwind_block(c: &FmtCtx, out: &mut Output, on_unwind: &llbc::Block) {
    let statements = on_unwind
        .statements
        .iter()
        .filter(|st| st.is_printed(c))
        .collect_vec();
    if let Some((first, rest)) = statements.split_first() {
        pretty! { nl, LLBC_UNWIND_PREFIX, indent { first, for st in rest { nl, st } } }
    }
}

/// With `include_safety`, add a comment line if this isn't safe.
fn safety_comment(c: &FmtCtx, out: &mut Output, x: &impl HasSafety) {
    if let Some(krate) = c.get_crate().filter(|_| c.include_safety()) {
        match x.safety(krate) {
            Safety::Safe => pretty! {},
            Safety::Unsafe => pretty! { "// unsafe", nl },
            Safety::Unknown(reason) => pretty! { "// unknown safety: ", reason, nl },
        }
    }
}

impl Pretty for ullbc::BlockData {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { &self.statements join with "", self.terminator, ";" }
    }
}

impl Pretty for ast::Body {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            nl, match self {
                Body::Unstructured(body) => pretty! { "{", indent { body }, nl, "}" },
                Body::Structured(body) => pretty! { "{", indent { body }, nl, "}" },
                Body::Extern { symbol, definition } => pretty! {
                    "= <extern:", symbol, ">", match definition {
                        LinkedExtern::StronglyLinked(fun) => pretty! { " linked(strong) to ", fun },
                        LinkedExtern::WeaklyLinked(funs) => {
                            pretty! { " linked(weak) to ", funs join with ", " }
                        }
                        LinkedExtern::AllocatorShim(fun) => pretty! { " linked(alloc) to ", fun },
                        LinkedExtern::Unlinked => pretty! {},
                    },
                },
                Body::Intrinsic {
                    name,
                    fallback,
                    fallback_is_spec,
                    ..
                } => pretty! {
                    "= <intrinsic:", name, ">",
                    if let Some(fallback) = fallback {
                        " with fallback", if *fallback_is_spec { " (spec)" }, " ", fallback,
                    },
                },
                Body::Opaque => pretty! { "= <opaque>" },
                Body::Missing => pretty! { "= <missing>" },
                Body::Error(error) => pretty! { "= error(\"", error.msg, "\")" },
                Body::TargetDispatch(targets) => pretty! {
                    "= target_dispatch {",
                    indent { for (target, fun) in targets { nl, target, " => ", fun, "," } },
                    nl, "}",
                },
            },
        }
    }
}

impl Display for BorrowKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> std::result::Result<(), fmt::Error> {
        // Reuse the derived `Debug` impl to get the variant name.
        write!(f, "{self:?}")
    }
}

impl Pretty for Call {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.func, "(", &self.args join with ", ", ")" }
    }
}

impl Pretty for AsmRegister {
    fn pretty(&self, _c: &FmtCtx, out: &mut Output) {
        match self {
            AsmRegister::Explicit(reg) => write!(out, "{:?}", reg.as_str()),
            AsmRegister::Class(class) => write!(out, "{class}"),
        }
    }
}

impl Pretty for AsmOperand {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            AsmOperand::In { reg, value } => pretty! { "in(", reg, ") ", value },
            AsmOperand::Out { reg, late, place } => {
                let op = if *late { "lateout" } else { "out" };
                pretty! {
                    op, "(", reg, ") ", match place {
                        Some(place) => pretty! { place },
                        None => pretty! { "_" },
                    },
                }
            }
            AsmOperand::InOut {
                reg,
                late,
                in_value,
                out_place,
            } => {
                let op = if *late { "inlateout" } else { "inout" };
                pretty! {
                    op, "(", reg, ") ", in_value, " => ", match out_place {
                        Some(place) => pretty! { place },
                        None => pretty! { "_" },
                    },
                }
            }
            AsmOperand::Const(value) => pretty! { "const ", value },
            AsmOperand::SymFn(value) => pretty! { "sym ", value },
            AsmOperand::SymStatic(value) => pretty! { "sym ", value },
            AsmOperand::Label(branch) => pretty! { "label(branch ", branch.index(), ")" },
        }
    }
}

impl Pretty for InlineAsm {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let mac = match self.kind {
            AsmKind::Asm => "asm",
            AsmKind::NakedAsm => "naked_asm",
        };
        let options = &self.options;
        let flags = [
            (options.pure, "pure"),
            (options.nomem, "nomem"),
            (options.readonly, "readonly"),
            (options.preserves_flags, "preserves_flags"),
            (options.noreturn, "noreturn"),
            (options.nostack, "nostack"),
            (options.att_syntax, "att_syntax"),
            (options.may_unwind, "may_unwind"),
        ];
        let flags = flags.iter().filter(|(set, _)| *set).collect_vec();
        pretty! {
            mac, "!(",
            c.quoted(out, |c, out| pretty!(for piece in &self.template { piece })),
            for operand in &self.operands { ", ", operand },
            if !flags.is_empty() {
                ", options(", for (_, name) in &flags join with ", " { name }, ")",
            }, ")",
        }
    }
}

impl Pretty for AsmTemplatePiece {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            // The template escapes braces by doubling them.
            AsmTemplatePiece::Text(text) => pretty! {
                for ch in text.chars() { if ch == '{' || ch == '}' { ch }, ch }
            },
            AsmTemplatePiece::Placeholder {
                operand_id,
                modifier,
                ..
            } => {
                pretty!("{", operand_id.index());
                if let Some(modifier) = modifier {
                    pretty!(":", modifier);
                }
                pretty!("}")
            }
        }
    }
}

impl Pretty for UnsizingMetadata {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            UnsizingMetadata::Length(len) => pretty! { len },
            UnsizingMetadata::VTable(_, vtable) => pretty! { vtable },
            UnsizingMetadata::VTableUpcast(fields) => {
                pretty! { " at [", fields join with ", ", "]" }
            }
            UnsizingMetadata::UnsizeClause(tref) | UnsizingMetadata::CoerceUnsizedClause(tref) => {
                pretty! { tref }
            }
        }
    }
}

impl Pretty for CastKind {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            CastKind::Scalar(tgt) => pretty! { "cast<", tgt, ">" },
            CastKind::PtrExposeProvenance(tgt) => pretty! { "cast_expose<", tgt, ">" },
            CastKind::PtrWithExposedProvenance(tgt) => pretty! { "cast_with_exposed<", tgt, ">" },
            CastKind::FnDefToFnPtr => pretty! { "fn_def_to_fn_ptr" },
            CastKind::FnPtrToUnsafe => pretty! { "fn_ptr_to_unsafe" },
            CastKind::Subtype(tgt) => pretty! { "subtype<", tgt, ">" },
            CastKind::RawPtr(tgt) => pretty! { "cast<", tgt, ">" },
            CastKind::Unsize(tgt, meta, _) => pretty! { "unsize_cast<", tgt, ", ", meta, ">" },
            CastKind::Transmute(tgt) => pretty! { "transmute<", tgt, ">" },
            CastKind::BoxDerefTransmute(tgt) => pretty! { "box_deref_transmute<", tgt, ">" },
            CastKind::Concretize(tgt, _) => pretty! { "concretize<", tgt, ">" },
        }
    }
}

/// Writes the variable `var`: the name of its parameter, which `find` looks up in the parameters
/// of its binder, if `name` gives one, else `prefix` and its index, followed by the depth of its
/// binder unless that is the outermost one. Without binders, or if no binder has it, writes it raw.
fn bound_var<Id: Pretty + Copy, Param>(
    c: &FmtCtx,
    out: &mut Output,
    var: DeBruijnVar<Id>,
    prefix: &str,
    find: impl Fn(&GenericParams, Id) -> Option<&Param>,
    name: impl Fn(&Param) -> Option<&str>,
) {
    let raw = |c: &FmtCtx, out: &mut Output| match var {
        DeBruijnVar::Bound(dbid, varid) => {
            pretty! { prefix, "Bound(", dbid.index(), ", ", varid, ")" }
        }
        DeBruijnVar::Free(varid) => pretty! { prefix, "Free(", varid, ")" },
    };
    if c.binder_depth() == 0 {
        raw(c, out)
    } else {
        match c.bound_param(var, find) {
            None => pretty! { "missing(", raw(c, out), ")" },
            Some((param, varid, depth)) => match name(param) {
                Some(name) => pretty! { name },
                None => pretty! { prefix, varid, if depth > 0 { "_", depth } },
            },
        }
    }
}

impl Pretty for ClauseDbVar {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        bound_var(
            c,
            out,
            *self,
            "TraitClause",
            |g, id| g.trait_clauses.get(id),
            |_| None,
        )
    }
}

impl Pretty for ConstGenericDbVar {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        bound_var(
            c,
            out,
            *self,
            "@ConstGeneric",
            |g, id| g.const_generics.get(id),
            |v| Some(&v.name),
        )
    }
}

impl Pretty for ConstGenericParam {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { "const ", self.name, " : ", self.ty }
    }
}

impl Display for DeBruijnId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> std::result::Result<(), fmt::Error> {
        write!(f, "{}", self.index())
    }
}

impl<Id: Display> Display for DeBruijnVar<Id> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bound(dbid, varid) => write!(f, "Bound({dbid}, {varid})"),
            Self::Free(varid) => write!(f, "Free({varid})"),
        }
    }
}

impl<C: AstFormatter> FmtWithCtx<C> for DeclarationGroup {
    fn fmt_with_ctx(&self, ctx: &C, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use DeclarationGroup::*;
        match self {
            Type(g) => write!(f, "Type decls group: {}", g.with_ctx(ctx)),
            Fun(g) => write!(f, "Fun decls group: {}", g.with_ctx(ctx)),
            Global(g) => write!(f, "Global decls group: {}", g.with_ctx(ctx)),
            TraitDecl(g) => write!(f, "Trait decls group: {}", g.with_ctx(ctx)),
            TraitImpl(g) => write!(f, "Trait impls group: {}", g.with_ctx(ctx)),
            Mixed(g) => write!(f, "Mixed group: {}", g.with_ctx(ctx)),
        }
    }
}

impl Pretty for Discriminator {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            Discriminator::Known(variant_id) => c.current_variant_name(out, *variant_id),
            Discriminator::Invalid => pretty! { "invalid" },
            Discriminator::Branch {
                offset,
                children,
                fallback,
                ..
            } => pretty! {
                "read at offset ", offset, " { ",
                for (range, child) in children {
                    if range.start() == range.end() {
                        range.start(),
                    } else {
                        range.start(), "..=", range.end(),
                    }, " => ", child, ", ",
                }, "_ => ", fallback, " }",
            },
        }
    }
}

impl Pretty for DynPredicate {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let params = &self.binder.params;
        let c = &c.push_params(params);
        let GenericParams {
            types,
            trait_clauses,
            outlives,
            trait_type_constraints,
            ..
        } = params;

        let has_outlives = outlives.iter().any(|x| !x.skip_binder.1.is_erased());
        pretty! {
            if types.len() > 1 { "exists<", types.iter().skip(1) join with ", ", "> " },
            // Format the clauses with their assoc types, e.g. `Iterator<Item = ...>`.
            for clause in trait_clauses join with " + " {
                let cstrs = trait_type_constraints
                .iter()
                .filter(|cstr| cstr.skip_binder.trait_ref.dyn_clause_id() == clause.clause_id)
                .collect_vec();
                let (_, pred) = clause.trait_.skip_binder.split_self();
                let has_generics = pred.generics.has_explicits() || !cstrs.is_empty();
                {
                    let c = &c.push_bound_regions(&clause.trait_.regions);
                    pretty! {
                        clause.trait_.pretty_for(c, out), pred.id,
                        if has_generics { "<", pred.generics.pretty_explicits(c, out) },
                    }
                },
                if pred.generics.has_explicits() && !cstrs.is_empty() { ", " },
                for cstr in &cstrs join with ", " {
                    let c = &c.push_bound_regions(&cstr.regions);
                    let cstr = &cstr.skip_binder;
                    cstr.trait_ref.dyn_clause_path(c, out),
                    c.assoc_type_name(out, cstr.trait_ref.trait_id(), cstr.type_id), " = ", cstr.ty,
                },
                if has_generics { ">" },
            },
            if !trait_clauses.is_empty() && has_outlives { " + " },
            for x in outlives.iter().filter(|x| !x.skip_binder.1.is_erased()) join with " + " {
                x.pretty_as_for_with(c, out, |c, out, outlives| pretty! { outlives.1 }),
            },
        }
    }
}

impl TraitRef {
    /// The clause of a `dyn` predicate that this constraint is about.
    fn dyn_clause_id(&self) -> TraitClauseId {
        match &self.kind {
            TraitRefKind::ParentClause(parent_trait_ref, ..) => parent_trait_ref.dyn_clause_id(),
            TraitRefKind::Clause(DeBruijnVar::Bound(_, clause_id), _) => *clause_id,
            _ => unreachable!(),
        }
    }

    /// The parent clauses that lead to the clause of a `dyn` predicate, each followed by `::`.
    fn dyn_clause_path(&self, c: &FmtCtx, out: &mut Output) {
        if let TraitRefKind::ParentClause(parent_trait_ref, clause_id, _) = &self.kind {
            pretty! { clause_id.format_as_implied(c, out), "::", parent_trait_ref.dyn_clause_path(c, out) }
        }
    }
}

impl_display_via_ctx!(Field);
impl Pretty for Field {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.name, ": ", self.ty }
    }
}

impl Display for FileName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> std::result::Result<(), fmt::Error> {
        match self {
            FileName::Virtual(path_buf) | FileName::Local(path_buf) => {
                write!(f, "{}", path_buf.display())
            }
            FileName::NotReal(name) => write!(f, "{}", name),
        }
    }
}

impl_display_via_ctx!(FloatTy);
impl Pretty for FloatTy {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match self {
                FloatTy::F16 => "f16",
                FloatTy::F32 => "f32",
                FloatTy::F64 => "f64",
                FloatTy::F128 => "f128",
            },
        }
    }
}

impl_display_via_ctx!(FloatValue);
impl Pretty for FloatValue {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.value, self.ty }
    }
}

impl<'a> FmtCtx<'a> {
    pub fn trait_impl(&self, id: TraitImplId) -> Option<&'a TraitImpl> {
        self.get_crate()?.trait_impls.get(id)
    }

    pub fn short_name(&self, id: ItemId) -> Option<&'a Name> {
        self.get_crate()?.short_names.get(&id)
    }

    pub fn method_name(&self, out: &mut Output, trait_id: TraitDeclId, method_id: TraitMethodId) {
        let c = self;
        if let Some(tr) = c.get_crate()
            && let Some(names) = tr.assoc_item_names.get(trait_id)
            && let Some(name) = names.methods.get(method_id)
        {
            pretty! { name }
        } else {
            pretty! { "@TraitMethod", method_id }
        }
    }

    pub fn assoc_type_name(&self, out: &mut Output, trait_id: TraitDeclId, type_id: AssocTypeId) {
        let c = self;
        if let Some(tr) = c.get_crate()
            && let Some(names) = tr.assoc_item_names.get(trait_id)
            && let Some(name) = names.types.get(type_id)
        {
            pretty! { name }
        } else {
            pretty! { "@AssocType", type_id }
        }
    }

    pub fn assoc_const_name(
        &self,
        out: &mut Output,
        trait_id: TraitDeclId,
        const_id: AssocConstId,
    ) {
        let c = self;
        if let Some(tr) = c.get_crate()
            && let Some(names) = tr.assoc_item_names.get(trait_id)
            && let Some(name) = names.consts.get(const_id)
        {
            pretty! { name }
        } else {
            pretty! { "@AssocConst", const_id }
        }
    }

    pub fn assoc_item_name(&self, out: &mut Output, trait_id: TraitDeclId, item_id: AssocItemId) {
        match item_id {
            AssocItemId::Type(id) => self.assoc_type_name(out, trait_id, id),
            AssocItemId::Method(id) => self.method_name(out, trait_id, id),
            AssocItemId::Const(id) => self.assoc_const_name(out, trait_id, id),
        }
    }

    pub fn enum_variant_name(&self, out: &mut Output, type_id: TypeDeclId, variant_id: VariantId) {
        let c = self;
        if let Some(tr) = c.get_crate()
            && let Some(def) = tr.type_decls.get(type_id)
        {
            match &def.kind {
                TypeDeclKind::Enum(variants) => pretty! { variants[variant_id].name },
                TypeDeclKind::Struct(..) | TypeDeclKind::Union(..) => pretty! { "_" },
                _ => pretty! { "@Variant", variant_id },
            }
        } else {
            pretty! { "@Variant", variant_id }
        }
    }

    pub fn enum_variant(&self, out: &mut Output, type_id: TypeDeclId, variant_id: VariantId) {
        let c = self;
        pretty! { type_id, "::", c.enum_variant_name(out, type_id, variant_id) }
    }

    pub fn field_name(
        &self,
        out: &mut Output,
        type_id: TypeDeclId,
        opt_variant_id: Option<VariantId>,
        field_id: FieldId,
    ) {
        let c = self;
        if let Some(tr) = c.get_crate()
            && let Some(def) = tr.type_decls.get(type_id)
        {
            match &def.kind {
                TypeDeclKind::Enum(variants) if let Some(variant_id) = opt_variant_id => {
                    pretty! { variants[variant_id].fields[field_id].name }
                }
                TypeDeclKind::Struct(fields) | TypeDeclKind::Union(fields) => {
                    pretty! { fields[field_id].name }
                }
                _ => pretty! { field_id },
            }
        } else {
            pretty! { field_id }
        }
    }
}

impl Pretty for FnOperand {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            FnOperand::Regular(func) => pretty! { func },
            FnOperand::Dynamic(op, regions) => pretty! { "(", op, ")", regions },
        }
    }
}

impl Pretty for FnPtr {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match &*self.kind {
                FnPtrKind::Fun(def_id) => pretty! { def_id },
                FnPtrKind::Trait(trait_ref, method_id) => {
                    pretty! { trait_ref, "::", c.method_name(out, trait_ref.trait_id(), *method_id) }
                }
            }, self.generics,
        }
    }
}

impl Pretty for FunDecl {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let keyword = |c: &FmtCtx, out: &mut Output| {
            pretty! {
                if self.signature.is_unsafe { "unsafe " },
                if !self.signature.abi.is_rust() { "extern \"", self.signature.abi, "\" " }, "fn",
            }
        };
        self.item_meta
            .item_intro(c, out, keyword, ItemId::Fun(self.def_id));

        // Update the context
        let c = &c.set_generics(&self.generics);

        // Arguments
        let inputs = &self.signature.inputs;
        let args_of_locals = |c: &FmtCtx, out: &mut Output, l: &Locals| {
            let c = &c.set_locals(l);
            pretty! {
                for (ty, l) in inputs.iter().zip(l.locals.iter().skip(1)) join with ", " {
                    l.index, ": ", ty,
                },
            }
        };

        pretty! {
            self.generics.pretty_bracketed(c, out), "(", match &self.body {
                Body::Unstructured(body) => args_of_locals(c, out, &body.locals),
                Body::Structured(body) => args_of_locals(c, out, &body.locals),
                Body::Intrinsic { arg_names, .. } => pretty! {
                    for (i, (ty, name)) in inputs.iter().zip(arg_names).enumerate() join with ", " {
                        if let Some(name) = name { name }, "_", i + 1, ": ", ty,
                    },
                },
                Body::Error(..)
                | Body::Extern { .. }
                | Body::Missing
                | Body::Opaque
                | Body::TargetDispatch(..) => pretty! {
                    for (i, ty) in inputs.iter().enumerate() join with ", " {
                        LocalId::new(i + 1), ": ", ty,
                    },
                },
            },
            if self.signature.is_variadic { if !inputs.is_empty() { ", " }, "..." }, ")",
            // Return type
            if !self.signature.output.is_unit() {
                " -> ", self.signature.output,
            },
            self.generics.pretty_where(c, out), self.body,
        }
    }
}

impl Pretty for FunDeclId {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { ItemId::Fun(*self) }
    }
}

impl Pretty for FunDeclRef {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.id, self.generics }
    }
}

impl Pretty for RegionBinder<FunSig> {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        // Update the bound regions
        let c = &c.push_bound_regions(&self.regions);
        let FunSig {
            is_unsafe,
            abi,
            is_variadic,
            inputs,
            output,
        } = &self.skip_binder;
        let has_params = !self.regions.is_empty() || !self.outlives.is_empty();
        pretty! {
            if *is_unsafe { "unsafe " }, if !abi.is_rust() { "extern \"", abi, "\" " }, "fn",
            if has_params { "<", self.pretty_params(c, out), ">" }, "(", inputs join with ", ",
            if *is_variadic { if !inputs.is_empty() { ", " }, "..." }, ")",
            if !output.is_unit() { " -> ", output },
        }
    }
}

impl<Id: Copy, C: AstFormatter> FmtWithCtx<C> for GDeclarationGroup<Id>
where
    Id: FmtWithCtx<C>,
{
    fn fmt_with_ctx(&self, ctx: &C, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use GDeclarationGroup::*;
        match self {
            NonRec(id) => write!(f, "Non rec: {}", id.with_ctx(ctx)),
            Rec(ids) => {
                let ids = ids.iter().map(|id| id.with_ctx(ctx)).format(", ");
                write!(f, "Rec: {}", ids)
            }
        }
    }
}

impl GenericArgs {
    /// The regions, types and const generics, separated by commas.
    pub(crate) fn pretty_explicits(&self, c: &FmtCtx, out: &mut Output) {
        let has_regions = !self.regions.is_empty();
        let has_types = !self.types.is_empty();
        pretty! {
            &self.regions join with ", ", if has_regions && has_types { ", " },
            &self.types join with ", ",
            if (has_regions || has_types) && !self.const_generics.is_empty() { ", " },
            &self.const_generics join with ", ",
        }
    }
}

impl_display_via_ctx!(GenericArgs);
impl_debug_via_display!(GenericArgs);
impl Pretty for GenericArgs {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            if self.has_explicits() { "<", self.pretty_explicits(c, out), ">" },
            if self.has_implicits() { "[", &self.trait_refs join with ", ", "]" },
        }
    }
}

impl Pretty for RegionArgs {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { if !self.regions.is_empty() { "<", &self.regions join with ", ", ">" } }
    }
}

impl GenericParams {
    /// The regions, types and const generics, separated by commas.
    fn pretty_params(&self, c: &FmtCtx, out: &mut Output) {
        let has_regions = !self.regions.is_empty();
        let has_types = !self.types.is_empty();
        pretty! {
            &self.regions join with ", ", if has_regions && has_types { ", " },
            &self.types join with ", ",
            if (has_regions || has_types) && !self.const_generics.is_empty() { ", " },
            &self.const_generics join with ", ",
        }
    }

    /// The clauses, separated by commas, where `first` is whether they come first in their list.
    /// With `multiline`, each clause starts a new line.
    fn pretty_clauses(&self, c: &FmtCtx, out: &mut Output, first: bool, multiline: bool) {
        let sep = if multiline { "," } else { ", " };
        let n_trait_clauses = self.trait_clauses.len();
        let n_outlives = n_trait_clauses + self.outlives.len();
        pretty! {
            for (i, x) in self.trait_clauses.iter().enumerate() {
                if !first || i > 0 { sep }, if multiline { nl }, x,
            },
            for (i, x) in self.outlives.iter().enumerate() {
                if !first || n_trait_clauses + i > 0 { sep }, if multiline { nl },
                "Outlives", i, ": (", x.pretty_as_for(c, out), ")",
            },
            for (i, x) in self.trait_type_constraints.iter().enumerate() {
                if !first || n_outlives + i > 0 { sep }, if multiline { nl },
                "TypeConstraint", i, ": ", x.pretty_as_for(c, out),
            },
        }
    }

    /// The parameters between angle brackets, if any.
    pub fn pretty_bracketed(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { if self.has_explicits() { "<", self.pretty_params(c, out), ">" } }
    }

    /// The clauses on their own lines, after `where`.
    pub fn pretty_where(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            if self.has_predicates() {
                nl, "where", indent { self.pretty_clauses(c, out, true, true) }, ",",
            },
        }
    }

    pub fn pretty_single_line(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            if !self.is_empty() {
                "<", self.pretty_params(c, out),
                self.pretty_clauses(c, out, !self.has_explicits(), false), ">",
            },
        }
    }
}

impl_debug_via_display!(GenericParams);
impl Display for GenericParams {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> std::result::Result<(), fmt::Error> {
        Output::write_into(f, |out| self.pretty_single_line(&FmtCtx::new(), out))
    }
}

impl<C: AstFormatter> FmtWithCtx<C> for GenericsSource {
    fn fmt_with_ctx(&self, ctx: &C, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GenericsSource::Item(id) => write!(f, "{}", id.with_ctx(ctx)),
            GenericsSource::Method(id, name) => write!(f, "{}::{name}", id.with_ctx(ctx)),
            GenericsSource::TraitType(id, name) => {
                write!(f, "{}::", id.with_ctx(ctx))?;
                ctx.format_assoc_type_name(f, *id, *name)
            }
            GenericsSource::Builtin => write!(f, "<builtin>"),
            GenericsSource::Other => write!(f, "<unknown>"),
        }
    }
}

impl<T> GExprBody<T> {
    /// The local variables, followed by `body` formatted by `pretty_body`.
    fn pretty_with(
        &self,
        c: &FmtCtx,
        out: &mut Output,
        pretty_body: impl FnOnce(&FmtCtx, &mut Output, &T),
    ) {
        // Update the context
        let c = &c.set_locals(&self.locals);

        pretty! {
            // Format the local variables
            for v in &self.locals.locals {
                nl, "let ", if v.mutable { "mut " }, v.index, ": ", v.ty, "; // ",
                if v.index.is_zero() {
                    "return",
                } else if self.locals.is_return_or_arg(v.index) {
                    "arg #", v.index.index(),
                } else if v.name.is_some() {
                    "local",
                } else {
                    "anonymous local",
                },
                if let Some(place) = &v.drop_flag_for { "; drop flag for ", place },
                indent {
                    for constraint in &v.borrowck_constraints { nl, "where ", constraint, ";" },
                },
            },
            pretty_body(c, out, &self.body),
        }
    }
}

impl Pretty for GExprBody<llbc_ast::Block> {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        self.pretty_with(c, out, |c, out, body| pretty! { "\n", body })
    }
}
impl Pretty for GExprBody<ullbc_ast::BodyContents> {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        self.pretty_with(c, out, |c, out, body| {
            pretty! {
                for (bid, block) in body.iter_enumerated() {
                    let kind = match block.kind {
                        ullbc::UnwindKind::Regular => "",
                        ullbc::UnwindKind::Cleanup => " (cleanup)",
                        ullbc::UnwindKind::Terminate => " (terminate)",
                    };
                    "\n",
                    nl, "bb", bid.index(), kind, ": {", indent { block }, nl, "}",
                },
            }
        })
    }
}

impl Pretty for GlobalDecl {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let keyword = |c: &FmtCtx, out: &mut Output| match &self.global_kind {
            GlobalKind::Static {
                is_mut,
                is_thread_local,
                is_safe,
            } => pretty! {
                if !*is_safe { "unsafe " },
                if *is_thread_local { "thread_local" } else { "static" }, if *is_mut { " mut" },
            },
            GlobalKind::AnonConst | GlobalKind::NamedConst => pretty! { "const" },
            GlobalKind::VTable => pretty! { "vtable" },
        };
        self.item_meta
            .item_intro(c, out, keyword, ItemId::Global(self.def_id));

        // Update the context with the generics
        let c = &c.set_generics(&self.generics);

        pretty! {
            self.generics.pretty_bracketed(c, out), ": ", self.ty, self.generics.pretty_where(c, out),
            if self.generics.has_predicates() { nl }, " = ", self.value,
            if !self.ptr_metadata.ty().is_unit() { " with_metadata(", self.ptr_metadata, ")" },
            if c.include_layouts() { nl, "// size: ", self.size, ", align: ", self.align },
        }
    }
}

impl Pretty for GlobalDeclId {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { ItemId::Global(*self) }
    }
}

impl Pretty for GlobalDeclRef {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.id, self.generics }
    }
}

impl Pretty for ImplElem {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            "{", match self {
                ImplElem::Ty(bound_ty) => {
                    // Just printing the generics (not the predicates)
                    let c = &c.set_generics(&bound_ty.params);
                    pretty! { bound_ty.skip_binder }
                }
                ImplElem::Trait {
                    impl_trait,
                    is_negative,
                    ..
                } => {
                    // We need to put the first type parameter aside: it is the type for which we
                    // implement the trait.
                    let c = &c.set_generics(&impl_trait.params);
                    let (self_ty, impl_trait) = impl_trait.skip_binder.split_self();
                    let negative = if *is_negative { "!" } else { "" };
                    match self_ty {
                        Some(self_ty) => {
                            pretty! { "impl ", negative, impl_trait, " for ", self_ty }
                        }
                        // TODO(mono): A monomorphized trait doesn't take arguments.
                        None => pretty! { "impl ", negative, impl_trait },
                    }
                }
            }, "}",
        }
    }
}

impl_display_via_ctx!(IntTy);
impl Pretty for IntTy {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match self {
                IntTy::Isize => "isize",
                IntTy::I8 => "i8",
                IntTy::I16 => "i16",
                IntTy::I32 => "i32",
                IntTy::I64 => "i64",
                IntTy::I128 => "i128",
            },
        }
    }
}

impl_display_via_ctx!(UIntTy);
impl Pretty for UIntTy {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match self {
                UIntTy::Usize => "usize",
                UIntTy::U8 => "u8",
                UIntTy::U16 => "u16",
                UIntTy::U32 => "u32",
                UIntTy::U64 => "u64",
                UIntTy::U128 => "u128",
            },
        }
    }
}

impl_display_via_ctx!(IntegerTy);
impl Pretty for IntegerTy {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            IntegerTy::Signed(int_ty) => pretty! { int_ty },
            IntegerTy::Unsigned(uint_ty) => pretty! { uint_ty },
        }
    }
}

fn trait_impl_short_name<'a>(c: &FmtCtx<'a>, impl_id: TraitImplId) -> Option<&'a Name> {
    c.get_crate()
        .and_then(|tr| tr.short_names.get(&ItemId::TraitImpl(impl_id)))
        .filter(|name| matches!(name.name.first(), Some(PathElem::Ident(..))))
}

impl ItemMeta {
    /// Format the start of an item definition, up to the name.
    pub fn item_intro(
        &self,
        c: &FmtCtx,
        out: &mut Output,
        keyword: impl FnOnce(&FmtCtx, &mut Output),
        id: ItemId,
    ) {
        let short_name = c.short_name(id);
        let name_is_full = short_name.is_none()
            && !self.name.name.iter().any(|elem| {
                matches!(elem, PathElem::Impl(ImplElem::Trait { impl_id, .. })
                    if trait_impl_short_name(c, *impl_id).is_some())
            });
        pretty! {
            if !name_is_full { "// Full name: ", self.name.full_name(c, out), nl },
            unsafe_to_comments(c, out, id),
            for attr in &self.attr_info.attributes {
                // Doc-comments are long and don't affect the semantics; skip them.
                if !attr.is_doc_comment() { attr, nl },
            },
            if let Some(id) = &self.lang_item { "#[lang_item(", id, ")]", nl },
            if let Some(id) = &self.diagnostic_item { "#[diagnostic_item(\"", id, "\")]", nl },
            if self.attr_info.public { "pub " }, if self.is_extern { "extern " }, keyword(c, out), " ",
            short_name.unwrap_or(&self.name),
        }
    }
}

/// With `include_safety`, a comment line for each use that makes this item unsafe.
fn unsafe_to_comments(c: &FmtCtx, out: &mut Output, id: ItemId) {
    if c.include_safety()
        && let Some(tr) = c.get_crate()
        && let Some(item) = tr.get_item(id)
    {
        let unsafe_to = [
            ("declare", item.is_unsafe_to_declare(tr)),
            (
                "call",
                matches!(item, ItemRef::Fun(d) if d.is_unsafe_to_call(tr)),
            ),
            (
                "access",
                matches!(item, ItemRef::Global(d) if d.is_unsafe_to_access(tr)),
            ),
            (
                "implement",
                matches!(item, ItemRef::TraitDecl(d) if d.is_unsafe_to_implement(tr)),
            ),
        ];
        let unsafe_to = unsafe_to.iter().filter(|(_, is_unsafe)| *is_unsafe);
        pretty! { for (action, _) in unsafe_to { "// unsafe to ", action, nl } }
    } else {
        pretty! {}
    }
}

impl_display_via_ctx!(InhabitedPredicate);
impl Pretty for InhabitedPredicate {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self.kind() {
            InhabitedPredicateKind::True => pretty! { "true" },
            InhabitedPredicateKind::False => pretty! { "false" },
            InhabitedPredicateKind::ConstIsZero(value) => pretty! { value, " == 0" },
            InhabitedPredicateKind::GenericType(ty) => pretty! { "if_inhabited(", ty, ")" },
            InhabitedPredicateKind::And(predicates) => {
                pretty! { "(", predicates join with " && ", ")" }
            }
            InhabitedPredicateKind::Or(predicates) => {
                pretty! { "(", predicates join with " || ", ")" }
            }
        }
    }
}

impl_display_via_ctx!(Layout);
impl Pretty for Layout {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            nl, "size: ", self.size, ",",
            nl, "align: ", self.align, ",",
            nl, "discriminator: ", match &self.discriminator {
                Some(discriminator) => pretty! { discriminator },
                None => pretty! { "none" },
            }, ",",
            nl, "inhabited: ", self.inhabited, ",",
            nl, "variants: [", indent {
                for (variant_id, layout) in self.variant_layouts.iter_enumerated() {
                    nl, c.current_variant_name(out, variant_id), ": ", match layout {
                        Some(layout) => layout.pretty_variant(c, out, variant_id),
                        None => pretty! { "none" },
                    }, ",",
                },
            }, nl, "],",
            if let Some(chunks) = &self.union_chunks {
                nl, "union chunks: [",
                for (offset, size) in chunks join with ", " { offset, "..", *offset + *size },
                "],",
            },
            nl, self.repr, ",",
        }
    }
}

impl_display_via_ctx!(ScalarTy);
impl Pretty for ScalarTy {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            ScalarTy::Integer(ty) => pretty! { ty },
            ScalarTy::Float(ty) => pretty! { ty },
            ScalarTy::Char => pretty! { "char" },
            ScalarTy::Bool => pretty! { "bool" },
        }
    }
}

impl Display for Loc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> std::result::Result<(), fmt::Error> {
        write!(f, "{}:{}", self.line, self.col)
    }
}

impl Display for Local {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // We display both the variable name and its id because some
        // variables may have the same name (in different scopes)
        if let Some(name) = &self.name {
            write!(f, "{name}")?
        }
        write!(f, "_{}", self.index)?;
        Ok(())
    }
}

impl Pretty for LocalId {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match c.local_name(*self) {
            Some(name) => pretty! { name },
            None => pretty! { "_", self.index() },
        }
    }
}

impl_display_via_ctx!(MetadataValue);
impl Pretty for MetadataValue {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match self {
                MetadataValue::DynSize => "dyn_size",
                MetadataValue::DynAlign => "dyn_align",
                MetadataValue::SliceLength => "slice_length",
            },
        }
    }
}

impl Pretty for Name {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        // Reset generics to avoid names being displayed differently depending on the current
        // binding level.
        let c = &c.no_generics();
        pretty! { &self.name join with "::" }
    }
}

impl Name {
    /// Print the full name, which is different from printing a `Name` since that will use the
    /// short name for impls.
    fn full_name(&self, c: &FmtCtx, out: &mut Output) {
        let c = &c.no_generics();
        pretty! {
            for elem in &self.name join with "::" {
                match elem {
                    PathElem::Impl(impl_elem) => pretty! { impl_elem },
                    _ => pretty! { elem },
                },
            },
        }
    }
}

impl Pretty for NullOp {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match self {
                NullOp::UbChecks => "ub_checks",
                NullOp::OverflowChecks => "overflow_checks",
                NullOp::ContractChecks => "contract_checks",
            },
        }
    }
}

impl_display_via_ctx!(Operand);
impl Pretty for Operand {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            Operand::Copy(p, _) => pretty! { "copy ", p },
            Operand::Read(p) => pretty! { "read ", p },
            Operand::Move(p) => pretty! { "move ", p },
            Operand::Const(cst) => pretty! { "const ", cst },
        }
    }
}

impl Pretty for OffsetExpr {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match self.chosen {
                Some(chosen) => pretty! { chosen },
                None => pretty! { "?" },
            },
            if let Some(guarantee) = &self.guarantee { " (guaranteed: ", guarantee, ")" },
        }
    }
}

impl Pretty for OffsetGuarantee {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            OffsetGuarantee::AtOffset(offset) => pretty! { offset },
            OffsetGuarantee::GuaranteedAlignment(align) => pretty! { "aligned(", align, ")" },
            OffsetGuarantee::ReprCField(FieldPredecessor::Field(field)) => {
                pretty! { "repr_c_after(", field, ")" }
            }
            OffsetGuarantee::ReprCField(FieldPredecessor::Tag) => pretty! { "repr_c_after_tag" },
        }
    }
}

impl Pretty for OutlivesPred {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match &self.0 {
                Region::Lub(ty) => pretty! { ty },
                region => pretty! { region },
            }, ": ", self.1,
        }
    }
}

impl Pretty for PathElem {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            PathElem::Ident(s, d) => pretty! { s, if !d.is_zero() { "#", d } },
            PathElem::Impl(impl_elem) => {
                if let ImplElem::Trait { impl_id, .. } = impl_elem
                    && let Some(short_name) = trait_impl_short_name(c, *impl_id)
                {
                    pretty! { short_name }
                } else {
                    pretty! { impl_elem }
                }
            }
            PathElem::Builtin(BuiltinPathElem::Tuple(n), _) => {
                pretty! {
                    "(", std::iter::repeat_n("_", *n) join with ", ", if *n == 1 { "," }, ")",
                }
            }
            PathElem::Builtin(elem, d) => pretty! {
                if !elem.is_rust_name() { "{" }, elem.ident(), if !d.is_zero() { "#", d },
                if !elem.is_rust_name() { "}" },
            },
            PathElem::Instantiated(binder) => {
                // Anonymize all parameters.
                let c = &c.push_anonymized_params(&binder.params);
                pretty! { "<", binder.skip_binder.pretty_explicits(c, out), ">" }
            }
            PathElem::Target(target) => pretty! { target },
        }
    }
}

impl_display_via_ctx!(Place);
impl Pretty for Place {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match &self.kind {
            PlaceKind::Local(var_id) => pretty! { var_id },
            PlaceKind::Global(global_ref) => pretty! { global_ref },
            PlaceKind::Projection(proj) => {
                let (subplace, projection) = &**proj;
                match projection {
                    ProjectionElem::Deref => pretty! { "(*", subplace, ")" },
                    ProjectionElem::Field(variant_id, field_id) => {
                        field_projection(c, out, subplace, subplace.ty(), *variant_id, *field_id)
                    }
                    ProjectionElem::PtrMetadata => pretty! { subplace, ".metadata" },
                    ProjectionElem::Index {
                        offset,
                        from_end: true,
                        ..
                    } => pretty! { subplace, "[-", offset, "]" },
                    ProjectionElem::Index {
                        offset,
                        from_end: false,
                        ..
                    } => pretty! { subplace, "[", offset, "]" },
                    ProjectionElem::Subslice {
                        from,
                        to,
                        from_end: true,
                        ..
                    } => pretty! { subplace, "[", from, "..-", to, "]" },
                    ProjectionElem::Subslice {
                        from,
                        to,
                        from_end: false,
                        ..
                    } => pretty! { subplace, "[", from, "..", to, "]" },
                    ProjectionElem::Offset {
                        bytes, in_bounds, ..
                    } => {
                        let method = if *in_bounds {
                            "offset"
                        } else {
                            "wrapping_offset"
                        };
                        pretty! { subplace, ".", method, "!(", bytes, ")" }
                    }
                }
            }
        }
    }
}

impl Pretty for GlobalPlace {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match &self.kind {
            GlobalPlaceKind::Global(prov) => pretty! { prov },
            GlobalPlaceKind::Value(value) => pretty! { value },
            GlobalPlaceKind::Projection(subplace, projection) => match projection {
                ConstProjectionElem::Field(variant_id, field_id) => {
                    field_projection(c, out, &**subplace, &subplace.ty, *variant_id, *field_id)
                }
                ConstProjectionElem::Index(i) => pretty! { subplace, "[", i, "]" },
                ConstProjectionElem::Subslice { from, to } => {
                    pretty! { subplace, "[", from, "..", to, "]" }
                }
                ConstProjectionElem::Offset {
                    count,
                    ty,
                    in_bounds,
                    ..
                } => {
                    let method = if *in_bounds {
                        "offset"
                    } else {
                        "wrapping_offset"
                    };
                    match ty {
                        None => pretty! { subplace, ".", method, "!(", count, ")" },
                        Some(ty) => pretty! {
                            subplace, ".", method, "!(", count, " * size_of::<", ty, ">())",
                        },
                    }
                }
            },
        }
    }
}

/// Formats the projection of field `field_id` of `sub`, which has type `sub_ty`.
fn field_projection(
    c: &FmtCtx,
    out: &mut Output,
    sub: &impl Pretty,
    sub_ty: &Ty,
    variant_id: Option<VariantId>,
    field_id: FieldId,
) {
    match sub_ty.as_adt() {
        None => pretty! { sub, ".", field_id },
        Some(tref) => pretty! {
            match variant_id {
                None => pretty! { sub, "." },
                Some(variant_id) => {
                    pretty! { "(", sub, " as variant ", c.enum_variant(out, tref.id, variant_id), ")." }
                }
            },
            c.field_name(out, tref.id, variant_id, field_id),
        },
    }
}

impl Pretty for PolyTraitDeclRef {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        self.pretty_as_for(c, out)
    }
}

impl PolyTraitDeclRef {
    fn format_as_pred(&self, c: &FmtCtx, out: &mut Output) {
        self.pretty_as_for_with(
            c,
            out,
            |c, out, pred| pretty! { "(", pred.format_as_pred(c, out), ")" },
        )
    }
}

impl Pretty for PolyTraitRef {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        self.0.pretty_as_for(c, out)
    }
}

impl PolyTraitRef {
    fn trait_proof(&self, id: TraitClauseId, c: &FmtCtx, out: &mut Output) {
        self.0.pretty_as_for_with(c, out, |c, out, trait_ref| {
            pretty! {
                "proof ", id.format_as_implied(c, out), ": (",
                trait_ref.trait_decl_ref.format_as_pred(c, out), ") = ", trait_ref,
            }
        })
    }
}

impl Pretty for Attribute {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            Attribute::Opaque => pretty! { "#[charon::opaque]" },
            Attribute::Exclude => pretty! { "#[charon::exclude]" },
            Attribute::Rename(name) => pretty! { "#[charon::rename(\"", name, "\")]" },
            Attribute::VariantsPrefix(prefix) => {
                pretty! { "#[charon::variants_prefix(\"", prefix, "\")]" }
            }
            Attribute::VariantsSuffix(suffix) => {
                pretty! { "#[charon::variants_suffix(\"", suffix, "\")]" }
            }
            Attribute::Transparent => pretty! { "#[charon::transparent]" },
            Attribute::IsContract { kind, target } => pretty! {
                "#[charon::contract(kind = ", c.quoted(out, |c, out| pretty! { kind }), ", for = ",
                c.quoted(out, |c, out| pretty! { target }), ")]",
            },
            Attribute::HasContract { kind, contract } => pretty! {
                "#[charon::has_contract(kind = ", c.quoted(out, |c, out| pretty! { kind }), ", contract = ",
                ItemId::Fun(*contract), ")]",
            },
            Attribute::DocComment(comment) => {
                pretty! { for (i, line) in comment.lines().enumerate() { if i > 0 { nl }, "///", line } }
            }
            Attribute::Builtin(kind) => pretty! { "#[", kind, "]" },
            Attribute::Unknown(attr) => pretty! { "#[", attr, "]" },
        }
    }
}

impl_display_via_ctx!(from_rustc::AttributeKind);
/// Print a built-in attribute the way it is written in the source.
impl Pretty for from_rustc::AttributeKind {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        use from_rustc::AttributeKind;
        match self {
            AttributeKind::AutomaticallyDerived => pretty! { "automatically_derived" },
            AttributeKind::Cold => pretty! { "cold" },
            AttributeKind::Deprecated { deprecation, .. } => {
                let has_since = !matches!(
                    deprecation.since,
                    from_rustc::DeprecatedSince::Unspecified | from_rustc::DeprecatedSince::Err
                );
                let has_note = deprecation.note.is_some();
                pretty! {
                    "deprecated",
                    if has_since || has_note {
                        "(", if has_since { "since = \"" }, match &deprecation.since {
                            from_rustc::DeprecatedSince::RustcVersion(v) => {
                                pretty! { v.major, ".", v.minor, ".", v.patch }
                            }
                            from_rustc::DeprecatedSince::Future => pretty! { "future" },
                            from_rustc::DeprecatedSince::NonStandard(since) => pretty! { since },
                            from_rustc::DeprecatedSince::Unspecified
                            | from_rustc::DeprecatedSince::Err => pretty! {},
                        },
                        if has_since { "\"" }, if has_since && has_note { ", " },
                        if let Some(note) = &deprecation.note { "note = \"", note.name, "\"" },
                        ")",
                    },
                }
            }
            AttributeKind::ExportName { name, .. } => pretty! { "export_name = \"", name, "\"" },
            AttributeKind::Fundamental => pretty! { "fundamental" },
            AttributeKind::Ignore { reason, .. } => {
                pretty! { "ignore", if let Some(reason) = reason { " = \"", reason, "\"" } }
            }
            AttributeKind::Inline(inline, _) => pretty! {
                match inline {
                    from_rustc::InlineAttr::None => "inline",
                    from_rustc::InlineAttr::Hint => "inline(hint)",
                    from_rustc::InlineAttr::Always => "inline(always)",
                    from_rustc::InlineAttr::Never => "inline(never)",
                    from_rustc::InlineAttr::Force { .. } => "rustc_force_inline",
                },
            },
            AttributeKind::LinkSection { name } => pretty! { "link_section = \"", name, "\"" },
            AttributeKind::Linkage(linkage, _) => {
                let linkage = match linkage {
                    from_rustc::Linkage::AvailableExternally => "available_externally",
                    from_rustc::Linkage::ExternalWeak => "extern_weak",
                    from_rustc::Linkage::External => "external",
                    from_rustc::Linkage::Internal => "internal",
                    from_rustc::Linkage::LinkOnceAny => "linkonce",
                    from_rustc::Linkage::LinkOnceODR => "linkonce_odr",
                    from_rustc::Linkage::WeakAny => "weak",
                    from_rustc::Linkage::WeakODR => "weak_odr",
                };
                pretty! { "linkage = \"", linkage, "\"" }
            }
            AttributeKind::MayDangle(_) => pretty! { "may_dangle" },
            AttributeKind::Naked(_) => pretty! { "naked" },
            AttributeKind::NoLink => pretty! { "no_link" },
            AttributeKind::NoMangle(_) => pretty! { "no_mangle" },
            AttributeKind::NonExhaustive(_) => pretty! { "non_exhaustive" },
            AttributeKind::Optimize(optimize, _) => pretty! {
                match optimize {
                    from_rustc::OptimizeAttr::Default => "optimize(default)",
                    from_rustc::OptimizeAttr::DoNotOptimize => "optimize(none)",
                    from_rustc::OptimizeAttr::Speed => "optimize(speed)",
                    from_rustc::OptimizeAttr::Size => "optimize(size)",
                },
            },
            AttributeKind::RustcAlign { align, .. } => pretty! { "rustc_align(", align, ")" },
            AttributeKind::RustcAllocator => pretty! { "rustc_allocator" },
            AttributeKind::RustcAllocatorZeroed => pretty! { "rustc_allocator_zeroed" },
            AttributeKind::RustcAllocatorZeroedVariant { name } => {
                pretty! { "rustc_allocator_zeroed_variant = \"", name, "\"" }
            }
            AttributeKind::RustcDeallocator => pretty! { "rustc_deallocator" },
            AttributeKind::RustcIntrinsic { llvm } => {
                pretty! {
                    "rustc_intrinsic", if let Some(llvm) = llvm { "(llvm = \"", llvm, "\")" },
                }
            }
            AttributeKind::RustcNoWritable => pretty! { "rustc_no_writable" },
            AttributeKind::RustcNonnullOptimizationGuaranteed => {
                pretty! { "rustc_nonnull_optimization_guaranteed" }
            }
            AttributeKind::RustcReallocator => pretty! { "rustc_reallocator" },
            AttributeKind::RustcTestEntrypointMarker => pretty! { "test" },
            AttributeKind::ShouldPanic { reason } => pretty! {
                "should_panic", if let Some(reason) = reason { "(expected = \"", reason, "\")" },
            },
            AttributeKind::TargetFeature {
                features,
                was_forced,
                ..
            } => {
                let key = match was_forced {
                    false => "enable",
                    true => "force",
                };
                pretty! {
                    "target_feature(", key, " = \"",
                    for (feature, _) in features join with "," { feature }, "\")",
                }
            }
            AttributeKind::TrackCaller(_) => pretty! { "track_caller" },
        }
    }
}

impl_display_via_ctx!(RawAttribute);
impl Pretty for RawAttribute {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.path, if let Some(args) = &self.args { "(", args, ")" } }
    }
}

impl Pretty for Byte {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            Byte::Value(x) => pretty! { hex_byte(*x) },
            Byte::Uninit => pretty! { "--" },
            Byte::Provenance(frag) => {
                let offset = frag.offset.to_bits();
                pretty! {
                    "&", frag.provenance, if offset != 0 { "+", offset }, "[", frag.index, "]",
                }
            }
        }
    }
}

impl Pretty for GlobalProvenance {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            GlobalProvenance::Global(g) => pretty! { g },
            GlobalProvenance::Function(func, _) => pretty! { func },
            GlobalProvenance::TypeId(ty) => pretty! { "TypeId(", ty, ")" },
        }
    }
}

impl ConstantExpr {
    fn format_as_match_pattern(&self, c: &FmtCtx, out: &mut Output) {
        match self.kind() {
            ConstantExprKind::Discriminant(type_ref, variant_id) => {
                c.enum_variant(out, type_ref.id, *variant_id)
            }
            _ => pretty! { self },
        }
    }
}

impl_display_via_ctx!(ConstantExpr);
impl Pretty for ConstantExpr {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self.kind() {
            ConstantExprKind::Integer(v) => pretty! { v },
            ConstantExprKind::Float(v) => pretty! { v },
            ConstantExprKind::Bool(v) => pretty! { v },
            ConstantExprKind::Char(v) => pretty! { "'", escape_char(*v), "'" },
            ConstantExprKind::Str(v) => pretty! { "\"", escape_str(v), "\"" },
            ConstantExprKind::ByteStr(v) => pretty! { "[", v join with ", ", "]" },
            ConstantExprKind::Adt(variant_id, values) => {
                let ty_ref = self.ty().as_adt().unwrap();
                if ty_ref.is_tuple() {
                    pretty! { "(", values join with ", ", if values.len() == 1 { "," }, ")" }
                } else {
                    pretty! {
                        match variant_id {
                            None => pretty! { ty_ref.id },
                            Some(variant_id) => c.enum_variant(out, ty_ref.id, *variant_id),
                        }, " { ",
                        for (field_id, val) in values.iter_enumerated() join with ", " {
                            c.field_name(out, ty_ref.id, *variant_id, field_id), ": ", val,
                        }, " }",
                    }
                }
            }
            ConstantExprKind::Array(values) => pretty! { "[", values join with ", ", "]" },
            ConstantExprKind::Repeat { value, count, .. } => {
                pretty! { "[", value, "; ", count, "]" }
            }
            ConstantExprKind::Global(global_ref) => pretty! { global_ref },
            ConstantExprKind::TraitConst(trait_ref, const_id) => {
                pretty! { trait_ref, "::", c.assoc_const_name(out, trait_ref.trait_id(), *const_id) }
            }
            ConstantExprKind::VTableRef(trait_ref) => pretty! { "&vtable_of(", trait_ref, ")" },
            ConstantExprKind::Discriminant(type_ref, variant_id) => {
                pretty! { "discriminant_of(", c.enum_variant(out, type_ref.id, *variant_id), ")" }
            }
            ConstantExprKind::Ref(cv, meta) => match meta {
                Some(meta) => pretty! { "&", cv, " with_metadata(", meta, ")" },
                None => pretty! { "&", cv },
            },
            ConstantExprKind::Ptr(rk, cv, meta) => {
                let rk = match rk {
                    RefKind::Mut => "&raw mut",
                    RefKind::Shared => "&raw const",
                };
                match meta {
                    Some(meta) => pretty! { rk, " ", cv, " with_metadata(", meta, ")" },
                    None => pretty! { rk, " ", cv },
                }
            }
            ConstantExprKind::Var(id) => pretty! { id },
            ConstantExprKind::Call(fp, args) => pretty! { fp, "(", args join with ", ", ")" },
            ConstantExprKind::FnDef(fp) => pretty! { fp },
            ConstantExprKind::FnPtr(fp) => pretty! { "fnptr(", fp, ")" },
            ConstantExprKind::Cast(value, kind) => pretty! { kind, "(", value, ")" },
            ConstantExprKind::TypeId(ty) => pretty! { "TypeId(", ty, ")" },
            ConstantExprKind::SizeOf(ty) => pretty! { "size_of::<", ty, ">()" },
            ConstantExprKind::AlignOf(ty) => pretty! { "align_of::<", ty, ">()" },
            ConstantExprKind::OffsetOf(ty, variant, field) => pretty! {
                "offset_of(", ty, ".",
                if let Some(variant) = variant { c.enum_variant_name(out, ty.id, *variant), "." },
                c.field_name(out, ty.id, *variant, *field), ")",
            },
            ConstantExprKind::PtrNoProvenance(v) => pretty! { "no-provenance ", v },
            ConstantExprKind::ExternSymbol(name) => pretty! { "&raw const <extern:", name, ">" },
            ConstantExprKind::RawMemory(bytes) => {
                pretty! { "RawMemory(", bytes join with ", ", ")" }
            }
            ConstantExprKind::Opaque(cause) => pretty! { "Opaque(", cause, ")" },
        }
    }
}

impl_display_via_ctx!(ReprOptions);
impl Pretty for ReprOptions {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let algorithm = match self.repr_algo {
            ReprAlgorithm::Rust => "Rust",
            ReprAlgorithm::C => "C",
            ReprAlgorithm::Simd => "simd",
        };
        pretty! {
            "repr(", algorithm,
            if let Some(modifier) = &self.align_modif {
                match modifier {
                    AlignmentModifier::Align(align) => pretty! { ", align(", align, ")" },
                    AlignmentModifier::Pack(pack) => pretty! { ", packed(", pack, ")" },
                },
            },
            if self.transparent { ", transparent" },
            if let Some(int_ty) = self.explicit_discr_type { ", discriminant ", int_ty }, ")",
        }
    }
}

impl Pretty for Size {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            match &self.chosen {
                Some(chosen) => pretty! { chosen },
                None => pretty! { "?" },
            },
            if let Some(guarantee) = &self.guarantee { " (guaranteed: ", guarantee, ")" },
        }
    }
}

impl_display_via_ctx!(SizeExpr);
impl Pretty for SizeExpr {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self.kind() {
            SizeExprKind::Constant(constant) => pretty! { constant },
            SizeExprKind::FromMetadata(metadata) => pretty! { metadata },
            SizeExprKind::Max(values) => pretty! { "max(", values join with ", ", ")" },
            SizeExprKind::Min(values) => pretty! { "min(", values join with ", ", ")" },
            SizeExprKind::Plus(left, right) => pretty! { "(", left, " + ", right, ")" },
            SizeExprKind::Scale(base, multiplier) => pretty! { "(", base, " * ", multiplier, ")" },
            SizeExprKind::AtLeast(value) => pretty! { "at_least(", value, ")" },
            SizeExprKind::AlignTo { base, target_align } => {
                pretty! { "align_to(", base, ", ", target_align, ")" }
            }
            SizeExprKind::IfInhabited {
                ty,
                then_size,
                else_size,
            } => pretty! { "if_inhabited(", ty, ", ", then_size, ", ", else_size, ")" },
        }
    }
}

impl Pretty for Region {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            Region::Lub(ty) => pretty! { "'lub<", ty, ">" },
            Region::Static => pretty! { "'static" },
            Region::Var(var) => pretty! { var },
            Region::Body(id) => pretty! { "'", id },
            Region::Erased => pretty! { "'_" },
        }
    }
}

impl<T> RegionBinder<T> {
    /// The bound regions and their outlives constraints, in a context where they are bound.
    fn pretty_params(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            &self.regions join with ", ",
            if !self.outlives.is_empty() {
                if !self.regions.is_empty() { " " }, "where ",
                for pred in &self.outlives join with ", " { pred.pretty_as_for(c, out) },
            },
        }
    }

    /// `for<params> `, if there are params, in a context where they are bound.
    fn pretty_for(&self, c: &FmtCtx, out: &mut Output) {
        let has_params = !self.regions.is_empty() || !self.outlives.is_empty();
        pretty! { if has_params { "for<", self.pretty_params(c, out), "> " } }
    }

    /// Formats the binder as `for<params> value`, with `value` formatted by `pretty_inner`.
    fn pretty_as_for_with(
        &self,
        c: &FmtCtx,
        out: &mut Output,
        pretty_inner: impl FnOnce(&FmtCtx, &mut Output, &T),
    ) {
        let c = &c.push_bound_regions(&self.regions);
        pretty! { self.pretty_for(c, out), pretty_inner(c, out, &self.skip_binder) }
    }
}

impl<T: Pretty> RegionBinder<T> {
    /// Formats the binder as `for<params> value`.
    pub fn pretty_as_for(&self, c: &FmtCtx, out: &mut Output) {
        self.pretty_as_for_with(c, out, |c, out, x| pretty! { x })
    }
}

impl Pretty for RegionDbVar {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        bound_var(
            c,
            out,
            *self,
            "'_",
            |g, id| g.regions.get(id),
            |v| v.name.as_deref(),
        )
    }
}

impl Pretty for RegionParam {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let depth = c.binder_depth();
        pretty! {
            if self.mutability.is_mutable() { "mut " }, match &self.name {
                Some(name) => pretty! { name },
                None => pretty! { "'_", self.index, if depth >= 2 { "_", depth - 1 } },
            },
        }
    }
}

impl_display_via_ctx!(Rvalue);
impl Pretty for Rvalue {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            Rvalue::Use(x, retag) => pretty! { if let WithRetag::No = retag { "noretag " }, x },
            Rvalue::Ref {
                place,
                kind: borrow_kind,
                ptr_metadata,
            } => {
                let borrow_kind = match borrow_kind {
                    BorrowKind::Shared => "&",
                    BorrowKind::Mut => "&mut ",
                    BorrowKind::TwoPhaseMut => "&two-phase-mut ",
                    BorrowKind::UniqueImmutable => "&uniq ",
                    BorrowKind::Shallow => "&shallow ",
                };
                // Hide unit metadata
                pretty! {
                    borrow_kind, place,
                    if !ptr_metadata.ty().is_unit() { " with_metadata(", ptr_metadata, ")" },
                }
            }
            Rvalue::RawPtr {
                place,
                kind: mutability,
                ptr_metadata,
            } => {
                let ptr_kind = match mutability {
                    RefKind::Shared => "&raw const ",
                    RefKind::Mut => "&raw mut ",
                };
                // Hide unit metadata
                pretty! {
                    ptr_kind, place,
                    if !ptr_metadata.ty().is_unit() { " with_metadata(", ptr_metadata, ")" },
                }
            }

            Rvalue::BinaryOp(binop, x, y) => pretty! { x, " ", binop, " ", y },
            Rvalue::UnaryOp(unop, x) => pretty! { unop, "(", x, ")" },
            Rvalue::NullaryOp(op) => pretty! { op },
            Rvalue::Discriminant(p) => pretty! { "@discriminant(", p, ")" },
            Rvalue::Aggregate(kind, ops) => match kind {
                AggregateKind::Adt(ty_ref, variant_id, field_id) => {
                    if ty_ref.is_tuple() {
                        pretty! { "(", ops join with ", ", if ops.len() == 1 { "," }, ")" }
                    } else {
                        pretty! {
                            match variant_id {
                                None => pretty! { ty_ref.id },
                                Some(variant_id) => c.enum_variant(out, ty_ref.id, *variant_id),
                            }, " { ",
                            for (i, op) in ops.iter().enumerate() join with ", " {
                                // There is only one operand when the field is given.
                                let field_id = field_id.unwrap_or(FieldId::new(i));
                                c.field_name(out, ty_ref.id, *variant_id, field_id), ": ", op,
                            }, " }",
                        }
                    }
                }
                AggregateKind::Array(..) => pretty! { "[", ops join with ", ", "]" },
                AggregateKind::RawPtr(_, rmut) => {
                    let mutability = match rmut {
                        RefKind::Shared => "const",
                        RefKind::Mut => "mut ",
                    };
                    pretty! { "*", mutability, " (", ops join with ", ", ")" }
                }
            },
            Rvalue::Repeat { operand, count, .. } => pretty! { "[", operand, "; ", count, "]" },
        }
    }
}

impl_display_via_ctx!(IntegerValue);
impl Pretty for IntegerValue {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            IntegerValue::Signed(ty, v) => pretty! { v, ty },
            IntegerValue::Unsigned(ty, v) => pretty! { v, ty },
        }
    }
}

impl Pretty for PlaceTypeConstraint {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let relation = match self.variance {
            Variance::Covariant => ":<",
            Variance::Invariant => ":=",
            Variance::Contravariant => ":>",
            Variance::Bivariant => panic!("bivariant place type constraint"),
            Variance::Unknown => panic!("place type constraint with unknown variance"),
        };
        pretty! { self.place, " ", relation, " ", self.ty }
    }
}

impl Pretty for BorrowckStatement {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            BorrowckStatement::FakeRead(place) => pretty! { "fake_read(", place, ")" },
            BorrowckStatement::SetType(constraint) => pretty! { "set ", constraint },
            BorrowckStatement::SetOutlives(pred) => pretty! { "set ", pred },
        }
    }
}

impl Pretty for ullbc::Statement {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        use ullbc::StatementKind;
        if c.hide_storage_statements()
            && (self.kind.is_storage_live() || self.kind.is_storage_dead())
        {
            pretty! {}
        } else {
            pretty! {
                for line in &self.comments_before { nl, "// ", line },
                nl, safety_comment(c, out, self), match &self.kind {
                    StatementKind::Assign(place, rvalue) => pretty! { place, " = ", rvalue },
                    StatementKind::Borrowck(statement) => pretty! { statement },
                    StatementKind::SetDiscriminant(place, variant_id) => {
                        pretty! { "@discriminant(", place, ") = ", variant_id }
                    }
                    StatementKind::StorageLive(var_id) => pretty! { "storage_live(", var_id, ")" },
                    StatementKind::StorageDead(var_id) => pretty! { "storage_dead(", var_id, ")" },
                    StatementKind::PlaceMention(place) => pretty! { "_ = ", place },
                    StatementKind::Assert { assert, on_failure } => pretty! {
                        assert, " else ", match on_failure {
                            AbortKind::Panic => pretty! { "panic(", assert.call, ")" },
                            _ => pretty! { on_failure },
                        },
                    },
                    StatementKind::Nop => pretty! { "nop" },
                }, ";",
            }
        }
    }
}

impl llbc::Statement {
    /// Whether the statement prints anything: hidden storage statements and nops without comments
    /// don't. Blocks only start new lines for the statements that print.
    fn is_printed(&self, c: &FmtCtx) -> bool {
        let hidden = c.hide_storage_statements()
            && (self.kind.is_storage_live() || self.kind.is_storage_dead());
        !hidden && !(self.kind.is_nop() && self.comments_before.is_empty())
    }
}

impl Pretty for llbc::Statement {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        use llbc::StatementKind;
        if self.kind.is_nop() {
            pretty! {
                for (i, line) in self.comments_before.iter().enumerate() { if i > 0 { nl }, "// ", line }
            }
        } else {
            pretty! {
                for line in &self.comments_before { "// ", line, nl }, safety_comment(c, out, self),
                match &self.kind {
                    StatementKind::Assign(place, rvalue) => pretty! { place, " = ", rvalue },
                    StatementKind::Borrowck(statement) => pretty! { statement },
                    StatementKind::SetDiscriminant(place, variant_id) => {
                        pretty! { "@discriminant(", place, ") = ", variant_id }
                    }
                    StatementKind::StorageLive(var_id) => pretty! { "storage_live(", var_id, ")" },
                    StatementKind::StorageDead(var_id) => pretty! { "storage_dead(", var_id, ")" },
                    StatementKind::PlaceMention(place) => pretty! { "_ = ", place },
                    StatementKind::Drop {
                        place,
                        fn_ptr,
                        kind,
                        on_unwind,
                    } => {
                        let kind = match kind {
                            DropKind::Precise => "drop",
                            DropKind::Conditional => "conditional_drop",
                        };
                        pretty! { kind, "[", fn_ptr, "] ", place, unwind_block(c, out, on_unwind) }
                    }
                    StatementKind::DropEmptyBox { place, on_unwind } => {
                        pretty! { "drop_empty_box ", place, unwind_block(c, out, on_unwind) }
                    }
                    StatementKind::Assert {
                        assert,
                        on_failure,
                        on_unwind,
                    } => pretty! {
                        assert, " else ", match on_failure {
                            AbortKind::Panic => pretty! { "panic(", assert.call, ")" },
                            _ => pretty! { on_failure },
                        },
                        unwind_block(c, out, on_unwind),
                    },
                    StatementKind::InlineAsm {
                        asm,
                        fallthrough,
                        labels,
                        on_unwind,
                    } => pretty! {
                        asm,
                        if fallthrough.is_some() || !labels.is_empty() {
                            " {", indent {
                                if let Some(target) = fallthrough {
                                    nl, "fallthrough => {", indent { target },
                                    nl, "}",
                                },
                                for (branch, target) in labels.iter_enumerated() {
                                    nl, "label ", branch.index(), " => {", indent { target },
                                    nl, "}",
                                },
                            }, nl, "}",
                        },
                        unwind_block(c, out, on_unwind),
                    },
                    StatementKind::Call {
                        call,
                        dest,
                        on_unwind,
                    } => pretty! { dest, " = ", call, unwind_block(c, out, on_unwind) },
                    StatementKind::Panic { call, on_unwind } => {
                        pretty! { "panic(", call, ")", unwind_block(c, out, on_unwind) }
                    }
                    StatementKind::UndefinedBehavior => pretty! { AbortKind::UndefinedBehavior },
                    StatementKind::UnwindTerminate(reason, _) => {
                        pretty! { AbortKind::UnwindTerminate(*reason) }
                    }
                    StatementKind::Return => pretty! { "return" },
                    StatementKind::UnwindResume => pretty! { "unwind_continue" },
                    StatementKind::Break(index) => pretty! { "break ", index },
                    StatementKind::Continue(index) => pretty! { "continue ", index },
                    StatementKind::Switch { data, branches } => match &data.scrutinee {
                        SwitchScrutinee::Value(discr) if let Some((t, e)) = data.as_if() =>
                            pretty! {
                                "if ", discr, " {", indent { &branches[t] },
                                nl, "} else {", indent { &branches[e] }, nl, "}",
                            },
                        SwitchScrutinee::Value(discr) => pretty! {
                            "switch ", discr, " {",
                            indent { switch_arms(c, out, data, branches, |c, out, value| pretty! { value }) },
                            nl, "}",
                        },
                        SwitchScrutinee::Discriminant(discr) => pretty! {
                            "match ", discr, " {",
                            indent {
                                switch_arms(c, out, data, branches, |c, out, value| {
                                    value.format_as_match_pattern(c, out)
                                }),
                            },
                            nl, "}",
                        },
                    },
                    StatementKind::Loop(body) => pretty! { "loop {", indent { body }, nl, "}" },
                    StatementKind::Nop => unreachable!(),
                },
            }
        }
    }
}

/// The arms of a switch, with their cases formatted by `pretty_case`.
fn switch_arms(
    c: &FmtCtx,
    out: &mut Output,
    data: &SwitchData,
    branches: &IndexVec<BranchId, llbc::Block>,
    pretty_case: impl Fn(&FmtCtx, &mut Output, &ConstantExpr),
) {
    pretty! {
        for (branch_id, st) in branches.iter_enumerated() {
            let cases = data
            .branches
            .iter()
            .filter(|(_, b)| *b == branch_id)
            .collect_vec();
            let is_fallback = data.fallback == Some(branch_id);
            nl, for (value, _) in &cases join with " | " { pretty_case(c, out, value) },
            if is_fallback || cases.is_empty() { if !cases.is_empty() { " | " }, "_" }, " => {",
            indent { st }, nl, "},",
        },
    }
}

impl Pretty for SwitchScrutinee {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            SwitchScrutinee::Value(operand) => pretty! { operand },
            SwitchScrutinee::Discriminant(place) => pretty! { place },
        }
    }
}

impl Pretty for Terminator {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let kind = |c: &FmtCtx, out: &mut Output| match &self.kind {
            TerminatorKind::Goto { target } => pretty! { "goto bb", target },
            TerminatorKind::Switch { data, branches } => {
                if let Some((then_branch, else_branch)) = data.as_if() {
                    let true_block = branches[then_branch];
                    let false_block = branches[else_branch];
                    pretty! {
                        "if ", data.scrutinee, " -> bb", true_block, " else -> bb", false_block,
                    }
                } else {
                    pretty! {
                        match &data.scrutinee {
                            SwitchScrutinee::Value(discr) => pretty! { "switch ", discr },
                            SwitchScrutinee::Discriminant(place) => pretty! { "match ", place },
                        }, " -> ",
                        for (value, branch_id) in &data.branches join with ", " {
                            value.format_as_match_pattern(c, out), ": bb", branches[*branch_id],
                        },
                        if let Some(branch_id) = data.fallback {
                            if !data.branches.is_empty() { ", " }, "otherwise: bb",
                            branches[branch_id],
                        },
                    }
                }
            }
            TerminatorKind::Call {
                call,
                dest,
                target,
                on_unwind,
            } => pretty! { dest, " = ", call, " -> bb", target, " (unwind: bb", on_unwind, ")" },
            TerminatorKind::Drop {
                kind,
                place,
                fn_ptr,
                target,
                on_unwind,
            } => {
                let kind = match kind {
                    DropKind::Precise => "drop",
                    DropKind::Conditional => "conditional_drop",
                };
                pretty! {
                    kind, "[", fn_ptr, "] ", place, " -> bb", target, " (unwind: bb", on_unwind,
                    ")",
                }
            }
            TerminatorKind::DropEmptyBox {
                place,
                target,
                on_unwind,
            } => pretty! {
                "drop_empty_box ", place, " -> bb", target, " (unwind: bb", on_unwind, ")",
            },
            TerminatorKind::Assert {
                assert,
                target,
                on_unwind,
            } => pretty! { "assert ", assert, " -> bb", target, " (unwind: bb", on_unwind, ")" },
            TerminatorKind::InlineAsm {
                asm,
                fallthrough,
                labels,
                on_unwind,
            } => {
                pretty! {
                    asm, " -> ",
                    if let Some(target) = fallthrough { "fallthrough: bb", target, ", " },
                    for (branch, target) in labels.iter_enumerated() {
                        "label ", branch.index(), ": bb", target, ", ",
                    }, "unwind: bb", on_unwind,
                }
            }
            TerminatorKind::Panic { call, on_unwind } => {
                pretty! { "panic(", call, ") -> (unwind: bb", on_unwind, ")" }
            }
            TerminatorKind::UndefinedBehavior => pretty! { AbortKind::UndefinedBehavior },
            TerminatorKind::UnwindTerminate(reason, _) => {
                pretty! { AbortKind::UnwindTerminate(*reason) }
            }
            TerminatorKind::Return => pretty! { "return" },
            TerminatorKind::UnwindResume => pretty! { "unwind_continue" },
        };
        pretty! {
            for line in &self.comments_before { nl, "// ", line },
            nl, safety_comment(c, out, self), kind(c, out),
        }
    }
}

impl Pretty for TraitParam {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let depth = c.binder_depth();
        pretty! {
            self.clause_id.format_as_required(c, out), if depth > 1 { "_", depth - 1 }, ": ",
            self.trait_.format_as_pred(c, out),
        }
    }
}

impl TraitClauseId {
    pub(crate) fn format_as_implied(self, c: &FmtCtx, out: &mut Output) {
        pretty! { "ImpliedClause", self }
    }

    pub(crate) fn format_as_required(self, c: &FmtCtx, out: &mut Output) {
        pretty! { "TraitClause", self }
    }
}

impl Pretty for TraitDecl {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        // Update the context
        let c = &c.set_generics(&self.generics);

        let keyword = |c: &FmtCtx, out: &mut Output| {
            pretty! {
                match &self.impl_restriction {
                    ImplRestriction::Unrestricted => pretty! {},
                    ImplRestriction::Restricted(name) => pretty! { "impl(in ", name, ") " },
                },
                if self.is_unsafe { "unsafe " }, if self.is_auto { "auto " }, "trait",
            }
        };
        self.item_meta
            .item_intro(c, out, keyword, ItemId::TraitDecl(self.def_id));

        let any_item = !self.implied_clauses.is_empty()
            || !self.consts.is_empty()
            || !self.types.is_empty()
            || !self.methods.is_empty();
        pretty! {
            self.generics.pretty_bracketed(c, out), self.generics.pretty_where(c, out),
            if any_item {
                nl, "{", indent {
                    for clause in self.implied_clauses.iter() {
                        nl, "proof ", clause.clause_id.format_as_implied(c, out), ": ",
                        clause.trait_.format_as_pred(c, out),
                    },
                    for assoc_const in self.consts.iter() {
                        nl, "const ", assoc_const.name, " : ", assoc_const.ty,
                    },
                    for assoc_ty in self.types.iter() {
                        let c = &c.push_params(&assoc_ty.params);
                        let implied_clauses = &assoc_ty.skip_binder.implied_clauses;
                        let has_clauses = assoc_ty.params.has_predicates();
                        nl, "type ", assoc_ty.name(),
                        if assoc_ty.params.has_explicits() {
                            "<", assoc_ty.params.pretty_params(c, out), ">",
                        },
                        if let Some(default) = &assoc_ty.skip_binder.default {
                            " = ", default.value,
                        },
                        if has_clauses || !implied_clauses.is_empty() {
                            nl, "where", indent {
                                assoc_ty.params.pretty_clauses(c, out, true, true),
                                for (i, clause) in implied_clauses.iter().enumerate() {
                                    if has_clauses || i > 0 { "," },
                                    nl, "proof ", clause.clause_id.format_as_implied(c, out),
                                    ": ", clause.trait_.format_as_pred(c, out),
                                },
                            }, ";",
                        },
                    },
                    for method in self.methods.iter() {
                        for attr in &method.skip_binder.item_meta.attr_info.attributes {
                            if !attr.is_doc_comment() { nl, attr },
                        },
                        nl, "fn ", method.name(),
                        method.pretty_with(c, out, |c, out, method| match &method.default {
                            Some(fn_ref) => pretty! { " = ", fn_ref },
                            None => pretty! { ";" },
                        }),
                    },
                    match &self.vtable {
                        Some(vtb_ref) => pretty! { nl, "vtable: ", vtb_ref },
                        None => pretty! { nl, "non-dyn-compatible" },
                    },
                }, nl, "}",
            },
        }
    }
}

impl Pretty for TraitDeclId {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { ItemId::TraitDecl(*self) }
    }
}

impl Pretty for TraitDeclRef {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.id, self.generics }
    }
}

impl TraitDeclRef {
    /// Split off the `Self` type. The returned `TraitDeclRef` has incorrect generics. The returned
    /// `Self` is `None` for monomorphized traits.
    pub fn split_self(&self) -> (Option<Ty>, Self) {
        let mut pred = self.clone();
        let self_ty = pred.generics.types.remove_and_shift_ids(TypeVarId::ZERO);
        (self_ty, pred)
    }

    fn format_as_pred(&self, c: &FmtCtx, out: &mut Output) {
        let (self_ty, pred) = self.split_self();
        match self_ty {
            Some(self_ty) => pretty! { self_ty, ": ", pred },
            // Monomorphized traits don't have self types.
            None => pretty! { pred },
        }
    }

    fn format_as_impl(&self, c: &FmtCtx, out: &mut Output) {
        let (self_ty, pred) = self.split_self();
        match self_ty {
            Some(self_ty) => pretty! { pred, " for ", self_ty },
            // Monomorphized traits don't have self types.
            None => pretty! { pred },
        }
    }
}

impl Pretty for TraitImpl {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let trait_id = self.impl_trait.id;
        pretty! {
            "// Full name: ", self.item_meta.name.full_name(c, out),
            nl, unsafe_to_comments(c, out, ItemId::TraitImpl(self.def_id)),
        }

        // Update the context
        let c = &c.set_generics(&self.generics);

        let any_item = !self.implied_trait_refs.is_empty()
            || !self.consts.is_empty()
            || !self.types.is_empty()
            || !self.methods.is_empty();
        pretty! {
            if self.is_unsafe { "unsafe " }, "impl", self.generics.pretty_bracketed(c, out),
            if let Some(short_name) = trait_impl_short_name(c, self.def_id) {
                " \"", short_name, "\"",
            }, " ",
            if self.is_negative { "!" }, self.impl_trait.format_as_impl(c, out),
            self.generics.pretty_where(c, out), if self.generics.has_predicates() { nl } else { " " },
            "{", indent {
                if any_item {
                    for (id, trait_ref) in self.implied_trait_refs.iter_enumerated() {
                        nl, trait_ref.trait_proof(id, c, out),
                    },
                    for (const_id, global) in self.consts.iter_enumerated() {
                        nl, "const ", c.assoc_const_name(out, trait_id, const_id), " = ", global,
                    },
                    for (type_id, assoc_ty) in self.types.iter_enumerated() {
                        let c = &c.push_params(&assoc_ty.params);
                        let implied_trait_refs = &assoc_ty.skip_binder.implied_trait_refs;
                        let has_clauses = assoc_ty.params.has_predicates();
                        nl, "type ", c.assoc_type_name(out, trait_id, type_id),
                        if assoc_ty.params.has_explicits() {
                            "<", assoc_ty.params.pretty_params(c, out), ">",
                        }, " = ", assoc_ty.skip_binder.value,
                        if has_clauses || !implied_trait_refs.is_empty() {
                            nl, "where", indent {
                                assoc_ty.params.pretty_clauses(c, out, true, true),
                                for (i, (id, trait_ref)) in
                                    implied_trait_refs.iter_enumerated().enumerate()
                                {
                                    if has_clauses || i > 0 { "," },
                                    nl, trait_ref.trait_proof(id, c, out),
                                },
                            }, ";",
                        },
                    },
                    for (method_id, bound_fn) in self.methods.iter_enumerated() {
                        nl, "fn ", c.method_name(out, trait_id, method_id),
                        bound_fn.pretty_with(c, out, |c, out, fn_ref| pretty! { " = ", fn_ref }),
                    },
                },
                match &self.vtable {
                    VTableDecl::VTable(vtb_ref) => pretty! { nl, "vtable: ", vtb_ref },
                    VTableDecl::Lazy => pretty! { nl, "vtable: lazy" },
                    VTableDecl::Unknown(msg) => pretty! { nl, "vtable: unknown // ", msg },
                    VTableDecl::NotDynCompatible => pretty! { nl, "non-dyn-compatible" },
                },
            }, nl, "}",
        }
    }
}

impl Pretty for TraitImplId {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { ItemId::TraitImpl(*self) }
    }
}

impl Pretty for TraitImplRef {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.id, self.generics }
    }
}

impl_display_via_ctx!(TraitItemName);
impl Pretty for TraitItemName {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.0 }
    }
}

impl Pretty for TraitRef {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match &self.kind {
            TraitRefKind::SelfId => pretty! { "Self" },
            TraitRefKind::ParentClause(sub, clause_id, args) => {
                pretty! { sub, "::", clause_id.format_as_implied(c, out), args }
            }
            TraitRefKind::ItemClause {
                trait_ref,
                type_id,
                generics,
                clause_id,
                clause_args,
            } => {
                pretty! {
                    trait_ref, "::", c.assoc_type_name(out, trait_ref.trait_id(), *type_id), generics,
                    "::", clause_id.format_as_implied(c, out), clause_args,
                }
            }
            TraitRefKind::TraitImpl(impl_ref) => pretty! { impl_ref },
            TraitRefKind::Clause(id, args) => pretty! { id, args },
            TraitRefKind::BuiltinOrAuto { types, .. } => {
                let trait_id = self.trait_decl_ref.id;
                pretty! {
                    "{built_in impl ", self.trait_decl_ref.format_as_impl(c, out),
                    if !types.is_empty() {
                        " where ",
                        for (type_id, assoc_ty) in types.iter_indexed() join with ", " {
                            c.assoc_type_name(out, trait_id, type_id), "  = ", assoc_ty.value,
                        },
                    }, "}",
                }
            }
            TraitRefKind::Dyn => pretty! { self.trait_decl_ref },
            TraitRefKind::Unknown(msg) => pretty! { "UNKNOWN(", msg, ")" },
        }
    }
}

impl Pretty for TraitTypeConstraint {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            self.trait_ref, "::", c.assoc_type_name(out, self.trait_ref.trait_id(), self.type_id),
            " = ", self.ty,
        }
    }
}

impl Pretty for Ty {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self.kind() {
            // Print tuples as `(T1, T2, ...)` instead of `(_, _, ...)<T1, T2, ...>`.
            TyKind::Adt(tref)
                if tref.is_tuple()
                    && let Some(krate) = c.get_crate() =>
            {
                let fields = self.as_tuple_fields(krate);
                pretty! { "(", &fields join with ", ", if fields.len() == 1 { "," }, ")" }
            }
            TyKind::Adt(tref) if tref.is_str() => pretty! { "str" },
            TyKind::Adt(tref) => pretty! { tref },
            TyKind::TypeVar(id) => pretty! { id },
            TyKind::Scalar(kind) => pretty! { kind },
            TyKind::Never => pretty! { "!" },
            TyKind::Pattern(ty, pat) => pretty! { ty, " is ", pat },
            TyKind::Ref(r, ty, kind) => {
                pretty! { "&", r, " ", if let RefKind::Mut = kind { "mut " }, ty }
            }
            TyKind::RawPtr(ty, kind) => {
                let kind = match kind {
                    RefKind::Shared => "const",
                    RefKind::Mut => "mut",
                };
                pretty! { "*", kind, " ", ty }
            }
            TyKind::Array(ty, len, _) => pretty! { "[", ty, "; ", len, "]" },
            TyKind::Slice(ty, _) => pretty! { "[", ty, "]" },
            TyKind::TraitType(trait_ref, type_id, generics) => pretty! {
                trait_ref, "::", c.assoc_type_name(out, trait_ref.trait_id(), *type_id), generics,
            },
            TyKind::DynTrait(pred) => pretty! { "(dyn ", pred, ")" },
            TyKind::FnPtr(io) => pretty! { io },
            TyKind::FnDef(binder) => binder.pretty_as_for(c, out),
            TyKind::PtrMetadata(ty) => pretty! { "PtrMetadata<", ty, ">" },
            TyKind::Error(msg) => pretty! { "type_error(\"", msg, "\")" },
        }
    }
}

impl Pretty for TypePattern {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            TypePattern::Range(start, end) => pretty! { start, "..=", end },
            TypePattern::OrPattern(patterns) => pretty! { "(", patterns join with " | ", ")" },
            TypePattern::NotNull => pretty! { "!null" },
        }
    }
}

impl Pretty for TypeDbVar {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        bound_var(
            c,
            out,
            *self,
            "@Type",
            |g, id| g.types.get(id),
            |v| Some(&v.name),
        )
    }
}

impl Pretty for TypeDecl {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        let keyword = match &self.kind {
            TypeDeclKind::Struct(..) => "struct",
            TypeDeclKind::Union(..) => "union",
            TypeDeclKind::Enum(..) => "enum",
            TypeDeclKind::Alias(..) => "type",
            TypeDeclKind::Opaque | TypeDeclKind::Error(..) => "opaque type",
        };
        self.item_meta.item_intro(
            c,
            out,
            |c, out| pretty! { keyword },
            ItemId::Type(self.def_id),
        );

        let c = &c.set_generics(&self.generics);
        let c = &c.set_current_type(self.def_id);

        let nl_or_space = |c: &FmtCtx, out: &mut Output| {
            pretty! { if self.generics.has_predicates() { nl } else { " " } }
        };
        let layouts = |c: &FmtCtx, out: &mut Output| {
            let layout_type_id = match &self.kind {
                TypeDeclKind::Alias(ty) => ty.as_adt().map(|tref| tref.id).unwrap_or(self.def_id),
                _ => self.def_id,
            };
            let c = &c.set_current_type(layout_type_id);
            // The rest of the heading of a layout, and the layout.
            let pretty_layout = |c: &FmtCtx, out: &mut Output, layout: &Layout| {
                pretty! { ":", layout.pretty(&c.set_line_prefix("// ").increase_indent(), out) }
            };
            let builtin = self.src.as_builtin().copied();
            pretty! {
                match self.layout.len() {
                    0 => pretty! { nl, "// layout: none" },
                    1 => {
                        let layout = self.layout.values().next().unwrap();
                        pretty! { nl, "// layout", pretty_layout(c, out, layout) }
                    }
                    _ => pretty! {
                        for (i, (target, layout)) in self.layout.iter().enumerate() {
                            if i > 0 { "\n" }, nl, "// layout for target `", target,
                            "`", pretty_layout(c, out, layout),
                        },
                    },
                },
                for (args, layouts) in &self.monomorphic_layouts {
                    let tref = TypeDeclRef::new(self.def_id, args.clone(), builtin);
                    let ty = TyKind::Adt(tref).into_ty();
                    for (target, layout) in layouts.iter() {
                        nl, "// layout of `", ty, "`",
                        if layouts.len() != 1 { " for target `", target, "`" },
                        pretty_layout(c, out, layout),
                    },
                },
            }
        };

        pretty! {
            self.generics.pretty_bracketed(c, out), self.generics.pretty_where(c, out), match &self.kind {
                TypeDeclKind::Struct(fields) => pretty! {
                    nl_or_space(c, out), "{",
                    if !fields.is_empty() { "\n", for field in fields { "  ", field, ",\n" } },
                    "}",
                },
                TypeDeclKind::Union(fields) => {
                    pretty! { nl_or_space(c, out), "{\n", for field in fields { "  ", field, ",\n" }, "}" }
                }
                TypeDeclKind::Enum(variants) => pretty! {
                    nl_or_space(c, out), "{\n",
                    for variant in variants { "  ", variant, ",\n" }, "}",
                },
                TypeDeclKind::Alias(ty) => pretty! { " = ", ty },
                TypeDeclKind::Opaque => pretty! {},
                TypeDeclKind::Error(msg) => pretty! { " = ERROR(", msg, ")" },
            },
            if c.include_layouts() { layouts(c, out) },
        }
    }
}

impl Pretty for TypeDeclId {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { ItemId::Type(*self) }
    }
}

impl Pretty for TypeDeclRef {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.id, self.generics }
    }
}

impl Pretty for TypeParam {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! { self.name }
    }
}

impl Pretty for UnOp {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            UnOp::Not => pretty! { "~" },
            UnOp::Neg(mode) => pretty! { mode, ".-" },
            UnOp::Cast(kind) => pretty! { kind },
            UnOp::VTableLookup(vtable, field) => pretty! {
                "vtable_lookup<", match vtable_field_name(c, vtable, field) {
                    Some(name) => pretty! { name },
                    None => pretty! { field },
                }, ">",
            },
        }
    }
}
/// The name of the field of the vtable struct `vtable` that holds `field`.
fn vtable_field_name<'a>(
    c: &FmtCtx<'a>,
    vtable: &TypeDeclRef,
    field: &VTableField,
) -> Option<&'a String> {
    let decl = c.get_crate()?.type_decls.get(vtable.id)?;
    let TypeDeclKind::Struct(fields) = &decl.kind else {
        return None;
    };
    let TypeSource::VTable { field_map, .. } = &decl.src else {
        return None;
    };
    let (id, _) = field_map
        .iter_enumerated()
        .find(|(_, entry)| *entry == field)?;
    Some(&fields.get(id)?.name)
}

impl Pretty for VTableField {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        match self {
            VTableField::Size => pretty! { "size" },
            VTableField::Align => pretty! { "align" },
            VTableField::Drop => pretty! { "drop" },
            VTableField::Method(id, _) => pretty! { "method_", id },
            VTableField::SuperTrait(id) => pretty! { "super_trait_", id },
        }
    }
}

impl_display_via_ctx!(Variant);
impl Pretty for Variant {
    fn pretty(&self, c: &FmtCtx, out: &mut Output) {
        pretty! {
            self.name, if !self.fields.is_empty() { " { ", &self.fields join with ", ", " }" },
        }
    }
}

impl VariantLayout {
    /// The layout of the variant `variant_id` of the current type.
    fn pretty_variant(&self, c: &FmtCtx, out: &mut Output, variant_id: VariantId) {
        pretty! {
            "{", indent {
                for (field_id, offset) in self.field_offsets.iter_enumerated() {
                    nl, "offset of ", c.current_field_name(out, variant_id, field_id), ": ", offset,
                    ",",
                },
                nl, "inhabited: ", self.inhabited, ",",
                nl, "tagger: [",
                for (offset, value) in &self.tagger join with ", " { offset, " := ", value }, "],",
            }, nl, "}",
        }
    }
}
