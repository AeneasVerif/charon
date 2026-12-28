// Check that types are consistent and unify body lifetimes (best-effort).
use derive_generic_visitor::*;
use index_vec::Idx;
use itertools::Itertools;
use petgraph::{graph::IndexType, unionfind::UnionFind};
use std::{borrow::Cow, fmt::Display};

use crate::{
    ast::*,
    errors::Level,
    formatter::{FmtCtx, IntoFormatter, Output},
    ids::IndexVec,
    pretty::Pretty,
    transform::utils::GenericsSource,
};

use crate::transform::{TransformCtx, ctx::TransformPass};

unsafe impl IndexType for RegionId {
    fn new(x: usize) -> Self {
        RegionId::new(x)
    }
    fn index(&self) -> usize {
        <RegionId as Idx>::index(*self)
    }
    fn max() -> Self {
        RegionId::new(RegionId::MAX_INDEX)
    }
}

#[derive(Visitor)]
struct TypeCheckVisitor<'a> {
    ctx: &'a TransformCtx,
    phase: Check,
    /// Tracks an enclosing span for error reporting.
    span: Span,
    /// Track the binders seen so far.
    // We can't keep the params by reference because the visitors don't tell us that everything
    // we're visiting has lifetime `'a`.
    binder_stack: BindingStack<GenericParams>,
    /// Remember the names of the types visited up to here.
    visit_stack: Vec<&'static str>,
    body_lt_unifier: Option<UnionFind<RegionId>>,
    /// Whether `body_lt_unifier` merged anything, i.e. whether the body needs rewriting.
    did_unify_lifetimes: bool,
    /// Defaulted methods may have contradictory premises like `Self::Item = bool` and
    /// `Self::Item = u32` which may equate entirely different types. We don't try to reason about
    /// this and instead accept this fact. It's fine because the original methods will be
    /// type-checked.
    /// Some tests where this matters: default-method-with-item-bound.6.rs,
    /// issue-1403-default-method-with-item-constraint
    accept_type_errors: bool,
}

impl VisitorWithSpan for TypeCheckVisitor<'_> {
    fn current_span(&mut self) -> &mut Span {
        &mut self.span
    }
}
impl VisitorWithBinderStack for TypeCheckVisitor<'_> {
    fn binder_stack_mut(&mut self) -> &mut BindingStack<GenericParams> {
        &mut self.binder_stack
    }
}

struct TypeError;

// TODO: Rewrite this with ZipAst rather than hand-writing the zip
impl TypeCheckVisitor<'_> {
    fn error(&self, message: impl Display) {
        let msg = format!(
            "Type error {}:\n{message}\n\
            Visitor stack:\n  {}\n\
            Binding stack (depth {}):\n  {}",
            self.phase.name(),
            self.visit_stack.iter().rev().join("\n  "),
            self.binder_stack.len(),
            self.binder_stack
                .iter_enumerated()
                .map(|(i, params)| format!("{i}: {params}"))
                .join("\n  "),
        );
        // This is a fatal error: the output llbc is inconsistent and should not be used.
        self.ctx.span_err(self.span, &msg, Level::ERROR);
    }

    fn match_regions(&mut self, a: &Region, b: &Region) -> Result<(), TypeError> {
        if let (Region::Llo(a), Region::Llo(b)) = (a, b) {
            return self.match_tys(a, b);
        }
        if let (Region::Body(a), Region::Body(b)) = (a, b)
            && let Some(unifier) = &mut self.body_lt_unifier
        {
            self.did_unify_lifetimes |= unifier.union(*a, *b);
        }
        Ok(())
    }

    /// Compare two types for equality. Because we can't use the full power of rustc's type
    /// equality, we err on the side of accepting.
    fn match_tys(&mut self, a: &Ty, b: &Ty) -> Result<(), TypeError> {
        if a == b {
            return Ok(());
        }
        match (a.kind(), b.kind()) {
            (TyKind::Adt(a), TyKind::Adt(b)) if a.id == b.id => {
                self.match_generics(&a.generics, &b.generics)?
            }
            (TyKind::Adt(a), TyKind::Adt(b))
                if self.ctx.options.monomorphize_with_frontend
                    && self.ctx.translated.item_name(a.id).mono_args().is_some()
                        != self.ctx.translated.item_name(b.id).mono_args().is_some() =>
            {
                // FIXME(#856): We translate traits polymorphiclaly, which can give rise to having
                // both the polymorphic and monomophized version of a same type, see e.g.
                // supertrait-with-generic-type-args.rs. We ignore that for now.
            }
            (TyKind::Scalar(a), TyKind::Scalar(b)) if a == b => {}
            (TyKind::Never, TyKind::Never) => {}
            (TyKind::Array(aty, ..), TyKind::Array(bty, ..)) => {
                self.match_tys(aty, bty)?;
            }
            (TyKind::Pattern(aty, apat), TyKind::Pattern(bty, bpat)) if apat == bpat => {
                self.match_tys(aty, bty)?;
            }
            (TyKind::Slice(aty, _), TyKind::Slice(bty, _)) => {
                self.match_tys(aty, bty)?;
            }
            (TyKind::Ref(aregion, aty, akind), TyKind::Ref(bregion, bty, bkind))
                if akind == bkind =>
            {
                self.match_regions(aregion, bregion)?;
                self.match_tys(aty, bty)?;
            }
            (TyKind::RawPtr(aty, akind), TyKind::RawPtr(bty, bkind)) if akind == bkind => {
                self.match_tys(aty, bty)?
            }
            (TyKind::DynTrait(..), TyKind::DynTrait(..)) => {}
            (TyKind::FnPtr(..), TyKind::FnPtr(..)) => {}
            (TyKind::FnDef(..), TyKind::FnDef(..)) => {}
            // We can't decide type equality, so we avoid false positives here.
            (TyKind::TypeVar(_), _) | (_, TyKind::TypeVar(_)) => {}
            (TyKind::TraitType(..), _) | (_, TyKind::TraitType(..)) => {}
            (TyKind::PtrMetadata(..), _) | (_, TyKind::PtrMetadata(..)) => {}
            (TyKind::Error(_), _) | (_, TyKind::Error(_)) => {}
            _ if self.accept_type_errors => {}
            _ => return Err(TypeError),
        }
        Ok(())
    }

    fn match_trait_decl_refs(
        &mut self,
        a: &TraitDeclRef,
        b: &TraitDeclRef,
    ) -> Result<(), TypeError> {
        if a.id != b.id {
            return Err(TypeError);
        }
        self.match_generics(&a.generics, &b.generics)?;
        Ok(())
    }

    fn match_poly_trait_decl_refs(
        &mut self,
        a: &PolyTraitDeclRef,
        b: &PolyTraitDeclRef,
    ) -> Result<(), TypeError> {
        if a == b {
            return Ok(());
        }
        self.match_trait_decl_refs(&a.clone().erase(), &b.clone().erase())
    }

    fn apply_poly_predicate(
        pred: PolyTraitDeclRef,
        args: &RegionArgs,
    ) -> Result<TraitDeclRef, TypeError> {
        if pred.regions.len() != args.regions.len() {
            return Err(TypeError);
        }
        Ok(pred.apply(args.clone()))
    }

    fn match_trait_ref_against_itself(&mut self, tref: &TraitRef) -> Result<(), TypeError> {
        let target_pred = match &tref.kind {
            TraitRefKind::Clause(var, args)
                if let Some(clause) = self.binder_stack.get_var(*var) =>
            {
                let (depth, _) = self.binder_stack.as_bound_var(*var);
                let pred = clause.trait_.clone().move_under_binders(depth);
                Self::apply_poly_predicate(pred, args)?
            }
            TraitRefKind::ParentClause(parent, clause_id, args)
                if let Some(tdecl) = self.ctx.translated.trait_decls.get(parent.trait_id())
                    && let Some(clause) = tdecl.implied_clauses.get(*clause_id) =>
            {
                let pred = clause
                    .trait_
                    .clone()
                    .try_substitute_with_tref(parent)
                    .map_err(|_| TypeError)?;
                Self::apply_poly_predicate(pred, args)?
            }
            TraitRefKind::ItemClause {
                trait_ref,
                type_id,
                generics,
                clause_id,
                clause_args,
            } if let Some(tdecl) = self.ctx.translated.trait_decls.get(trait_ref.trait_id())
                && let Some(assoc_ty) = tdecl.types.get(*type_id) =>
            {
                if !generics.matches(&assoc_ty.params) {
                    return Err(TypeError);
                }
                // Substitute the type with the trait generics.
                let assoc_ty = assoc_ty
                    .clone()
                    .try_substitute_with_tref(trait_ref)
                    .map_err(|_| TypeError)?;
                // Get the clause from the type and apply the GAT arguments to it.
                let pred = assoc_ty
                    .skip_binder
                    .implied_clauses
                    .get(*clause_id)
                    .ok_or(TypeError)?
                    .trait_
                    .clone()
                    .try_substitute_with_self(generics, &trait_ref.kind.clone().move_under_binder())
                    .map_err(|_| TypeError)?;
                Self::apply_poly_predicate(pred, clause_args)?
            }
            TraitRefKind::TraitImpl(trait_impl_ref)
                if let Some(timpl) = self.ctx.translated.trait_impls.get(trait_impl_ref.id) =>
            {
                timpl
                    .impl_trait
                    .clone()
                    .try_substitute(&trait_impl_ref.generics)
                    .map_err(|_| TypeError)?
            }
            _ => return Ok(()),
        };
        self.match_trait_decl_refs(&tref.trait_decl_ref, &target_pred)
    }

    fn match_poly_trait_ref_against_itself(
        &mut self,
        tref: &PolyTraitRef,
    ) -> Result<(), TypeError> {
        // Skip whatever we don't check in `match_trait_ref_against_itself`
        use TraitRefKind::*;
        if !matches!(
            tref.0.skip_binder.kind,
            Clause(..) | ParentClause(..) | ItemClause { .. } | TraitImpl(..)
        ) {
            return Ok(());
        }
        self.match_trait_ref_against_itself(&tref.clone().erase())
    }

    fn match_poly_trait_refs(
        &mut self,
        a: &PolyTraitRef,
        b: &PolyTraitRef,
    ) -> Result<(), TypeError> {
        if a == b {
            return Ok(());
        }
        self.match_poly_trait_decl_refs(&a.pred(), &b.pred())
    }

    fn match_generics(&mut self, a: &GenericArgs, b: &GenericArgs) -> Result<(), TypeError> {
        if a.regions.len() != b.regions.len()
            || a.types.len() != b.types.len()
            || a.const_generics.len() != b.const_generics.len()
            || a.trait_refs.len() != b.trait_refs.len()
        {
            return Err(TypeError);
        }
        for (a, b) in a.regions.iter().zip(b.regions.iter()) {
            self.match_regions(a, b)?;
        }
        for (a, b) in a.types.iter().zip(b.types.iter()) {
            self.match_tys(a, b)?;
        }
        for (a, b) in a.trait_refs.iter().zip(b.trait_refs.iter()) {
            self.match_poly_trait_refs(a, b)?;
        }
        Ok(())
    }
}

impl TypeCheckVisitor<'_> {
    fn check_concretization_ty_match(&self, src_ty: &Ty, tar_ty: &Ty) {
        match (src_ty.kind(), tar_ty.kind()) {
            (TyKind::Ref(.., src_kind), TyKind::Ref(.., tar_kind)) => {
                assert_eq!(src_kind, tar_kind);
            }
            (TyKind::RawPtr(.., src_kind), TyKind::RawPtr(.., tar_kind)) => {
                assert_eq!(src_kind, tar_kind);
            }
            (TyKind::Adt(src), TyKind::Adt(tar)) => {
                if !self.ctx.options.monomorphize_with_frontend {
                    assert_eq!(src.id, tar.id);
                } else {
                    // In mono `Box<dyn Trait> -> Box<T>`, have different declarations,
                    // so we compare names instead.
                    let instantiated_from = |id| self.ctx.translated.item_name(id).uninstantiated();
                    assert_eq!(instantiated_from(src.id), instantiated_from(tar.id));
                }
            }
            _ => {
                let fmt = &self.ctx.into_fmt();
                self.error(format!(
                    "Invalid concretization targets: from \"{}\" to \"{}\"",
                    src_ty.with_ctx(fmt),
                    tar_ty.with_ctx(fmt)
                ));
            }
        }
    }

    /// For pretty error printing. This can print values that we encounter because we track binders
    /// properly. This doesn't have the right binders to print values we get from somewhere else
    /// (namely the `GenericParam`s we get from elsewhere in the crate).
    fn val_fmt_ctx(&self) -> FmtCtx<'_> {
        let mut fmt = self.ctx.into_fmt();
        fmt.generics = self.binder_stack.map_ref(Cow::Borrowed);
        fmt
    }

    fn zip_assert_match<I, A, B>(
        &mut self,
        a: &IndexVec<I, A>,
        b: &IndexVec<I, B>,
        a_fmt: &FmtCtx,
        kind: &str,
        target: &GenericsSource,
        check_inner: impl Fn(&mut Self, &A, &B),
    ) -> ControlFlow<()>
    where
        I: Idx,
        A: Pretty,
        B: Pretty,
    {
        if a.len() == b.len() {
            a.iter()
                .zip(b.iter())
                .for_each(|(x, y)| check_inner(self, x, y));
            ControlFlow::Continue(())
        } else {
            let b_fmt = &self.val_fmt_ctx();
            let a = a.iter().map(|x| x.with_ctx(a_fmt)).join(", ");
            let b = b.iter().map(|x| x.with_ctx(b_fmt)).join(", ");
            let target = target.with_ctx(a_fmt);
            self.error(format!(
                "Mismatched {kind}:\
                \ntarget: {target}\
                \nexpected: [{a}]\
                \n     got: [{b}]"
            ));
            ControlFlow::Break(())
        }
    }

    fn assert_clause_matches(
        &mut self,
        _params_fmt: &FmtCtx<'_>,
        tclause: Substituted<'_, TraitParam>,
        tref: &PolyTraitRef,
    ) {
        let expected_regions = tclause.val.trait_.regions.len();
        let actual_regions = tref.0.regions.len();
        if expected_regions != actual_regions {
            let args_fmt = &self.val_fmt_ctx();
            let tref = tref.with_ctx(args_fmt);
            self.error(format!(
                "Mismatched bound regions in trait proof:\
                \nexpected: {expected_regions}\
                \n     got: {actual_regions} in {tref}"
            ));
        }
        if let Ok(clause) = tclause.try_substitute() {
            let tref_pred = tref.pred();
            if self
                .match_poly_trait_decl_refs(&clause.trait_, &tref_pred)
                .is_err()
            {
                let args_fmt = &self.val_fmt_ctx();
                let clause = clause.with_ctx(args_fmt);
                let tref_pred = tref_pred.with_ctx(args_fmt);
                let tref = tref.with_ctx(args_fmt);
                self.error(format!(
                    "Mismatched trait clause:\
                    \nexpected: {clause}\
                    \n     got: {tref}: {tref_pred}"
                ));
            } else if self.match_poly_trait_ref_against_itself(tref).is_err() {
                let args_fmt = &self.val_fmt_ctx();
                let tref_pred = tref_pred.with_ctx(args_fmt);
                let tref = tref.with_ctx(args_fmt);
                self.error(format!(
                    "Incoherent trait reference:\
                    \n     got: {tref}: {tref_pred}"
                ));
            }
        }
    }

    fn assert_clauses_match(
        &mut self,
        params_fmt: &FmtCtx<'_>,
        clauses: Substituted<'_, IndexVec<TraitClauseId, TraitParam>>,
        trefs: &IndexVec<TraitClauseId, PolyTraitRef>,
        kind: &str,
        target: &GenericsSource,
    ) {
        let _ = self.zip_assert_match(
            clauses.val,
            trefs,
            params_fmt,
            kind,
            target,
            |this, tclause, tref| {
                this.assert_clause_matches(params_fmt, clauses.rebind(tclause), tref)
            },
        );
    }

    fn assert_matches(
        &mut self,
        params_fmt: &FmtCtx<'_>,
        params: &GenericParams,
        args: &GenericArgs,
        target: &GenericsSource,
    ) -> ControlFlow<()> {
        self.zip_assert_match(
            &params.regions,
            &args.regions,
            params_fmt,
            "regions",
            target,
            |_, _, _| {},
        )?;
        self.zip_assert_match(
            &params.types,
            &args.types,
            params_fmt,
            "type generics",
            target,
            |_, _, _| {},
        )?;
        self.zip_assert_match(
            &params.const_generics,
            &args.const_generics,
            params_fmt,
            "const generics",
            target,
            |_, _, _| {},
        )?;
        self.assert_clauses_match(
            params_fmt,
            Substituted::new(&params.trait_clauses, args),
            &args.trait_refs,
            "trait clauses",
            target,
        );
        ControlFlow::Continue(())
    }

    fn assert_matches_item(&mut self, id: impl Into<ItemId>, args: &GenericArgs) {
        let id = id.into();
        let Some(item) = self.ctx.translated.get_item(id) else {
            return;
        };
        let params = item.generic_params();
        let fmt1 = self.ctx.into_fmt();
        let fmt = fmt1.push_binder(Cow::Borrowed(params));
        let _ = self.assert_matches(&fmt, params, args, &GenericsSource::item(id));
    }

    fn assert_matches_method(
        &mut self,
        trait_ref: &TraitRef,
        method_id: TraitMethodId,
        args: &GenericArgs,
    ) {
        let trait_id = trait_ref.trait_decl_ref.id;
        let target = &GenericsSource::Method(trait_id, method_id);
        let Some(trait_decl) = self.ctx.translated.trait_decls.get(trait_id) else {
            return;
        };
        let Some(bound_fn) = trait_decl.methods.get(method_id) else {
            return;
        };
        if let Ok(bound_fn) = Substituted::new_for_trait_ref(bound_fn, trait_ref).try_substitute() {
            let fmt1 = self.ctx.into_fmt();
            let fmt2 = fmt1.push_binder(Cow::Borrowed(&trait_decl.generics));
            let fmt = fmt2.push_binder(Cow::Borrowed(&bound_fn.params));
            let _ = self.assert_matches(&fmt, &bound_fn.params, args, target);
        }
    }

    fn assert_matches_trait_type(
        &mut self,
        trait_ref: &TraitRef,
        type_id: AssocTypeId,
        args: &GenericArgs,
    ) {
        let trait_id = trait_ref.trait_id();
        let target = &GenericsSource::TraitType(trait_id, type_id);
        let Some(trait_decl) = self.ctx.translated.trait_decls.get(trait_id) else {
            return;
        };
        let Some(bound_ty) = trait_decl.types.get(type_id) else {
            return;
        };
        if let Ok(bound_ty) = Substituted::new_for_trait_ref(bound_ty, trait_ref).try_substitute() {
            let fmt1 = self.ctx.into_fmt();
            let fmt2 = fmt1.push_binder(Cow::Borrowed(&trait_decl.generics));
            let fmt = fmt2.push_binder(Cow::Borrowed(&bound_ty.params));
            let _ = self.assert_matches(&fmt, &bound_ty.params, args, target);
        }
    }
}

impl VisitAst for TypeCheckVisitor<'_> {
    fn visit<T: AstVisitable>(&mut self, x: &T) -> ControlFlow<Self::Break> {
        self.visit_stack.push(x.name());
        VisitWithSpan::new(VisitWithBinderStack::new(self)).visit(x)?;
        self.visit_stack.pop();
        Continue(())
    }

    fn visit_binder<T: AstVisitable>(&mut self, binder: &Binder<T>) -> ControlFlow<Self::Break> {
        let old_accept_type_errors = self.accept_type_errors;
        // Default methods with unapplicable type constraints can give rise to type mismatches;
        // seems to happen mostly when lifting associated types, so we skip typechecking in that
        // case.
        self.accept_type_errors |= matches!(&binder.kind, BinderKind::TraitMethod(..))
            && !self.ctx.options.lift_associated_types.is_empty()
            && !binder.params.trait_type_constraints.is_empty();
        let result = self.visit_inner(binder);
        self.accept_type_errors = old_accept_type_errors;
        result
    }

    // Check that generics are correctly bound.
    fn enter_region(&mut self, x: &Region) {
        if let Region::Var(var) = x
            && self.binder_stack.get_var(*var).is_none()
        {
            self.error(format!("Found incorrect region var: {var}"));
        }
    }
    fn enter_ty_kind(&mut self, x: &TyKind) {
        match x {
            TyKind::TypeVar(var) if self.binder_stack.get_var(*var).is_none() => {
                self.error(format!("Found incorrect type var: {var}"));
            }
            TyKind::TraitType(trait_ref, type_id, args) => {
                self.assert_matches_trait_type(trait_ref, *type_id, args);
            }
            _ => {}
        }
    }
    fn enter_constant_expr(&mut self, x: &ConstantExpr) {
        if let ConstantExprKind::Var(var) = x.kind()
            && self.binder_stack.get_var(*var).is_none()
        {
            self.error(format!("Found incorrect const-generic var: {var}"));
        }
    }
    fn enter_trait_ref(&mut self, x: &TraitRef) {
        match &x.kind {
            TraitRefKind::Clause(var, args) => match self.binder_stack.get_var(*var) {
                None => self.error(format!("Found incorrect clause var: {var}")),
                Some(clause) if args.regions.len() != clause.trait_.regions.len() => {
                    self.error(format!(
                        "Clause {var} expects {} region args, got {}",
                        clause.trait_.regions.len(),
                        args.regions.len()
                    ))
                }
                Some(_) => {}
            },
            TraitRefKind::ParentClause(parent, clause_id, args) => {
                if let Some(clause) = self
                    .ctx
                    .translated
                    .trait_decls
                    .get(parent.trait_id())
                    .and_then(|decl| decl.implied_clauses.get(*clause_id))
                    && args.regions.len() != clause.trait_.regions.len()
                {
                    self.error(format!(
                        "Parent clause {clause_id} expects {} region args, got {}",
                        clause.trait_.regions.len(),
                        args.regions.len()
                    ));
                }
            }
            TraitRefKind::ItemClause {
                trait_ref,
                type_id,
                generics,
                clause_id,
                clause_args,
            } => {
                self.assert_matches_trait_type(trait_ref, *type_id, generics);
                if let Some(clause) = self
                    .ctx
                    .translated
                    .trait_decls
                    .get(trait_ref.trait_id())
                    .and_then(|decl| decl.types.get(*type_id))
                    .and_then(|assoc_ty| assoc_ty.skip_binder.implied_clauses.get(*clause_id))
                    && clause_args.regions.len() != clause.trait_.regions.len()
                {
                    self.error(format!(
                        "Item clause {clause_id} expects {} region args, got {}",
                        clause.trait_.regions.len(),
                        clause_args.regions.len()
                    ));
                }
            }
            TraitRefKind::BuiltinOrAuto {
                parent_trait_refs,
                types,
                ..
            } => {
                let trait_id = x.trait_decl_ref.id;
                let target = GenericsSource::item(trait_id);
                let Some(tdecl) = self.ctx.translated.trait_decls.get(trait_id) else {
                    return;
                };
                if tdecl.item_meta.lang_item.as_ref().is_some_and(|item| {
                    matches!(
                        item,
                        from_rustc::LangItem::PointeeTrait | from_rustc::LangItem::DiscriminantKind
                    )
                }) {
                    // These traits have builtin assoc types that we can't resolve.
                    return;
                }

                let substituted_clauses = Substituted::new_for_trait_ref(&tdecl.implied_clauses, x);
                let fmt = &self.ctx.into_fmt();
                self.assert_clauses_match(
                    fmt,
                    substituted_clauses,
                    parent_trait_refs,
                    "builtin trait parent clauses",
                    &target,
                );

                let types_match = types.elem_count() == tdecl.types.elem_count();
                if !types_match {
                    let args_fmt = &self.val_fmt_ctx();
                    let target = target.with_ctx(args_fmt);
                    let a = tdecl.types.iter().map(|t| t.name()).format(", ");
                    let b = types
                        .iter()
                        .map(|assoc_ty| assoc_ty.value.with_ctx(args_fmt))
                        .format(", ");
                    self.error(format!(
                        "Mismatched types in builtin trait ref:\
                        \ntarget: {target}\
                        \nexpected: [{a}]\
                        \n     got: [{b}]"
                    ));
                }
            }
            _ => {}
        }
    }

    // Check that generics match the parameters of the target item.
    fn enter_type_decl_ref(&mut self, x: &TypeDeclRef) {
        // With `--no-gen-tuple-structs`, a tuple stores its field types in its generics while
        // pointing to the parameter-less opaque unit declaration, so the two don't match.
        if x.is_tuple() && self.ctx.options.no_gen_tuple_structs {
            return;
        }
        self.assert_matches_item(x.id, &x.generics)
    }
    fn enter_fun_decl_ref(&mut self, x: &FunDeclRef) {
        self.assert_matches_item(x.id, &x.generics);
    }
    fn enter_fn_ptr(&mut self, x: &FnPtr) {
        match x.kind.as_ref() {
            FnPtrKind::Fun(id) => self.assert_matches_item(*id, &x.generics),
            FnPtrKind::Trait(trait_ref, method_id) => {
                self.assert_matches_method(trait_ref, *method_id, &x.generics);
            }
        }
    }
    fn enter_rvalue(&mut self, x: &Rvalue) {
        if let Rvalue::UnaryOp(UnOp::Cast(CastKind::Concretize(tar, _)), operand) = x {
            self.check_concretization_ty_match(operand.ty(), tar);
        }
    }
    fn enter_global_decl_ref(&mut self, x: &GlobalDeclRef) {
        self.assert_matches_item(x.id, &x.generics);
    }
    fn enter_trait_decl_ref(&mut self, x: &TraitDeclRef) {
        // TODO: don't we need to pass the trait_self for correctness here?
        self.assert_matches_item(x.id, &x.generics);
    }
    fn enter_trait_impl_ref(&mut self, x: &TraitImplRef) {
        self.assert_matches_item(x.id, &x.generics);
    }
    fn enter_trait_impl(&mut self, timpl: &TraitImpl) {
        let Some(tdecl) = self.ctx.translated.trait_decls.get(timpl.impl_trait.id) else {
            return;
        };

        let fmt1 = &self.ctx.into_fmt();
        let tdecl_fmt = fmt1.push_binder(Cow::Borrowed(&tdecl.generics));
        let impl_tref_kind = TraitRefKind::TraitImpl(TraitImplRef {
            id: timpl.def_id,
            generics: Box::new(timpl.generics.identity_args()),
        });
        let implied_clauses = Substituted::new_for_trait(
            &tdecl.implied_clauses,
            &timpl.impl_trait.generics,
            &impl_tref_kind,
        );
        self.assert_clauses_match(
            &tdecl_fmt,
            implied_clauses,
            &timpl.implied_trait_refs,
            "trait parent clauses",
            &GenericsSource::item(timpl.impl_trait.id),
        );
        let types_match = timpl.types.elem_count() == tdecl.types.elem_count();
        if !types_match {
            self.error(
                "The associated types supplied by the trait impl don't match the trait decl.",
            )
        }
        for (type_id, impl_ty) in timpl.types.iter_indexed() {
            let Some(decl_ty) = tdecl.types.get(type_id) else {
                continue;
            };
            let Ok(decl_ty) =
                Substituted::new_for_trait(decl_ty, &timpl.impl_trait.generics, &impl_tref_kind)
                    .try_substitute()
            else {
                continue;
            };
            let item_args = impl_ty.params.identity_args();
            let clauses = Substituted::new(&decl_ty.skip_binder.implied_clauses, &item_args);
            let fmt = tdecl_fmt.push_binder(Cow::Borrowed(&decl_ty.params));
            self.assert_clauses_match(
                &fmt,
                clauses,
                &impl_ty.skip_binder.implied_trait_refs,
                "associated type clauses",
                &GenericsSource::TraitType(tdecl.def_id, type_id),
            );
        }
        let consts_match = timpl.consts.elem_count() == tdecl.consts.elem_count();
        if !consts_match {
            self.error(
                "The associated consts supplied by the trait impl don't match the trait decl.",
            )
        }
        let methods_match = timpl.methods.elem_count() == tdecl.methods.elem_count();
        if !methods_match && self.phase != Check::PostTranslation {
            let decl_methods = tdecl
                .methods()
                .map(|m| format!("- {}", m.name()))
                .join("\n");
            let impl_methods = timpl
                .methods
                .iter_enumerated()
                .map(|(id, _)| {
                    format!(
                        "- {}",
                        Output::render(|out| fmt1.method_name(out, tdecl.def_id, id))
                    )
                })
                .join("\n");
            self.error(format!(
                "The methods supplied by the trait impl don't match the trait decl.\n\
                Trait methods:\n{decl_methods}\n\
                Impl methods:\n{impl_methods}"
            ))
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Check {
    /// Check that generics match and unify body lifetimes on a best-effort basis.
    PostTranslation,
    /// Check that generics match.
    PostTransformation,
}

impl Check {
    fn name(&self) -> &'static str {
        match self {
            Check::PostTranslation => "after translation",
            Check::PostTransformation => "after transformations",
        }
    }
}

impl TransformPass for Check {
    fn should_run(&self, options: &crate::options::TranslateOptions) -> bool {
        !options.no_typecheck
    }
    fn transform_ctx(&self, ctx: &mut TransformCtx) {
        ctx.for_each_item_mut(|ctx, item| {
            if item.as_ref().item_meta().has_errors {
                return;
            }
            // Accept type errors within copies of default methods. See docs for
            // `accept_type_errors` for why.
            let accept_type_errors = matches!(
                &item,
                ItemRefMut::Fun(FunDecl {
                    src: FunSource::TraitImpl {
                        reuses_default: true,
                        ..
                    },
                    ..
                })
            );
            let body_lt_unifier = if let ItemRefMut::Fun(fun_decl) = &item
                && let Body::Unstructured(GExprBody {
                    bound_body_regions, ..
                })
                | Body::Structured(GExprBody {
                    bound_body_regions, ..
                }) = &fun_decl.body
            {
                Some(UnionFind::new(*bound_body_regions))
            } else {
                None
            };
            let mut visitor = TypeCheckVisitor {
                ctx,
                phase: *self,
                span: Span::dummy(),
                binder_stack: BindingStack::empty(),
                visit_stack: Default::default(),
                body_lt_unifier,
                did_unify_lifetimes: false,
                accept_type_errors,
            };
            // Typecheck the item, and accumulate needed lifetime unifications.
            let _ = item.as_ref().drive(&mut visitor);
            // Apply the lifetime unifications we computed, if any.
            if visitor.did_unify_lifetimes
                && let ItemRefMut::Fun(fun_decl) = item
            {
                let mut unifier = visitor.body_lt_unifier.take().unwrap();
                fun_decl.body.dyn_visit_mut(|r: &mut Region| {
                    if let Region::Body(body_id) = r {
                        *body_id = unifier.find_mut(*body_id);
                    }
                });
            }
        });
    }
}
