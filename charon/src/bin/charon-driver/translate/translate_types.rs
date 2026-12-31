use itertools::Itertools;
use rustc_middle::ty;
use rustc_trait_elaboration::{ItemId, erase_free_regions};

use super::translate_ctx::*;
use crate::frontend::{self as front, UnderOwnerState};
use charon_lib::ast::*;
use charon_lib::ids::IndexVec;

impl<'tcx, 'ctx> ItemTransCtx<'tcx, 'ctx> {
    pub(crate) fn translate_sized_proof(
        &mut self,
        span: Span,
        ty: ty::Ty<'tcx>,
    ) -> Result<Option<TraitRef>, Error> {
        if self.options.hide_marker_traits {
            return Ok(None);
        }
        let proof = front::solve_sized(&self.frontend_state, ty);
        self.translate_trait_proof(span, &proof)
            .map(PolyTraitRef::no_bound_vars)
            .map(Some)
    }

    /// Translate an erased region. If we're inside a body, this will return a fresh body region
    /// instead.
    pub(crate) fn translate_erased_region(&mut self) -> Region {
        if let Some(v) = &mut self.lifetime_freshener {
            Region::Body(v.push(()))
        } else {
            Region::Erased
        }
    }

    /// Generate a list of erased arguments, or fresh body lifetimes if we're inside a body.
    pub(crate) fn translate_erased_region_args(&mut self, len: usize) -> RegionArgs {
        RegionArgs::new((0..len).map(|_| self.translate_erased_region()).collect())
    }

    /// Erase a region binder by supplying erased lifetimes (or fresh body lifetimes) for all its
    /// arguments.
    pub(crate) fn erase_region_binder<T: TyVisitable>(&mut self, b: RegionBinder<T>) -> T {
        let args = self.translate_erased_region_args(b.regions.len());
        b.apply(args)
    }

    // Translate a region
    pub(crate) fn translate_region(
        &mut self,
        span: Span,
        region: &ty::Region<'tcx>,
    ) -> Result<Region, Error> {
        match region.kind() {
            ty::ReErased => Ok(self.translate_erased_region()),
            ty::ReStatic => Ok(Region::Static),
            ty::ReBound(ty::BoundVarIndexKind::Bound(id), br) => {
                Ok(match self.lookup_bound_region(span, id, br.var) {
                    Ok(var) => Region::Var(var),
                    Err(_) => Region::Erased,
                })
            }
            ty::ReEarlyParam(region) => Ok(match self.lookup_early_region(span, &region) {
                Ok(var) => Region::Var(var),
                Err(_) => Region::Erased,
            }),
            ty::ReLateParam(region) => {
                Ok(Region::Var(self.lookup_late_param_region(span, &region)?))
            }
            ty::RePlaceholder(placeholder) => {
                // We use placeholders to track some closure regions that rustc erases.
                for (dbid, level) in self.binding_levels.iter_enumerated() {
                    if let Some(&rid) = level.extra_early_region_vars.get(&placeholder) {
                        return Ok(Region::Var(DeBruijnVar::bound(dbid, rid)));
                    }
                }
                if let ty::BoundRegionKind::NamedForPrinting(name) = placeholder.bound.kind
                    && name.to_string().starts_with("__charon_closure_region_")
                {
                    return Ok(self.translate_erased_region());
                }
                raise_error!(self, span, "Unexpected placeholder region: {region:?}")
            }
            ty::ReVar(..) => {
                // Shouldn't exist outside of type inference.
                raise_error!(
                    self,
                    span,
                    "Should not exist outside of type inference: {region:?}"
                )
            }
            ty::ReBound(..) | ty::ReError(..) => {
                raise_error!(self, span, "Unexpected region kind: {region:?}")
            }
        }
    }

    pub(crate) fn translate_frontend_int_ty(int_ty: &front::IntTy) -> IntTy {
        match int_ty {
            front::IntTy::Isize => IntTy::Isize,
            front::IntTy::I8 => IntTy::I8,
            front::IntTy::I16 => IntTy::I16,
            front::IntTy::I32 => IntTy::I32,
            front::IntTy::I64 => IntTy::I64,
            front::IntTy::I128 => IntTy::I128,
        }
    }

    pub(crate) fn translate_frontend_uint_ty(uint_ty: &front::UintTy) -> UIntTy {
        use crate::frontend::UintTy;
        match uint_ty {
            UintTy::Usize => UIntTy::Usize,
            UintTy::U8 => UIntTy::U8,
            UintTy::U16 => UIntTy::U16,
            UintTy::U32 => UIntTy::U32,
            UintTy::U64 => UIntTy::U64,
            UintTy::U128 => UIntTy::U128,
        }
    }

    /// Translate a Ty.
    ///
    /// Typically used in this module to translate the fields of a structure/
    /// enumeration definition, or later to translate the type of a variable.
    ///
    /// Note that we take as parameter a function to translate regions, because
    /// regions can be translated in several manners (non-erased region or erased
    /// regions), in which case the return type is different.
    #[tracing::instrument(skip(self, span))]
    pub(crate) fn translate_ty(
        &mut self,
        span: Span,
        frontend_ty: &front::Ty<'tcx>,
    ) -> Result<Ty, Error> {
        let mut ty = if let Some(ty) = self
            .innermost_binder()
            .type_trans_cache
            .get(frontend_ty)
            .cloned()
        {
            ty
        } else {
            let ty = self
                .translate_ty_inner(span, frontend_ty)
                .unwrap_or_else(|e| TyKind::Error(e.msg).into_ty());
            self.innermost_binder_mut().type_trans_cache.insert(
                frontend_ty.clone(),
                ty.clone().replace_erased_regions(|| Region::Erased),
            );
            ty
        };
        if let Some(v) = &mut self.lifetime_freshener {
            // We might be reusing a value from cache: we must refresh the erased & body regions.
            ty = ty.replace_erased_regions(|| Region::Body(v.push(())));
        }
        if self.options.collect_instantiated_layouts && !self.recording_mono_layouts {
            // Avoid cycles from recursing into all mentioned types
            self.recording_mono_layouts = true;
            // Drop the lifetime freshener, so regions are erased and can be used as keys.
            let lifetime_freshener = self.lifetime_freshener.take();
            self.record_monomorphic_layout(span, frontend_ty, &ty);
            self.lifetime_freshener = lifetime_freshener;
            self.recording_mono_layouts = false;
        }
        Ok(ty)
    }

    fn translate_ty_inner(&mut self, span: Span, ty: &front::Ty<'tcx>) -> Result<Ty, Error> {
        trace!("{:?}", ty);
        let kind = match ty.kind() {
            front::TyKind::Bool => TyKind::Scalar(ScalarTy::Bool),
            front::TyKind::Char => TyKind::Scalar(ScalarTy::Char),
            front::TyKind::Int(int_ty) => TyKind::Scalar(ScalarTy::Integer(IntegerTy::Signed(
                Self::translate_frontend_int_ty(int_ty),
            ))),
            front::TyKind::Uint(uint_ty) => TyKind::Scalar(ScalarTy::Integer(IntegerTy::Unsigned(
                Self::translate_frontend_uint_ty(uint_ty),
            ))),
            front::TyKind::Float(float_ty) => TyKind::Scalar(ScalarTy::Float(match float_ty {
                front::FloatTy::F16 => FloatTy::F16,
                front::FloatTy::F32 => FloatTy::F32,
                front::FloatTy::F64 => FloatTy::F64,
                front::FloatTy::F128 => FloatTy::F128,
            })),
            front::TyKind::Never => TyKind::Never,

            front::TyKind::Alias(alias) => match &alias.kind {
                front::AliasKind::Projection(item) => {
                    let trait_ref = self
                        .translate_trait_proof(
                            span,
                            item.in_trait
                                .as_ref()
                                .expect("projection without a trait_ref?"),
                        )?
                        .erase();
                    let assoc_type_id =
                        self.translate_assoc_type_id(trait_ref.trait_id(), &item.def_id)?;
                    let generics = self.translate_generic_args(span, item)?;
                    TyKind::TraitType(trait_ref, assoc_type_id, generics)
                }
                front::AliasKind::Opaque { hidden_ty, .. } => {
                    return self.translate_ty(span, hidden_ty);
                }
                _ => {
                    raise_error!(self, span, "Unsupported alias type: {:?}", alias.kind)
                }
            },

            front::TyKind::Adt(adt) => {
                let tref = self.translate_type_decl_ref(span, &adt.item)?;
                TyKind::Adt(tref)
            }
            front::TyKind::Str(str_ty) => {
                let tref = self.translate_type_decl_ref(span, &str_ty.item)?;
                TyKind::Adt(tref)
            }
            front::TyKind::Array(array) => {
                let item_ref = &array.item;
                let item_ty_is_sized = if let Some(proof) = array.element_sized_proof() {
                    Some(self.translate_trait_proof(span, proof)?.no_bound_vars())
                } else {
                    None
                };
                let mut args = self.translate_generic_args_without_trait_refs(span, item_ref)?;
                assert!(args.types.len() == 1 && args.const_generics.len() == 1);
                TyKind::Array(
                    args.types.pop().unwrap(),
                    args.const_generics.pop().unwrap(),
                    item_ty_is_sized,
                )
            }
            front::TyKind::Pat(pattern) => {
                let ty = self.translate_ty(span, &pattern.ty)?;
                let pat = self.translate_pattern(span, &pattern.pat)?;
                TyKind::Pattern(ty, pat)
            }
            front::TyKind::Slice(slice) => {
                let item_ref = &slice.item;
                let item_ty_is_sized = if let Some(proof) = slice.element_sized_proof() {
                    Some(self.translate_trait_proof(span, proof)?.no_bound_vars())
                } else {
                    None
                };
                let mut args = self.translate_generic_args_without_trait_refs(span, item_ref)?;
                assert!(args.types.len() == 1);
                TyKind::Slice(args.types.pop().unwrap(), item_ty_is_sized)
            }
            front::TyKind::Tuple(tuple) => {
                let tref = self.translate_type_decl_ref(span, &tuple.item)?;
                TyKind::Adt(tref)
            }
            front::TyKind::Ref(reference) => {
                trace!("Ref");

                let region = self.translate_region(span, &reference.region)?;
                let ty = self.translate_ty(span, &reference.ty)?;
                let kind = if reference.mutbl.is_mut() {
                    RefKind::Mut
                } else {
                    RefKind::Shared
                };
                TyKind::Ref(region, ty, kind)
            }
            front::TyKind::RawPtr(ptr) => {
                trace!("RawPtr: {:?}", (&ptr.ty, &ptr.mutbl));
                let ty = self.translate_ty(span, &ptr.ty)?;
                let kind = if ptr.mutbl.is_mut() {
                    RefKind::Mut
                } else {
                    RefKind::Shared
                };
                TyKind::RawPtr(ty, kind)
            }

            front::TyKind::Param(param) => {
                // A type parameter, for example `T` in `fn f<T>(x : T) {}`.
                match self.lookup_type_var(span, param) {
                    Ok(var) => TyKind::TypeVar(var),
                    Err(err) => TyKind::Error(err.msg),
                }
            }

            front::TyKind::Foreign(foreign) => {
                let tref = self.translate_type_decl_ref(span, &foreign.item)?;
                TyKind::Adt(tref)
            }

            front::TyKind::FnPtr(fn_ptr) => {
                trace!("FnPtr");
                trace!("bound vars: {:?}", fn_ptr.sig.bound_vars);
                let sig = self.translate_poly_fun_sig(span, &fn_ptr.sig)?;
                TyKind::FnPtr(sig)
            }
            front::TyKind::FnDef(fn_def) => {
                let fnref = self.translate_bound_fn_ptr(span, &fn_def.item)?;
                TyKind::FnDef(fnref)
            }
            front::TyKind::Closure(args) => {
                let tref = self.translate_closure_type_ref(span, &args.item)?;
                TyKind::Adt(tref)
            }

            front::TyKind::DynTrait(dyn_trait) => {
                // self.check_no_monomorphize(span)?;
                // Translate the region outside the binder.
                let region = self.translate_region(span, &dyn_trait.region)?;

                let binder =
                    self.translate_dyn_binder(span, &dyn_trait.binder, |ctx, ty, ()| {
                        let region = region.move_under_binder();
                        ctx.innermost_binder_mut()
                            .params
                            .outlives
                            .push(RegionBinder::empty(OutlivesPred(
                                Region::Llo(ty.clone()),
                                region,
                            )));
                        Ok(ty)
                    })?;

                if let Some(clause) = dyn_trait.principal_trait_clause()
                    && let front::ClauseKind::Trait(trait_predicate) =
                        clause.frontend_skip_binder_ref()
                {
                    // TODO(dyn): for now, we consider traits with associated types to not be dyn
                    // compatible because we don't know how to handle them; for these we skip
                    // translating the vtable.
                    if self.trait_is_dyn_compatible(&trait_predicate.trait_ref.def_id) {
                        // Ensure the vtable type is translated. The first predicate is the one that
                        // can have methods, i.e. a vtable.
                        let s = self.frontend_state_with_id();
                        let vtable_ref = trait_predicate
                            .trait_ref
                            .make_derived(s, front::DerivedItemKind::VTableDef);
                        let _: TypeDeclId = self.register_item(span, &vtable_ref);
                    }
                }
                TyKind::DynTrait(DynPredicate { binder })
            }

            front::TyKind::Infer(_) => {
                raise_error!(self, span, "Unsupported type: infer type")
            }
            front::TyKind::Coroutine(coroutine) => {
                TyKind::Adt(self.translate_type_decl_ref(span, &coroutine.item)?)
            }
            front::TyKind::Bound(_) => {
                raise_error!(self, span, "Unexpected type kind: bound")
            }
            front::TyKind::Placeholder(_) => {
                raise_error!(self, span, "Unsupported type: placeholder")
            }

            front::TyKind::Error => {
                raise_error!(self, span, "Type checking error")
            }
            front::TyKind::Todo(s) => {
                raise_error!(self, span, "Unsupported type: {}", s)
            }
        };
        Ok(kind.into_ty())
    }

    /// If `ty` is monomorphic, record its computed layout for `TypeDecl::monomorphic_layouts`.
    fn record_monomorphic_layout(&mut self, span: Span, frontend_ty: &front::Ty<'tcx>, ty: &Ty) {
        if
        // Select types that have a `TypeDecl`...
        let TyKind::Adt(tref) = ty.kind()
            // ...where the decl does take generics
            && tref.generics.has_non_lt_explicits()
            && let front::TyKind::Adt(front::AdtTy { item })
            | front::TyKind::Tuple(front::TupleTy { item })
            | front::TyKind::Closure(front::ClosureTy { item }) = frontend_ty.kind()
            // ...instantiated with monomorphic arguments
            && !item.mentions_non_lt_param
            && let tref = tref.clone().replace_regions(|| Region::Erased)
            // ...where the type doesn't mention any in-scope clauses
            && tref.type_info().is_closed()
            // ...and hasn't been seen yet
            && !self.monomorphic_layouts.contains_key(&tref)
            && let Some(layout) = self.translate_layout(span, item, None)
        {
            self.monomorphic_layouts.insert(tref, layout);
        }
    }

    pub fn translate_pattern(
        &mut self,
        span: Span,
        pat: &front::Pattern<'tcx>,
    ) -> Result<TypePattern, Error> {
        Ok(match pat {
            front::Pattern::Range { start, end } => TypePattern::Range(
                self.translate_constant_expr(span, start)?,
                self.translate_constant_expr(span, end)?,
            ),
            front::Pattern::Or(patterns) => TypePattern::OrPattern(
                patterns
                    .iter()
                    .map(|pat| self.translate_pattern(span, pat))
                    .try_collect()?,
            ),
            front::Pattern::NotNull => TypePattern::NotNull,
        })
    }

    pub(crate) fn translate_rustc_ty(
        &mut self,
        span: Span,
        ty: &ty::Ty<'tcx>,
    ) -> Result<Ty, Error> {
        let ty = self.t_ctx.catch_sinto(&self.frontend_state, span, ty)?;
        self.translate_ty(span, &ty)
    }

    pub fn translate_poly_fun_sig(
        &mut self,
        span: Span,
        sig: &front::Binder<front::TyFnSig<'tcx>>,
    ) -> Result<RegionBinder<FunSig>, Error> {
        self.translate_region_binder(span, sig, |ctx, sig| ctx.translate_fun_sig(span, sig))
    }
    pub fn translate_fun_sig(
        &mut self,
        span: Span,
        sig: &front::TyFnSig<'tcx>,
    ) -> Result<FunSig, Error> {
        let inputs = sig
            .inputs
            .iter()
            .map(|x| self.translate_ty(span, x))
            .try_collect()?;
        let output = self.translate_ty(span, &sig.output)?;
        Ok(FunSig {
            is_unsafe: sig.safety == front::Safety::Unsafe,
            abi: self.t_ctx.translate_rustc_extern_abi(&sig.abi),
            is_variadic: sig.c_variadic,
            inputs,
            output,
        })
    }

    /// Translate an item's base generic arguments. This does not include extra arguments coming
    /// from unerasing lifetimes or derived items; don't call directly; use `translate_xxx_ref` as
    /// much as possible.
    pub fn translate_generic_args(
        &mut self,
        span: Span,
        item: &front::ItemRef<'tcx>,
    ) -> Result<GenericArgs, Error> {
        self.translate_generic_args_inner(span, item, true)
    }

    /// Translate the same arguments without their trait proofs, e.g. for an instantiated name.
    /// Don't call directly; use `translate_xxx_ref` as much as possible.
    pub fn translate_generic_args_without_trait_refs(
        &mut self,
        span: Span,
        item: &front::ItemRef<'tcx>,
    ) -> Result<GenericArgs, Error> {
        self.translate_generic_args_inner(span, item, false)
    }

    fn translate_generic_args_inner(
        &mut self,
        span: Span,
        item: &front::ItemRef<'tcx>,
        include_trait_refs: bool,
    ) -> Result<GenericArgs, Error> {
        // Items that have a typeck parent use their extra arguments for inference variables that
        // we don't translate directly. Instead, use `translate_closure_region_args` to extract the
        // arguments we do translate.
        // FIXME: iterate through parents and find some uniform scheme
        let substs = if let Some(parent) = item
            .def_id
            // TODO: `derived_base` is to compensate for wonky generics.
            .derived_base()
            .typeck_parent(self.frontend_state())
        {
            &item.generic_args[..parent.generics_of(self.frontend_state()).count()]
        } else {
            &item.generic_args
        };
        let mut args = self.translate_raw_generic_args(span, substs)?;
        if include_trait_refs {
            args.trait_refs = self.translate_trait_proofs(span, &item.trait_proofs)?;
        }
        Ok(args)
    }

    /// Translate a raw list of generic arguments. This does not produce the arguments of a Charon
    /// item: use `translate_generic_args` for item references.
    fn translate_raw_generic_args(
        &mut self,
        span: Span,
        substs: &[front::GenericArg<'tcx>],
    ) -> Result<GenericArgs, Error> {
        let mut args = GenericArgs::empty();
        for arg in substs {
            match arg {
                front::GenericArg::Type(ty) => {
                    args.types.push(self.translate_ty(span, ty)?);
                }
                front::GenericArg::Lifetime(region) => {
                    args.regions.push(self.translate_region(span, region)?);
                }
                front::GenericArg::Const(c) => {
                    args.const_generics
                        .push(self.translate_constant_expr(span, c)?);
                }
            }
        }
        Ok(args)
    }

    /// In rustc/frontend, closures and inline consts take a few extra generic types, which get inferred
    /// and represent closure upvars and signature, or inline const return type. These types are
    /// known so we don't consider them parameters in charon, however they still need to be given
    /// lifetimes. These are the "extra early regions". On top of that, inner bodies may mention
    /// outer bodies late bound lifetimes, which we fill in here as well.
    pub(crate) fn recover_extra_early_regions(
        &mut self,
        span: Span,
        item: &front::ItemRef<'tcx>,
    ) -> Result<Vec<Region>, Error> {
        let has_own_context = match item.def_id.as_derived() {
            Some(front::DerivedItemKind::BuiltinAssocItemImpl(decl)) => {
                decl.kind == front::DefKind::Fn(front::FnKind::Assoc)
            }
            Some(front::DerivedItemKind::VTableDropShim) => true,
            _ => false,
        };
        // Other derived items inherit the typing environment of the underlying item.
        if item.def_id.as_derived().is_some() && !has_own_context {
            return self
                .recover_extra_early_regions(span, &item.peel_derived(self.frontend_state()));
        }
        // Fast path: only typeck children (closures, coroutine bodies, inline consts),
        // anon/promoted consts, and items derived from closures can have extra early regions
        // somewhere in the soft parent chain
        if !item.def_id.is_typeck_child(self.frontend_state())
            && !matches!(
                item.def_id.kind,
                front::DefKind::Const(
                    front::ConstKind::AnonConst | front::ConstKind::PromotedConst
                )
            )
            && !has_own_context
        {
            return Ok(vec![]);
        }
        let def = self.frontend_def(item)?;
        let Some(param_env) = def.param_env() else {
            return Ok(vec![]);
        };
        if param_env.extra_early_regions.is_empty() && param_env.soft_parent.is_none() {
            return Ok(vec![]);
        }
        let (parent, actual, template) = item.soft_typing_parent(self.frontend_state_with_id());
        // Recover parent arguments, in the same order as `push_generics_for_def`.
        let mut regions = if let Some(parent) = parent {
            let mut regions = self.recover_extra_early_regions(span, &parent)?;
            let parent_def = self.frontend_def(&parent)?;
            if let Some(parent_env) = parent_def.param_env()
                && let Some(late_bound) = &parent_env.late_bound
            {
                // Rustc does not track the relationship between late bound lifetimes across
                // bodies, so we fill in with erased regions to be inferred later.
                regions.extend(
                    late_bound
                        .binder
                        .bound_vars
                        .iter()
                        .map(|_| self.translate_erased_region()),
                );
            }
            regions
        } else {
            Vec::new()
        };
        if param_env.extra_early_regions.is_empty() {
            return Ok(regions);
        }
        // See `soft_typing_parent` for details: `template` and `actual` should be the same
        // arguments, except that `template` has placeholder regions corresponding to the items
        // `extra_early_regions`, and actual has actual regions in the same locations. We zip the
        // two to infer a mapping.
        let mapping = front::match_region_args(self.tcx, template, actual);
        let mapping = match mapping {
            Ok(mapping) => mapping,
            Err(err) => raise_error!(
                self,
                span,
                "Inferred arguments don't match their definition: {template:?} vs {actual:?}: {err:?}"
            ),
        };
        for placeholder in &param_env.extra_early_regions {
            // Normalization may discard a parameter, for example through an associated type.
            let region = mapping
                .get(placeholder)
                .copied()
                .unwrap_or(self.tcx.lifetimes.re_erased);
            regions.push(self.translate_region(span, &region)?);
        }
        Ok(regions)
    }

    /// Whether Rust treats this type specially, i.e. whether it is a tuple, `str` or `Box`.
    pub(crate) fn recognize_builtin_adt(
        &mut self,
        item: &front::ItemRef<'tcx>,
    ) -> Option<BuiltinAdt> {
        item.def_id
            .as_synthetic(self.frontend_state())
            .and_then(|synthetic| match synthetic {
                front::SyntheticItem::Tuple(_) => Some(BuiltinAdt::Tuple),
                front::SyntheticItem::Str => Some(BuiltinAdt::Str),
                front::SyntheticItem::Array
                | front::SyntheticItem::Slice
                | front::SyntheticItem::FnPtr(_) => None,
            })
            .or_else(|| {
                let def_id = item.def_id.as_real_def_id()?;
                self.tcx
                    .is_lang_item(def_id, rustc_attr_ir::LangItem::OwnedBox)
                    .then_some(BuiltinAdt::Box)
            })
    }

    /// Translate a Dynamically Sized Type metadata kind.
    ///
    /// Returns `None` if the type is generic, or if it is not a DST.
    pub fn translate_ptr_metadata(
        &mut self,
        span: Span,
        item: &front::ItemRef<'tcx>,
    ) -> Result<PtrMetadata, Error> {
        // prepare the call to the method
        use rustc_middle::ty;
        let tcx = self.t_ctx.tcx;
        let frontend_state = &self.frontend_state;
        let ty_env = frontend_state.typing_env();
        let ty = item
            .def_id
            .type_of(frontend_state)
            .instantiate(tcx, item.rustc_args(frontend_state));
        let ty = front::normalize(tcx, ty_env, ty);

        // Get the tail type, which determines the metadata of `ty`.
        let tail_ty = ty.ptr_metadata_ty_or_tail(tcx, |ty| front::normalize(tcx, ty_env, ty));
        let ret = match tail_ty {
            Ok(ty) if ty.is_unit() => PtrMetadata::None,
            Ok(ty) if ty.is_usize() => PtrMetadata::Length,
            Ok(ty)
                if let ty::Adt(def, args) = ty.kind()
                    && tcx.is_lang_item(def.did(), rustc_attr_ir::LangItem::DynMetadata)
                    && let rustc_dyn_ty = args.type_at(0)
                    && let ty::Dynamic(predicates, _) = rustc_dyn_ty.kind() =>
            {
                // Use the `dyn Trait` type as self type so that assoc types projections on it can
                // be normalized.
                let principal = predicates
                    .principal()
                    .expect("expected a principal trait for vtable metadata")
                    .with_self_ty(tcx, rustc_dyn_ty);
                let principal = self.catch_sinto(span, &principal)?;
                let vtable = self.translate_region_binder(span, &principal, |ctx, tref| {
                    ctx.translate_vtable_struct_ref(span, tref)
                })?;
                let vtable = self.erase_region_binder(vtable);
                PtrMetadata::VTable(vtable)
            }
            Ok(_) => unreachable!("unexpected unsized tail type"),
            // extra check, as `ptr_metadata_ty_or_tail` ignores `Sized` bounds
            Err(ty) if ty.is_sized(tcx, ty_env) => PtrMetadata::None,
            Err(ty) => {
                let frontend_ty = self.t_ctx.catch_sinto(frontend_state, span, &ty)?;
                PtrMetadata::InheritFrom(self.translate_ty(span, &frontend_ty)?)
            }
        };

        Ok(ret)
    }

    /// Translate a type layout.
    ///
    /// Translates the layout as queried from rustc into the more restricted [`Layout`].
    #[tracing::instrument(skip(self))]
    pub fn translate_layout(
        &mut self,
        span: Span,
        item: &front::ItemRef<'tcx>,
        fallback: Option<&TypeDeclKind>,
    ) -> Option<Layout> {
        use rustc_abi as r_abi;

        fn translate_variant_layout_data(
            layout_data: &r_abi::LayoutData<r_abi::FieldIdx, r_abi::VariantIdx>,
            inhabited: InhabitedPredicate,
            tagger: Vec<(ByteCount, IntegerValue)>,
        ) -> Option<VariantLayout> {
            let field_offsets = match &layout_data.fields {
                r_abi::FieldsShape::Arbitrary { offsets, .. } => {
                    offsets.iter().map(|o| OffsetExpr::new(o.bytes())).collect()
                }
                r_abi::FieldsShape::Union(n) => (0..n.get()).map(|_| OffsetExpr::new(0)).collect(),
                r_abi::FieldsShape::Primitive => IndexVec::default(),
                r_abi::FieldsShape::Array { .. } => panic!("Unexpected layout shape"),
            };
            Some(VariantLayout {
                field_offsets,
                inhabited,
                tagger,
            })
        }

        fn translate_primitive_int(int_ty: r_abi::Integer, signed: bool) -> IntegerTy {
            if signed {
                IntegerTy::Signed(match int_ty {
                    r_abi::Integer::I8 => IntTy::I8,
                    r_abi::Integer::I16 => IntTy::I16,
                    r_abi::Integer::I32 => IntTy::I32,
                    r_abi::Integer::I64 => IntTy::I64,
                    r_abi::Integer::I128 => IntTy::I128,
                })
            } else {
                IntegerTy::Unsigned(match int_ty {
                    r_abi::Integer::I8 => UIntTy::U8,
                    r_abi::Integer::I16 => UIntTy::U16,
                    r_abi::Integer::I32 => UIntTy::U32,
                    r_abi::Integer::I64 => UIntTy::U64,
                    r_abi::Integer::I128 => UIntTy::U128,
                })
            }
        }

        /// Returns expressions that compute the layout (size, align) chosen by rustc. For sized
        /// types, that's plain integers; for unsized types, we build expressions that compute the
        /// right value based on pointer metadata values. This mirrors rustc's
        /// `size_and_align_of_dst` computation:
        /// <https://github.com/rust-lang/rust/blob/3fbb92e14159dd8b9bdb81e065883d1132e5abb7/compiler/rustc_codegen_ssa/src/size_of_val.rs#L100-L182>.
        fn chosen_size_and_align<'tcx>(
            cx: &ty::layout::LayoutCx<'tcx>,
            layout: ty::layout::TyAndLayout<'tcx>,
        ) -> Option<(SizeExpr, SizeExpr)> {
            let constant = |value: u64| SizeExprKind::from_usize(u128::from(value)).into_expr();

            if layout.is_sized() {
                return Some((
                    constant(layout.size.bytes()),
                    constant(layout.align.bytes()),
                ));
            }

            match layout.ty.kind() {
                ty::Dynamic(..) => Some((
                    SizeExprKind::FromMetadata(MetadataValue::DynSize).into_expr(),
                    SizeExprKind::FromMetadata(MetadataValue::DynAlign).into_expr(),
                )),
                ty::Slice(..) | ty::Str => {
                    let unit = layout.field(cx, 0);
                    Some((
                        SizeExprKind::Scale(
                            SizeExprKind::FromMetadata(MetadataValue::SliceLength).into_expr(),
                            ConstantExpr::mk_usize(u128::from(unit.size.bytes())),
                        )
                        .into_expr(),
                        constant(unit.align.bytes()),
                    ))
                }
                ty::Adt(..) | ty::Tuple(..) => {
                    let tail_idx = layout.fields.count() - 1;
                    let tail_offset = constant(layout.fields.offset(tail_idx).bytes());
                    let sized_align = constant(layout.align.bytes());
                    let tail_layout = layout.field(cx, tail_idx);
                    let (tail_size, mut tail_align) = chosen_size_and_align(cx, tail_layout)?;

                    if let ty::Adt(def, _) = layout.ty.kind()
                        && let Some(pack) = def.repr().pack
                    {
                        tail_align =
                            SizeExprKind::Min(vec![tail_align, constant(pack.bytes())]).into_expr();
                    }

                    let full_align = SizeExprKind::Max(vec![sized_align, tail_align]).into_expr();
                    let full_size = SizeExprKind::AlignTo {
                        base: SizeExprKind::Plus(tail_offset, tail_size).into_expr(),
                        target_align: full_align.clone(),
                    }
                    .into_expr();
                    Some((full_size, full_align))
                }
                ty::Foreign(..) => None,
                _ => None,
            }
        }

        /// What `select_bytes` does with the bytes of a (sub-)layout.
        enum Select {
            /// Select all of its bytes.
            All,
            /// Select none of its bytes.
            Nothing,
            /// Look at its variants and fields to decide.
            Recurse,
        }

        /// Returns the bytes of `layout` that `select` picks in at least one variant. The traversal
        /// mirrors MiniRust's `calc_chunks`:
        /// <https://github.com/minirust/minirust/blob/master/tooling/minimize/src/chunks.rs>.
        fn select_bytes<'tcx>(
            cx: &ty::layout::LayoutCx<'tcx>,
            layout: ty::layout::TyAndLayout<'tcx>,
            select: &impl Fn(ty::layout::TyAndLayout<'tcx>) -> Select,
        ) -> Vec<ByteChunk> {
            // Note that we use chunks, rather than a bitmap, to avoid large allocations for large
            // types (see test `layout-huge-array.rs`).
            let mut chunks = vec![];
            match select(layout) {
                Select::All => chunks.push(ByteChunk::Range {
                    offset: 0,
                    size: layout.size.bytes(),
                }),
                Select::Nothing => {}
                Select::Recurse => {
                    // The tag of a multi-variant layout is handled as one of its fields below.
                    if let r_abi::Variants::Multiple { variants, .. } = &layout.variants {
                        for id in variants.indices() {
                            chunks.extend(select_bytes(cx, layout.for_variant(cx, id), select));
                        }
                    }
                    match layout.fields {
                        r_abi::FieldsShape::Primitive => {}
                        r_abi::FieldsShape::Array { stride, count } => {
                            let stride = stride.bytes();
                            let elem_chunks = select_bytes(cx, layout.field(cx, 0), select);
                            // Try simplifying a bit if we can
                            match elem_chunks.as_slice() {
                                [] => {}
                                [ByteChunk::Range { offset: 0, size }] if *size == stride => chunks
                                    .push(ByteChunk::Range {
                                        offset: 0,
                                        size: stride * count,
                                    }),
                                _ if count == 1 => chunks.extend(elem_chunks),
                                _ => chunks.push(ByteChunk::Repeat {
                                    offset: 0,
                                    stride,
                                    count,
                                    chunks: elem_chunks,
                                }),
                            }
                        }
                        r_abi::FieldsShape::Union(_) | r_abi::FieldsShape::Arbitrary { .. } => {
                            for i in 0..layout.fields.count() {
                                let offset = layout.fields.offset(i).bytes();
                                let field_chunks = select_bytes(cx, layout.field(cx, i), select);
                                chunks.extend(field_chunks.into_iter().map(|c| c.shifted(offset)));
                            }
                        }
                    }
                }
            }
            // Merge the plain ranges. We don't try to merge repeats with anything, as they may
            // overlap other chunks in complex ways.
            let mut ranges = vec![];
            chunks.retain(|chunk| match chunk {
                ByteChunk::Range { offset, size } => {
                    ranges.push(*offset..*offset + *size);
                    false
                }
                ByteChunk::Repeat { .. } => true,
            });
            let ranges = ByteChunk::merge_ranges(ranges).into_iter();
            chunks.extend(ranges.map(|r| ByteChunk::Range {
                offset: r.start,
                size: r.end - r.start,
            }));
            chunks.sort_by_key(ByteChunk::offset);
            chunks
        }

        let tcx = self.t_ctx.tcx;
        let frontend_state = self.frontend_state_with_id();
        let ty_env = frontend_state.typing_env();
        let ty = item
            .def_id
            .type_of(frontend_state)
            .instantiate(tcx, item.rustc_args(frontend_state));
        // Lifetimes don't affect layouts. We must erase them because `layout_of` ICEs on escaping
        // bound regions, which we get e.g. from late-bound regions in signatures like
        // `fn f(&self) -> Option<&dyn Trait>`.
        let ty = erase_free_regions(tcx, ty);
        let ty = front::normalize(tcx, ty_env, ty);
        // Change the typing mode, to ensure coroutines get layouts. This shouldn't affect other types.
        let ty_env = ty::TypingEnv::new(ty_env.param_env, ty::TypingMode::Codegen);
        let pseudo_input = ty_env.as_query_input(ty);
        let ptr_size = self.translated.the_target_information().target_pointer_size;

        let repr = match self.poly_frontend_def(&item.def_id).ok()?.kind() {
            front::FullDefKind::Adt(adt) => self.translate_repr_options(adt.repr()),
            _ => ReprOptions::default(),
        };
        let ty_layout = match tcx.layout_of(pseudo_input) {
            Ok(layout) => layout,
            Err(_) => return Layout::for_type(&self.translated, fallback?, repr),
        };
        let rustc_variant_inhabited = |id| match ty.kind() {
            ty::Adt(adt, args) if adt.is_enum() => adt
                .variant(id)
                .inhabited_predicate(tcx)
                .instantiate(tcx, *args),
            _ => ty.inhabited_predicate(tcx),
        };
        let inhabited = self
            .translate_inhabited_predicate(span, ty.inhabited_predicate(tcx))
            .ok()?;
        let layout_cx = ty::layout::LayoutCx::new(tcx, ty_env);
        let (size, align) = chosen_size_and_align(&layout_cx, ty_layout)?;
        let size = Size::from_expr(size.normalize(Some(&self.translated), None, false));
        let align = Size::from_expr(align.normalize(Some(&self.translated), None, false));
        let layout = ty_layout.layout;

        // Record the layout of all fields, if using `--collect-instantiated-layouts`
        let record_field_layouts = |this: &mut Self, variant: ty::layout::TyAndLayout<'tcx>| {
            if this.recording_mono_layouts {
                for i in 0..variant.fields.count() {
                    let field_ty = variant.field(&layout_cx, i).ty;
                    if let Ok(frontend_ty) = this.catch_sinto(span, &field_ty)
                        && let Ok(ty) = this.translate_ty(span, &frontend_ty)
                    {
                        this.record_monomorphic_layout(span, &frontend_ty, &ty);
                    }
                }
            }
        };

        let num_variants = match ty.variant_range(self.t_ctx.tcx) {
            Some(range) => range.end.index(),
            None => match layout.fields() {
                r_abi::FieldsShape::Arbitrary { .. } | r_abi::FieldsShape::Union(_) => 1,
                // We interpret `str` as a struct, hence one variant.
                r_abi::FieldsShape::Array { .. } if ty.is_str() => 1,
                r_abi::FieldsShape::Primitive | r_abi::FieldsShape::Array { .. } => 0,
            },
        };
        let mut variant_layouts: IndexVec<VariantId, Option<VariantLayout>> =
            (0..num_variants).map(|_| None).collect();
        // Build the discriminator tree and variant layouts.
        let discriminator = match layout.variants() {
            r_abi::Variants::Multiple {
                tag,
                tag_encoding,
                tag_field,
                variants,
                ..
            } => {
                // The tag_field is the index into the `offsets` vector.
                let r_abi::FieldsShape::Arbitrary { offsets, .. } = layout.fields() else {
                    unreachable!()
                };
                let tag_offset = offsets
                    .get(*tag_field)
                    .map(|s| r_abi::Size::bytes(*s))
                    .expect("No tag field offset for enum?");
                let tag_offset_expr = OffsetExpr::new(tag_offset);

                let tag_ty = match tag.primitive() {
                    // A `bool` tag is a `u8` that only takes the values 0 and 1.
                    r_abi::Primitive::Bool => IntegerTy::Unsigned(UIntTy::U8),
                    r_abi::Primitive::Int(int_ty, signed) => {
                        translate_primitive_int(int_ty, signed)
                    }
                    r_abi::Primitive::Pointer(_) => IntegerTy::Signed(IntTy::Isize),
                    r_abi::Primitive::Float(_) => unreachable!(),
                };
                let tag_size = r_abi::Size::from_bytes(tag_ty.target_size(ptr_size));
                // Reinterpret raw tag bits in `tag_ty`, sign-extending if needed.
                let tag_from_bits =
                    |bits: u128| IntegerValue::from_bits(tag_ty, tag_size.truncate(bits));

                struct VariantTagInfo {
                    /// The value of the tag for this variant, even if this is the untagged variant
                    /// of a niched enum. `None` if we can't compute it.
                    value: Option<IntegerValue>,
                    /// Whether the variant is inhabited or not.
                    uninhabited: bool,
                    /// Whether this is the niched (untagged) variant of a niched enum.
                    niched: bool,
                }
                let taginfo_for_variant = |id: rustc_abi::VariantIdx| {
                    let uninhabited = variants[id].is_uninhabited();
                    match tag_encoding {
                        r_abi::TagEncoding::Direct => {
                            let value = if uninhabited {
                                None
                            } else if ty.is_coroutine() {
                                // `tag_for_variant` only supports enums.
                                let discr = ty.discriminant_for_variant(tcx, id).unwrap();
                                Some(tag_from_bits(discr.val))
                            } else {
                                let tag = tcx
                                    .tag_for_variant(ty_env.as_query_input((ty, id)))
                                    .unwrap();
                                Some(tag_from_bits(tag.to_bits(tag_size)))
                            };
                            VariantTagInfo {
                                value,
                                uninhabited,
                                niched: false,
                            }
                        }
                        r_abi::TagEncoding::Niche {
                            untagged_variant,
                            niche_variants,
                            niche_start,
                        } => {
                            let value = niche_variants.contains(&id).then(|| {
                                let relative = (id.index() - niche_variants.start.index()) as u128;
                                tag_from_bits(niche_start.wrapping_add(relative))
                            });
                            VariantTagInfo {
                                value,
                                uninhabited,
                                niched: id == *untagged_variant,
                            }
                        }
                    }
                };

                // Compute per-variant tag values and build tagger + discriminator children.
                let mut children = Vec::new();

                for (id, variant_layout) in variants.iter_enumerated() {
                    record_field_layouts(self, ty_layout.for_variant(&layout_cx, id));

                    let variant_id = self.translate_variant_id(id);
                    let taginfo = taginfo_for_variant(id);
                    let variant_inhabited = self
                        .translate_inhabited_predicate(span, rustc_variant_inhabited(id))
                        .ok()?;
                    let tagger = if let Some(val) = taginfo.value {
                        if taginfo.niched || taginfo.uninhabited {
                            // If we could compute a tag for this variant, encountering it is UB.
                            children.push(((val..=val).into(), Discriminator::Invalid));
                            vec![]
                        } else {
                            children.push(((val..=val).into(), Discriminator::Known(variant_id)));
                            vec![(tag_offset, val)]
                        }
                    } else {
                        // Niched or uninhabited variant that corresponds to no tag.
                        vec![]
                    };

                    // We include coroutine upvars in all variants
                    let upvar_offsets = if ty.is_coroutine() {
                        &offsets.raw[..tag_field.index()]
                    } else {
                        &[]
                    };
                    let field_offsets = upvar_offsets
                        .iter()
                        .chain(&variant_layout.field_offsets)
                        .map(|o| OffsetExpr::new(o.bytes()))
                        .collect();
                    variant_layouts[variant_id] = Some(VariantLayout {
                        field_offsets,
                        inhabited: variant_inhabited,
                        tagger,
                    });
                }

                let fallback = match tag_encoding {
                    r_abi::TagEncoding::Direct => Discriminator::Invalid,
                    // We follow what Minirust does:
                    // https://github.com/minirust/minirust/blob/master/tooling/minimize/src/enums.rs
                    r_abi::TagEncoding::Niche {
                        untagged_variant, ..
                    } => {
                        // Every value outside the valid range of the tag is invalid. The valid
                        // range is given as bits and may wrap around; we compare in `tag_ty`.
                        let valid = tag.valid_range(&self.t_ctx.tcx);
                        let start = tag_from_bits(valid.start);
                        let end = tag_from_bits(valid.end);
                        let (min, max) = match tag_ty {
                            IntegerTy::Signed(_) => (
                                tag_from_bits(tag_size.signed_int_min() as u128),
                                tag_from_bits(tag_size.signed_int_max() as u128),
                            ),
                            IntegerTy::Unsigned(_) => {
                                (tag_from_bits(0), tag_from_bits(tag_size.unsigned_int_max()))
                            }
                        };

                        let after_end = tag_from_bits(valid.end.wrapping_add(1));
                        let before_start = tag_from_bits(valid.start.wrapping_sub(1));
                        if start <= end {
                            // The valid range is contiguous: the invalid values are on either side.
                            if end < max {
                                children.push(((after_end..=max).into(), Discriminator::Invalid));
                            }
                            if min < start {
                                children
                                    .push(((min..=before_start).into(), Discriminator::Invalid));
                            }
                        } else {
                            // The valid range wraps around: the invalid values are in the middle.
                            if after_end <= before_start {
                                children.push((
                                    (after_end..=before_start).into(),
                                    Discriminator::Invalid,
                                ));
                            }
                        }
                        if variants[*untagged_variant].is_uninhabited() {
                            Discriminator::Invalid
                        } else {
                            Discriminator::Known(self.translate_variant_id(*untagged_variant))
                        }
                    }
                };

                // The ranges are disjoint; sort them for readability.
                children.sort_by_key(|(range, _): &(IntegerRange, _)| range.start);
                let discriminator = Discriminator::Branch {
                    offset: tag_offset_expr,
                    int_ty: tag_ty,
                    fallback: Box::new(fallback),
                    children,
                };

                Some(discriminator)
            }
            r_abi::Variants::Single { index } => {
                let variant_id = self.translate_variant_id(*index);
                match layout.fields() {
                    r_abi::FieldsShape::Arbitrary { .. } | r_abi::FieldsShape::Union(_) => {
                        record_field_layouts(self, ty_layout);

                        let variant_inhabited = self
                            .translate_inhabited_predicate(span, rustc_variant_inhabited(*index))
                            .ok()?;
                        variant_layouts[variant_id] =
                            translate_variant_layout_data(&layout, variant_inhabited, vec![]);
                    }
                    r_abi::FieldsShape::Array { .. } if ty.is_str() => {
                        // Charon models `str` as a struct containing a single `[u8]` field.
                        variant_layouts[variant_id] = Some(VariantLayout {
                            field_offsets: [OffsetExpr::new(0)].into(),
                            inhabited: InhabitedPredicate::mk_true(),
                            tagger: vec![],
                        });
                    }
                    r_abi::FieldsShape::Primitive | r_abi::FieldsShape::Array { .. } => {}
                }
                Some(Discriminator::trivial(variant_id))
            }
            r_abi::Variants::Empty => None,
        };

        // The only non-padding bytes are primitives (i.e. leaves of the layout).
        let union_chunks = ty.is_union().then(|| {
            select_bytes(&layout_cx, ty_layout, &|l| match l.fields {
                r_abi::FieldsShape::Primitive => Select::All,
                _ => Select::Recurse,
            })
        });
        let unsafe_cells = ty_layout.is_sized().then(|| {
            select_bytes(&layout_cx, ty_layout, &|l| {
                if l.ty.is_freeze(tcx, layout_cx.typing_env) {
                    Select::Nothing
                } else if l.ty.is_unsafe_cell()
                    // Like Miri, we don't track which variant is active: a non-`Freeze` enum or
                    // union is entirely `UnsafeCell`. See
                    // https://github.com/rust-lang/unsafe-code-guidelines/issues/236.
                    || matches!(l.fields, r_abi::FieldsShape::Union(_))
                    || matches!(l.variants, r_abi::Variants::Multiple { .. })
                {
                    Select::All
                } else {
                    Select::Recurse
                }
            })
        });

        Some(Layout {
            size,
            align,
            discriminator,
            inhabited,
            variant_layouts,
            union_chunks,
            unsafe_cells,
            repr,
        })
    }

    /// Generate a naive layout for this type.
    pub fn generate_naive_layout(&self, span: Span, ty: &TypeDeclKind) -> Result<Layout, Error> {
        match ty {
            TypeDeclKind::Struct(fields) => {
                let mut size = 0;
                let mut align = 0;
                let ptr_size = self.translated.the_target_information().target_pointer_size;
                let field_offsets = fields.map_ref(|field| {
                    let offset = size;
                    let size_of_ty = match field.ty.kind() {
                        TyKind::Scalar(scalar_ty) => scalar_ty.target_size(ptr_size) as u64,
                        // This is a lie, the pointers could be fat...
                        TyKind::Ref(..) | TyKind::RawPtr(..) | TyKind::FnPtr(..) => ptr_size,
                        _ => panic!("Unsupported type for `generate_naive_layout`: {ty:?}"),
                    };
                    // For these types, align == size is good enough.
                    let align_of_ty = size_of_ty;
                    size += size_of_ty;
                    align = std::cmp::max(align, align_of_ty);
                    OffsetExpr::new(offset)
                });

                Ok(Layout {
                    size: Size::new(size),
                    align: Size::new(align),
                    discriminator: None,
                    inhabited: InhabitedPredicate::mk_true(),
                    variant_layouts: IndexVec::from([Some(VariantLayout {
                        field_offsets,
                        tagger: vec![],
                        inhabited: InhabitedPredicate::mk_true(),
                    })]),
                    union_chunks: None,
                    unsafe_cells: None,
                    repr: ReprOptions::default(),
                })
            }
            _ => raise_error!(
                self,
                span,
                "`generate_naive_layout` only supports structs at the moment"
            ),
        }
    }

    /// Translate the body of a type declaration.
    ///
    /// Note that the type may be external, in which case we translate the body
    /// only if it is public (i.e., it is a public enumeration, or it is a
    /// struct with only public fields).
    pub(crate) fn translate_adt_def(
        &mut self,
        trans_id: TypeDeclId,
        def_span: Span,
        item_meta: &ItemMeta,
        def: &front::FullDef<'tcx>,
    ) -> Result<TypeDeclKind, Error> {
        use crate::frontend::AdtKind;
        let adt = def.kind().as_adt().unwrap();

        if item_meta.opacity.is_opaque() {
            return Ok(TypeDeclKind::Opaque);
        }

        let adt_kind = adt.adt_kind();
        if matches!(adt_kind, AdtKind::Tuple) && self.t_ctx.options.no_gen_tuple_structs {
            return Ok(TypeDeclKind::Opaque);
        }

        // The frontend's synthetic ADTs have no variants; we must construct the fields ourselves
        let synthetic_fields = match adt_kind {
            AdtKind::Tuple => {
                let item = def.this();
                let args = self.translate_generic_args_without_trait_refs(def_span, item)?;
                Some(args.types.into_iter().collect_vec())
            }
            AdtKind::Str => {
                let u8_is_sized = self.translate_sized_proof(def_span, self.tcx.types.u8)?;
                Some(vec![Ty::mk_slice(Ty::mk_u8(), u8_is_sized)])
            }
            _ => None,
        };
        if let Some(tys) = synthetic_fields {
            let fields = tys
                .into_iter()
                .enumerate()
                .map(|(field_id, ty)| Field {
                    span: def_span,
                    attr_info: AttrInfo::dummy_public(),
                    name: format!("_{field_id}"),
                    is_positional: true,
                    ty,
                })
                .collect();
            return Ok(TypeDeclKind::Struct(fields));
        }

        trace!("{}", trans_id);

        // In case the type is external, check if we should consider the type as
        // transparent (i.e., extract its body). If it is an enumeration, then yes
        // (because the variants of public enumerations are public, together with their
        // fields). If it is a structure, we check if all the fields are public.
        // If the `--extract-foreign-types` option is set, we can skip this check,
        // since it makes all type contents public.
        let variants: Vec<_> = adt
            .variants()
            .iter()
            .map(|variant| self.frontend_def(variant))
            .try_collect()?;
        let contents_are_public = self.t_ctx.options.extract_foreign_types
            || match adt_kind {
                AdtKind::Enum => true,
                AdtKind::Struct | AdtKind::Union => {
                    // Check the unique variant
                    error_assert!(self, def_span, variants.len() == 1);
                    variants[0]
                        .kind()
                        .as_variant()
                        .unwrap()
                        .fields()
                        .iter()
                        .all(|f| f.def_id.visibility(self.tcx) == Some(true))
                }
                // The rest are fake adt kinds that won't reach here.
                _ => unreachable!(),
            };

        if item_meta
            .opacity
            .with_content_visibility(contents_are_public)
            .is_opaque()
        {
            return Ok(TypeDeclKind::Opaque);
        }

        // The type is transparent: explore the variants
        let mut translated_variants: IndexVec<VariantId, Variant> = Default::default();
        for (i, variant_full_def) in variants.iter().enumerate() {
            let var_def = variant_full_def.kind().as_variant().unwrap();
            trace!("variant {i}: {var_def:?}");

            let mut fields: IndexVec<FieldId, Field> = Default::default();
            for (j, field_item) in var_def.fields().iter().enumerate() {
                let field_full_def = self.frontend_def(field_item)?;
                let field_def = field_full_def.kind().as_field().unwrap();
                trace!("variant {i}: field {j}: {field_def:?}");
                let field_span = self
                    .t_ctx
                    .translate_span(&field_full_def.span(self.frontend_state()));
                // Translate the field type
                let ty = self.translate_ty(field_span, field_def.ty())?;
                let field_attrs = self.t_ctx.translate_attr_info(&field_full_def);

                // Retrieve the field name.
                let name = field_def.name(self.frontend_state());
                let is_positional = name.is_none();
                let field_name = name.map_or_else(|| format!("_{j}"), |name| name.to_string());

                // Store the field
                let field = Field {
                    span: field_span,
                    attr_info: field_attrs,
                    name: field_name,
                    is_positional,
                    ty,
                };
                fields.push(field);
            }

            let discriminant =
                self.translate_discriminant(def_span, &var_def.discr_val(self.frontend_state()))?;
            let variant_span = self
                .t_ctx
                .translate_span(&variant_full_def.span(self.frontend_state()));
            let variant_name = var_def.name(self.frontend_state()).to_string();

            let mut variant_attrs = self.t_ctx.translate_attr_info(variant_full_def);
            // Propagate a `#[charon::variants_prefix(..)]` or `#[charon::variants_suffix(..)]` attribute to the variants.
            if variant_attrs.rename.is_none() {
                let prefix = item_meta
                    .attr_info
                    .attributes
                    .iter()
                    .filter_map(|a| a.as_variants_prefix())
                    .next()
                    .map(|attr| attr.as_str());
                let suffix = item_meta
                    .attr_info
                    .attributes
                    .iter()
                    .filter_map(|a| a.as_variants_suffix())
                    .next()
                    .map(|attr| attr.as_str());
                if prefix.is_some() || suffix.is_some() {
                    let prefix = prefix.unwrap_or_default();
                    let suffix = suffix.unwrap_or_default();
                    variant_attrs.rename = Some(format!("{prefix}{variant_name}{suffix}"));
                }
            }

            translated_variants.push_with(|id| Variant {
                id,
                span: variant_span,
                attr_info: variant_attrs,
                name: variant_name,
                fields,
                discriminant,
            });
        }

        // Register the type
        let type_def_kind: TypeDeclKind = match adt_kind {
            AdtKind::Struct => TypeDeclKind::Struct(translated_variants[0].fields.clone()),
            AdtKind::Enum => TypeDeclKind::Enum(translated_variants),
            AdtKind::Union => TypeDeclKind::Union(translated_variants[0].fields.clone()),
            // The rest are fake adt kinds that won't reach here.
            _ => unreachable!(),
        };

        Ok(type_def_kind)
    }

    fn translate_discriminant(
        &mut self,
        def_span: Span,
        discr: &front::DiscriminantValue<'tcx>,
    ) -> Result<IntegerValue, Error> {
        let ty = self.translate_ty(def_span, &discr.ty)?;
        let scalar_ty = ty.kind().as_scalar().unwrap();
        match scalar_ty.as_integer() {
            Some(int_ty) => Ok(IntegerValue::from_bits(*int_ty, discr.val)),
            None => raise_error!(self, def_span, "unexpected discriminant type: {ty:?}",),
        }
    }

    fn translate_inhabited_predicate(
        &mut self,
        span: Span,
        predicate: ty::inhabitedness::InhabitedPredicate<'tcx>,
    ) -> Result<InhabitedPredicate, Error> {
        use ty::inhabitedness::InhabitedPredicate as RustcPredicate;
        Ok(match predicate {
            RustcPredicate::True => InhabitedPredicateKind::True,
            RustcPredicate::False => InhabitedPredicateKind::False,
            RustcPredicate::ConstIsZero(value) => {
                InhabitedPredicateKind::ConstIsZero(self.translate_ty_constant_expr(span, &value)?)
            }
            // We only retain layout-relevant inhabitedness.
            RustcPredicate::NotInModule(_) => InhabitedPredicateKind::False,
            RustcPredicate::GenericType(ty) => {
                InhabitedPredicateKind::GenericType(self.translate_rustc_ty(span, &ty)?)
            }
            RustcPredicate::OpaqueType(key) => {
                // Reveal the opaque type.
                let opaque_ty = self
                    .tcx
                    .type_of(key.def_id)
                    .instantiate(self.tcx, key.args)
                    .skip_norm_wip();
                return self
                    .translate_inhabited_predicate(span, opaque_ty.inhabited_predicate(self.tcx));
            }
            RustcPredicate::And(&[left, right]) => InhabitedPredicateKind::And(vec![
                self.translate_inhabited_predicate(span, left)?,
                self.translate_inhabited_predicate(span, right)?,
            ]),
            RustcPredicate::Or(&[left, right]) => InhabitedPredicateKind::Or(vec![
                self.translate_inhabited_predicate(span, left)?,
                self.translate_inhabited_predicate(span, right)?,
            ]),
        }
        .into_pred())
    }

    pub fn translate_repr_options(
        &mut self,
        frontend_repr_options: &front::ReprOptions,
    ) -> ReprOptions {
        let repr_algo = if frontend_repr_options.flags.is_simd {
            ReprAlgorithm::Simd
        } else if frontend_repr_options.flags.is_c {
            ReprAlgorithm::C
        } else {
            ReprAlgorithm::Rust
        };

        let align_mod = if let Some(align) = &frontend_repr_options.align {
            Some(AlignmentModifier::Align(align.bytes()))
        } else if let Some(pack) = &frontend_repr_options.pack {
            Some(AlignmentModifier::Pack(pack.bytes()))
        } else {
            None
        };

        let explicit_discr_type =
            frontend_repr_options
                .int_specified
                .then(|| match frontend_repr_options.typ.kind() {
                    front::TyKind::Int(ty) => {
                        IntegerTy::Signed(Self::translate_frontend_int_ty(ty))
                    }
                    front::TyKind::Uint(ty) => {
                        IntegerTy::Unsigned(Self::translate_frontend_uint_ty(ty))
                    }
                    ty => unreachable!("explicit enum discriminant type is not an integer: {ty:?}"),
                });

        ReprOptions {
            transparent: frontend_repr_options.flags.is_transparent,
            explicit_discr_type,
            repr_algo,
            align_modif: align_mod,
        }
    }
}
