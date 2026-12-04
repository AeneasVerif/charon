use super::translate_ctx::*;
use crate::frontend::{self as front, SInto};
use charon_lib::{ast::*, ids::IndexVec};

impl<'tcx> TranslateCtx<'tcx> {
    pub fn recognize_builtin_impl(
        &self,
        trait_data: &front::BuiltinTraitData,
    ) -> Option<BuiltinImplData> {
        Some(match trait_data {
            front::BuiltinTraitData::Destruct(x) => {
                match x {
                    front::DestructData::Noop => BuiltinImplData::NoopDestruct,
                    front::DestructData::Implicit => BuiltinImplData::UntrackedDestruct,
                    // Supported types are replaced by a `TraitImpl` earlier. Unsupported types
                    // like coroutines have drop glue that we cannot translate yet.
                    front::DestructData::Glue { .. } => return None,
                }
            }
            front::BuiltinTraitData::Auto => BuiltinImplData::Auto,
            front::BuiltinTraitData::Other(item) => {
                use front::SolverTraitLangItem;
                // The ones for which we return `None` are those I don't think would show up in a
                // builtin impl.
                match item {
                    SolverTraitLangItem::AsyncFn => BuiltinImplData::AsyncFn,
                    SolverTraitLangItem::AsyncFnKindHelper => return None,
                    SolverTraitLangItem::AsyncFnMut => BuiltinImplData::AsyncFnMut,
                    SolverTraitLangItem::AsyncFnOnce => BuiltinImplData::AsyncFnOnce,
                    SolverTraitLangItem::AsyncIterator => return None,
                    SolverTraitLangItem::BikeshedGuaranteedNoDrop => return None,
                    SolverTraitLangItem::Clone => BuiltinImplData::Clone,
                    SolverTraitLangItem::Copy => BuiltinImplData::Copy,
                    SolverTraitLangItem::Coroutine => BuiltinImplData::Coroutine,
                    SolverTraitLangItem::Debug => return None,
                    SolverTraitLangItem::Destruct => BuiltinImplData::UntrackedDestruct,
                    SolverTraitLangItem::DiscriminantKind => BuiltinImplData::DiscriminantKind,
                    SolverTraitLangItem::Drop => return None,
                    SolverTraitLangItem::Eq => return None,
                    SolverTraitLangItem::Field => return None,
                    SolverTraitLangItem::Fn => BuiltinImplData::Fn,
                    SolverTraitLangItem::FnAddrTrait => BuiltinImplData::FnAddr,
                    SolverTraitLangItem::FnMut => BuiltinImplData::FnMut,
                    SolverTraitLangItem::FnOnce => BuiltinImplData::FnOnce,
                    SolverTraitLangItem::FnPtrTrait => BuiltinImplData::FnPtr,
                    SolverTraitLangItem::Freeze => BuiltinImplData::Auto,
                    SolverTraitLangItem::FusedIterator => return None,
                    SolverTraitLangItem::Future => BuiltinImplData::Future,
                    SolverTraitLangItem::Iterator => return None,
                    SolverTraitLangItem::MetaSized => BuiltinImplData::MetaSized,
                    SolverTraitLangItem::Move => BuiltinImplData::Auto,
                    SolverTraitLangItem::PointeeSized => BuiltinImplData::PointeeSized,
                    SolverTraitLangItem::PointeeTrait => BuiltinImplData::Pointee,
                    SolverTraitLangItem::Send => BuiltinImplData::Auto,
                    SolverTraitLangItem::Sized => BuiltinImplData::Sized,
                    SolverTraitLangItem::Sync => BuiltinImplData::Auto,
                    SolverTraitLangItem::TransmuteTrait => BuiltinImplData::Transmute,
                    SolverTraitLangItem::TrivialClone => BuiltinImplData::Auto,
                    SolverTraitLangItem::TryAsDyn => BuiltinImplData::TryAsDynCompatible,
                    SolverTraitLangItem::Tuple => BuiltinImplData::Tuple,
                    SolverTraitLangItem::Unpin => BuiltinImplData::Auto,
                    SolverTraitLangItem::Unsize => BuiltinImplData::Unsize,
                }
            }
        })
    }
}

impl<'tcx, 'ctx> ItemTransCtx<'tcx, 'ctx> {
    /// If this trait proof is a built-in impl for which we generate a trait impl, return
    /// resolved references to the impl and method.
    pub fn recognize_generated_impl_proof(
        &self,
        trait_proof: &front::TraitProof<'tcx>,
    ) -> Option<(front::ItemRef<'tcx>, front::ItemRef<'tcx>)> {
        let s = self.frontend_state_with_id();
        let front::TraitProofKind::Builtin { trait_data, .. } = &trait_proof.kind else {
            return None;
        };
        use front::SolverTraitLangItem::*;
        match trait_data {
            front::BuiltinTraitData::Destruct(front::DestructData::Glue { ty }) => {
                let item = match ty.kind() {
                    front::TyKind::Adt(adt) => &adt.item,
                    front::TyKind::Closure(closure) => &closure.item,
                    front::TyKind::Array(array) => &array.item,
                    front::TyKind::Slice(slice) => &slice.item,
                    front::TyKind::Tuple(tuple) => &tuple.item,
                    _ => return None,
                };
                let destruct_def_id = &trait_proof.pred.frontend_skip_binder_ref().def_id;
                let impl_item = item.make_derived(s, front::DerivedItemKind::DestructImpl);
                let method_def_id = destruct_def_id
                    .clone()
                    .make_derived(front::DerivedItemKind::DropGlueMethodDef);
                let method_item = impl_item.make_derived(
                    s,
                    front::DerivedItemKind::BuiltinAssocItemImpl(method_def_id),
                );
                Some((impl_item, method_item))
            }
            front::BuiltinTraitData::Other(lang_item @ (Clone | FnAddrTrait | FnPtrTrait)) => {
                let shim = match lang_item {
                    Clone => front::ShimTrait::Clone,
                    FnAddrTrait => front::ShimTrait::FnAddr,
                    FnPtrTrait => front::ShimTrait::FnPtr,
                    _ => unreachable!(),
                };
                let ty = trait_proof
                    .pred
                    .frontend_skip_binder_ref()
                    .generic_args
                    .first()?
                    .as_type()?;
                let item = match ty.kind() {
                    front::TyKind::Tuple(tuple) => tuple.item.erase(s),
                    // This happens to be correct because the only other types to get a
                    // builtin impl are closures, fn pointers and fn defs!
                    // TODO(coroutines): ... well there's also coroutines but we don't
                    // support those for now.
                    _ => ty.callable_item()?.erase(s),
                };
                let impl_item = item.make_derived(s, front::DerivedItemKind::ShimImpl(shim));
                let method_def_id = (self.tcx)
                    .require_lang_item(shim.method_lang_item(), rustc_span::DUMMY_SP)
                    .sinto(s);
                let method_item = impl_item.make_derived(
                    s,
                    front::DerivedItemKind::BuiltinAssocItemImpl(method_def_id),
                );
                Some((impl_item, method_item))
            }
            front::BuiltinTraitData::Other(lang_item @ (FnOnce | FnMut | Fn)) => {
                let kind = match lang_item {
                    front::SolverTraitLangItem::FnOnce => ClosureKind::FnOnce,
                    front::SolverTraitLangItem::FnMut => ClosureKind::FnMut,
                    front::SolverTraitLangItem::Fn => ClosureKind::Fn,
                    _ => unreachable!(),
                };
                // We skip the binder and erase regions to avoid bound vars escaping.
                let callable_ty = trait_proof
                    .pred
                    .frontend_skip_binder_ref()
                    .generic_args
                    .first()?
                    .as_type()?;
                let item = callable_ty.callable_item()?;
                let item = item.erase(s);
                Some((
                    item.make_derived(s, front::DerivedItemKind::FnImpl(kind.into())),
                    item.make_derived_fn_call_method(s, kind.into()),
                ))
            }
            _ => None,
        }
    }

    /// Translates the given predicates and stores them as resuired preciates of the innermost
    /// binder.
    ///
    /// This function should be called **after** we translated the generics (type parameters,
    /// regions...).
    pub(crate) fn register_predicates(
        &mut self,
        preds: &front::GenericPredicates<'tcx>,
        origin: PredicateOrigin,
    ) -> Result<(), Error> {
        self.translate_predicates(preds, origin, None)?;
        Ok(())
    }

    /// Translates the given predicates. This function should be called **after** we translated the
    /// generics (type parameters, regions...).
    pub(crate) fn translate_predicates(
        &mut self,
        preds: &front::GenericPredicates<'tcx>,
        origin: PredicateOrigin,
        // Either put clauses there or in the innermost binder.
        mut trait_clauses: Option<&mut IndexVec<TraitClauseId, TraitParam>>,
    ) -> Result<(), Error> {
        if trait_clauses.is_none() {
            // Register the mapping from trait preds to their id early on, as these can be mentioned
            // while translating any other predicate including themselves. Each trait pred gives rise
            // to exactly one trait clause inserted into `trait_clauses`, which we use to compute
            // clause ids.
            let next_clause_id = self.innermost_generics_mut().trait_clauses.next_idx();
            for (i, pred) in preds
                .predicates
                .iter()
                .filter(|pred| {
                    matches!(
                        pred.clause.kind.frontend_skip_binder_ref(),
                        front::ClauseKind::Trait(_)
                    )
                })
                .enumerate()
            {
                self.innermost_binder_mut().trait_preds.insert(
                    pred.id.clone(),
                    (next_clause_id + i, pred.clause.kind.bound_vars.len()),
                );
            }
        }

        for pred in &preds.predicates {
            self.translate_predicate(pred, origin.clone(), trait_clauses.as_deref_mut())?;
        }
        Ok(())
    }

    pub(crate) fn translate_poly_trait_ref(
        &mut self,
        span: Span,
        bound_trait_ref: &front::Binder<front::TraitRef<'tcx>>,
    ) -> Result<PolyTraitDeclRef, Error> {
        self.translate_region_binder(span, bound_trait_ref, move |ctx, trait_ref| {
            ctx.translate_trait_ref(span, trait_ref)
        })
    }

    pub(crate) fn translate_trait_predicate(
        &mut self,
        span: Span,
        trait_pred: &front::TraitPredicate<'tcx>,
    ) -> Result<TraitDeclRef, Error> {
        // we don't handle negative trait predicates.
        assert!(trait_pred.is_positive);
        self.translate_trait_ref(span, &trait_pred.trait_ref)
    }

    pub(crate) fn translate_trait_ref(
        &mut self,
        span: Span,
        trait_ref: &front::TraitRef<'tcx>,
    ) -> Result<TraitDeclRef, Error> {
        self.translate_trait_decl_ref(span, trait_ref)
    }

    pub(crate) fn translate_predicate(
        &mut self,
        pred: &front::GenericPredicate<'tcx>,
        mut origin: PredicateOrigin,
        // Either put clauses there or in the innermost binder.
        mut trait_clauses: Option<&mut IndexVec<TraitClauseId, TraitParam>>,
    ) -> Result<(), Error> {
        use crate::frontend::ClauseKind;
        let clause = &pred.clause;
        trace!("{:?}", clause);
        let span = self.translate_span(&pred.span);
        match clause.kind.frontend_skip_binder_ref() {
            ClauseKind::Trait(trait_pred) => {
                if matches!(pred.id, front::GenericPredicateId::TraitSelf) {
                    origin = PredicateOrigin::TraitSelf;
                }
                let trait_pred = self.translate_region_binder(span, &clause.kind, |ctx, _| {
                    ctx.translate_trait_predicate(span, trait_pred)
                })?;
                let clause_id = trait_clauses
                    .as_deref_mut()
                    .unwrap_or(&mut self.innermost_generics_mut().trait_clauses)
                    .push_with(|clause_id| TraitParam {
                        clause_id,
                        origin,
                        span: Some(span),
                        trait_: trait_pred,
                    });

                if trait_clauses.is_none() {
                    // Sanity check.
                    let expected_clause_id = self
                        .innermost_binder_mut()
                        .trait_preds
                        .get(&pred.id)
                        .unwrap();
                    debug_assert_eq!(clause_id, expected_clause_id.0);
                }
            }
            ClauseKind::RegionOutlives(p) => {
                let pred = self.translate_region_binder(span, &clause.kind, |ctx, _| {
                    let r0 = ctx.translate_region(span, &p.lhs)?;
                    let r1 = ctx.translate_region(span, &p.rhs)?;
                    Ok(OutlivesPred(r0, r1))
                })?;
                self.innermost_generics_mut().outlives.push(pred);
            }
            ClauseKind::TypeOutlives(p) => {
                let pred = self.translate_region_binder(span, &clause.kind, |ctx, _| {
                    let ty = ctx.translate_ty(span, &p.lhs)?;
                    let r = ctx.translate_region(span, &p.rhs)?;
                    Ok(OutlivesPred(Region::Lub(ty), r))
                })?;
                self.innermost_generics_mut().outlives.push(pred);
            }
            ClauseKind::Projection(p) => {
                // This is used to express constraints over associated types.
                // For instance:
                // ```
                // T : Foo<S = String>
                //         ^^^^^^^^^^
                // ```
                let pred = self.translate_region_binder(span, &clause.kind, |ctx, _| {
                    let trait_ref = ctx.translate_trait_proof(span, &p.trait_proof)?.erase();
                    let ty = ctx.translate_ty(span, &p.ty)?;
                    let type_id =
                        ctx.translate_assoc_type_id(trait_ref.trait_id(), &p.assoc_item.def_id)?;
                    Ok(TraitTypeConstraint {
                        trait_ref,
                        type_id,
                        ty,
                    })
                })?;
                self.innermost_generics_mut()
                    .trait_type_constraints
                    .push(pred);
            }
            ClauseKind::ConstArgHasType(..) => {
                // These are used for trait resolution to get access to the type of const generics.
                // We don't need them.
            }
            ClauseKind::HostEffect(..) => {
                // These are used for `const Trait` clauses. Part of the `const_traits` unstable
                // features. We ignore them for now.
            }
            ClauseKind::WellFormed(..) | ClauseKind::ConstEvaluatable(..) => {
                // This is e.g. a clause `[(); N+1]:` (without anything after the `:`). This is
                // used to require that the fallible `N+1` expression succeeds, so that it can be
                // used at the type level. Part of the `generic_const_exprs` unstable feature.
            }
            ClauseKind::UnstableFeature(..) => {
                // Unclear what this means, related to stability markers which we don't care about.
            }
            #[expect(unreachable_patterns)]
            kind => raise_error!(self, span, "Unsupported clause: {:?}", kind),
        }
        Ok(())
    }

    pub(crate) fn translate_trait_proofs(
        &mut self,
        span: Span,
        impl_sources: &[front::TraitProof<'tcx>],
    ) -> Result<IndexVec<TraitClauseId, PolyTraitRef>, Error> {
        impl_sources
            .iter()
            .map(|x| self.translate_trait_proof(span, x))
            .try_collect()
    }

    #[tracing::instrument(skip(self, span, trait_proof))]
    pub(crate) fn translate_trait_proof(
        &mut self,
        span: Span,
        trait_proof: &front::TraitProof<'tcx>,
    ) -> Result<PolyTraitRef, Error> {
        let trait_decl_ref = self.translate_poly_trait_ref(span, &trait_proof.pred)?;

        match self.translate_trait_proof_aux(span, trait_proof, trait_decl_ref.clone()) {
            Ok(res) => Ok(res),
            Err(err) => {
                register_error!(self, span, "Error during trait resolution: {}", &err.msg);
                Ok(PolyTraitRef::new(
                    TraitRefKind::Unknown(err.msg),
                    trait_decl_ref,
                ))
            }
        }
    }

    pub(crate) fn translate_trait_proof_aux(
        &mut self,
        span: Span,
        impl_source: &front::TraitProof<'tcx>,
        trait_decl_ref: PolyTraitDeclRef,
    ) -> Result<PolyTraitRef, Error> {
        trace!("trait_proof: {:#?}", impl_source);
        use crate::frontend::TraitProofKind;

        let kind = match &impl_source.kind {
            TraitProofKind::Concrete(item) => {
                let impl_ref = self.translate_trait_impl_ref(span, item)?;
                TraitRefKind::TraitImpl(impl_ref)
            }
            TraitProofKind::SelfProof => TraitRefKind::SelfId,
            TraitProofKind::LocalBound(id) => match self.lookup_clause_var(span, id) {
                Ok((var, region_count)) => {
                    TraitRefKind::Clause(var, self.translate_erased_region_args(region_count))
                }
                Err(err) => TraitRefKind::Unknown(err.msg),
            },
            TraitProofKind::Derived {
                base,
                path: path_elem,
            } => {
                let trait_ref = self.translate_trait_proof(span, base)?.erase();
                match path_elem {
                    front::TraitProofImpliedPredicate::AssocItem {
                        item,
                        index,
                        bound_region_count,
                    } => {
                        let assoc_type_id =
                            self.translate_assoc_type_id(trait_ref.trait_id(), &item.def_id)?;
                        let generics = self.translate_generic_args(span, item)?;
                        TraitRefKind::ItemClause {
                            trait_ref,
                            type_id: assoc_type_id,
                            generics,
                            clause_id: TraitClauseId::new(*index),
                            clause_args: self.translate_erased_region_args(*bound_region_count),
                        }
                    }
                    front::TraitProofImpliedPredicate::Parent {
                        index,
                        bound_region_count,
                    } => TraitRefKind::ParentClause(
                        trait_ref,
                        TraitClauseId::new(*index),
                        self.translate_erased_region_args(*bound_region_count),
                    ),
                }
            }
            TraitProofKind::Dyn(proof) => {
                // Translate the proof in the context of the clauses bound by the dyn type.
                let bound_proof = self.translate_dyn_binder(span, proof, |ctx, _, proof| {
                    ctx.translate_trait_proof(span, proof)
                })?;

                // Instantiate the fake type with the actual `dyn Trait` and a `TraitRefKind::Dyn`
                // for each base clause. That way, `TraitRefKind::Dyn` is only used for clauses
                // directly in the `dyn Trait1 + Trait2` type.
                let args = {
                    let dyn_ty = trait_decl_ref.clone().erase().generics.types[0].clone();
                    assert!(dyn_ty.is_dyn_trait());
                    let mut args = GenericArgs::new_types([dyn_ty].into());
                    args.trait_refs = bound_proof
                        .params
                        .trait_clauses
                        .clone()
                        .substitute(&args)
                        .map(|clause| PolyTraitRef::new(TraitRefKind::Dyn, clause.trait_));
                    args
                };
                let trait_ref = bound_proof.apply(&args).erase();
                assert_eq!(trait_ref.trait_id(), trait_decl_ref.skip_binder.id);
                trait_ref.kind.clone()
            }
            TraitProofKind::Builtin {
                trait_data,
                proofs: trait_proofs,
                types,
                ..
            } => {
                let tref = &impl_source.pred;
                let trait_def = self.poly_frontend_def(&tref.frontend_skip_binder_ref().def_id)?;
                match trait_data {
                    _ if let Some((item, _)) = self.recognize_generated_impl_proof(impl_source) => {
                        TraitRefKind::TraitImpl(self.translate_trait_impl_ref(span, &item)?)
                    }
                    _ if let Some(builtin_data) = self.recognize_builtin_impl(trait_data) => {
                        let parent_trait_refs = self.translate_trait_proofs(span, trait_proofs)?;
                        let types: IndexMap<AssocTypeId, _> = if self.monomorphize() {
                            IndexMap::new()
                        } else {
                            let tdecl_id = trait_decl_ref.skip_binder.id;
                            let mut type_map = IndexMap::new();
                            for (def_id, ty, trait_proofs) in types {
                                let assoc_type_id =
                                    self.translate_assoc_type_id(tdecl_id, def_id)?;
                                let assoc_ty = TraitAssocTyImpl {
                                    value: self.translate_ty(span, ty)?,
                                    implied_trait_refs: self
                                        .translate_trait_proofs(span, trait_proofs)?,
                                };
                                type_map.set_slot_extend(assoc_type_id, assoc_ty);
                            }
                            type_map
                        };
                        let vtable = self.translate_region_binder(span, tref, |ctx, tref| {
                            ctx.translate_vtable_instance_ref_no_enqueue(
                                span,
                                tref,
                                &tref.make_derived(
                                    ctx.frontend_state_with_id(),
                                    front::DerivedItemKind::MarkerImpl,
                                ),
                            )
                        })?;
                        let vtable = self.erase_region_binder(vtable);
                        TraitRefKind::BuiltinOrAuto {
                            builtin_data,
                            parent_trait_refs,
                            types,
                            vtable,
                        }
                    }
                    _ => raise_error!(
                        self,
                        span,
                        "found a built-in trait impl we did not recognize: \
                        {:?} (lang_item={:?})",
                        trait_def.def_id(),
                        trait_def.lang_item,
                    ),
                }
            }
            TraitProofKind::Error(msg) => {
                if self.error_on_trait_proof_error {
                    register_error!(self, span, "Error during trait resolution: {}", msg);
                }
                TraitRefKind::Unknown(msg.clone())
            }
        };
        Ok(PolyTraitRef::new(kind, trait_decl_ref))
    }
}
