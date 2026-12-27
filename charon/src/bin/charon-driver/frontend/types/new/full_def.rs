use crate::frontend::prelude::*;

use enum_as_inner::EnumAsInner;
use rustc_attr_ir::LangItem;
use rustc_hir as hir;
use rustc_hir::def::DefKind as RDefKind;
use rustc_middle::mir;
use rustc_middle::ty;
use rustc_middle::ty::Interner;
use std::cell::OnceCell;
use std::sync::Arc;

impl ShimTrait {
    /// The lang item of the implemented trait.
    pub fn lang_item(self) -> LangItem {
        match self {
            ShimTrait::Clone => LangItem::Clone,
            ShimTrait::FnAddr => LangItem::FnAddrTrait,
            ShimTrait::FnPtr => LangItem::FnPtrTrait,
        }
    }

    /// The lang item of the method that is implemented by the shim.
    pub fn method_lang_item(self) -> LangItem {
        match self {
            ShimTrait::Clone => LangItem::CloneFn,
            ShimTrait::FnAddr => LangItem::FnAddrAsPtr,
            ShimTrait::FnPtr => LangItem::FnPtrFromPtr,
        }
    }
}

/// The lang items of the trait implemented by a coroutine of this kind, and of the required method
/// of that trait, which we implement with the body of the coroutine.
pub fn coroutine_lang_items(kind: hir::CoroutineKind) -> (LangItem, LangItem) {
    use hir::CoroutineDesugaring::*;
    match kind {
        hir::CoroutineKind::Coroutine(_) => (LangItem::Coroutine, LangItem::CoroutineResume),
        hir::CoroutineKind::Desugared(Async, _) => (LangItem::Future, LangItem::FuturePoll),
        hir::CoroutineKind::Desugared(Gen, _) => (LangItem::Iterator, LangItem::IteratorNext),
        hir::CoroutineKind::Desugared(AsyncGen, _) => {
            (LangItem::AsyncIterator, LangItem::AsyncIteratorPollNext)
        }
    }
}

impl DefId {
    /// The trait implemented by this impl.
    pub fn impl_trait_ref<'tcx>(
        &self,
        s: &impl BaseState<'tcx>,
    ) -> ty::EarlyBinder<'tcx, ty::TraitRef<'tcx>> {
        if let Some(def_id) = self.as_real_def_id() {
            s.base().tcx.impl_trait_ref(def_id)
        } else {
            let def = self.full_def(s);
            let impl_ = def.kind().as_trait_impl().expect("expected a trait impl");
            ty::EarlyBinder::bind(s.base().tcx, impl_.rustc_trait_ref)
        }
    }

    /// Get the full definition of this item.
    pub fn full_def<'tcx, S>(&self, s: &S) -> Arc<FullDef<'tcx>>
    where
        S: BaseState<'tcx>,
    {
        self.full_def_maybe_instantiated(s, None)
    }

    /// Get the full definition of this item, instantiated if `args` is `Some`.
    pub fn full_def_maybe_instantiated<'tcx, S>(
        &self,
        s: &S,
        args: Option<ty::GenericArgs<'tcx>>,
    ) -> Arc<FullDef<'tcx>>
    where
        S: BaseState<'tcx>,
    {
        if let Some(def) = s.with_item_cache(self, |cache| cache.full_defs.get(&args).cloned()) {
            return def;
        }
        let s = &s.with_frontend_owner(self);
        let def = Arc::new(FullDef::translate(s, self, args));
        s.with_cache(|cache| {
            cache.full_defs.insert(args, def.clone());
        });
        def
    }
}

impl<'tcx> ItemRef<'tcx> {
    /// Get the full definition of the item, instantiated with the provided generics.
    pub fn instantiated_full_def<S>(&self, s: &S) -> Arc<FullDef<'tcx>>
    where
        S: BaseState<'tcx>,
    {
        let args = self.rustc_args(s);
        self.def_id.full_def_maybe_instantiated(s, Some(args))
    }

    /// Get the drop glue shim for this. Panics if the `DefKind` isn't appropriate.
    pub fn drop_glue_shim<S>(&self, s: &S) -> mir::Body<'tcx>
    where
        S: BaseState<'tcx>,
    {
        let s = &s.with_frontend_owner(&self.def_id);
        let args = self.rustc_args(s);
        crate::frontend::drop_glue_shim(s, &self.def_id, Some(args))
    }

    /// Get the function signature of this item if it has one.
    pub fn fn_sig<S: UnderOwnerState<'tcx>>(&self, s: &S) -> PolyFnSig<'tcx> {
        let def = self.def_id.full_def(s);
        let sig = match def.kind() {
            FullDefKind::Fn(f) => f.rustc_sig,
            _ => panic!("expected a function item"),
        };
        substitute(s.base().tcx, s.typing_env(), Some(self.rustc_args(s)), sig).sinto(s)
    }
}

/// Gathers a lot of definition information about a [`rustc_hir::def_id::DefId`].
#[derive(Debug, Clone)]
pub struct FullDef<'tcx> {
    /// A reference to the current item. If the item was provided with generic args, they are
    /// stored here; otherwise the args are the identity_args for this item.
    this: ItemRef<'tcx>,
    kind: FullDefKind<'tcx>,
}

impl<'tcx> FullDef<'tcx> {
    /// Construct the `FullDef` for this item. If `args` is `Some`, the returned `FullDef` will be
    /// instantiated with the provided generics.
    fn translate<S>(s: &S, def_id: &DefId, args: Option<ty::GenericArgs<'tcx>>) -> FullDef<'tcx>
    where
        S: UnderOwnerState<'tcx>,
    {
        let tcx = s.base().tcx;

        // Store extra placeholder regions we use if erased lifetimes are found in identity args.
        let mut extra_early_regions = vec![];
        let this = if def_id.can_have_generics(s) {
            // Construct the args for this item, unerasing lifetimes found erased (see
            // `ParamEnv.extra_early_regions`).
            let (identity_args, regions) = def_id.identity_args_with_extra_regions(s);
            extra_early_regions = regions;
            let args_or_default = substitute(tcx, s.typing_env(), args, identity_args);
            ItemRef::translate_from_frontend_def_id(s, def_id.clone(), args_or_default)
        } else {
            ItemRef::dummy_without_generics(s, def_id.clone())
        };

        let kind;
        match &def_id.base {
            &DefIdBase::Synthetic(item) => {
                let param_env = get_param_env(s, args, this.typing_parent(s));
                match item {
                    SyntheticItem::Array
                    | SyntheticItem::Slice
                    | SyntheticItem::Tuple(..)
                    | SyntheticItem::Str => {
                        let adt_kind = match item {
                            SyntheticItem::Array => AdtKind::Array,
                            SyntheticItem::Slice => AdtKind::Slice,
                            SyntheticItem::Tuple(..) => AdtKind::Tuple,
                            SyntheticItem::Str => AdtKind::Str,
                            SyntheticItem::FnPtr(_) => unreachable!(),
                        };
                        kind = FullDefKind::Adt(Adt {
                            rustc_self_ty: Some(inst_binder(
                                tcx,
                                s.typing_env(),
                                args,
                                def_id.type_of(s),
                            )),
                            param_env,
                            adt_kind,
                            variants: [].into_iter().collect(),
                            repr: ReprOptions {
                                int_specified: false,
                                typ: Ty::new(s, TyKind::Int(IntTy::Isize)),
                                align: None,
                                pack: None,
                                flags: Default::default(),
                            },
                        });
                    }
                    SyntheticItem::FnPtr(_) => {
                        let self_ty = inst_binder(tcx, s.typing_env(), args, def_id.type_of(s));
                        let ty::TyKind::FnPtr(sig_tys, header) = self_ty.kind() else {
                            unreachable!()
                        };
                        let sig = sig_tys.with(*header);
                        let late_bound_scope = item.late_bound_scope(s);
                        let frontend_sig: PolyFnSig<'tcx> = sig.sinto(s);
                        kind = FullDefKind::FnPtr(FnPointer {
                            rustc_sig: sig,
                            param_env: ParamEnv {
                                late_bound: Some(LateBinder {
                                    binder: frontend_sig.rebind(()),
                                    def_id: late_bound_scope.sinto(s),
                                }),
                                ..param_env
                            },
                            sig: frontend_sig,
                        });
                    }
                }
            }
            &DefIdBase::Promoted(rust_def_id, promoted_id) => {
                let mut param_env = ParamEnv::empty(s, this.typing_parent(s).as_ref());
                param_env.soft_parent = this.soft_typing_parent(s).0;
                let ty = rustc_const_uneval::promoted_body(tcx, rust_def_id, promoted_id, |body| {
                    body.local_decls[rustc_middle::mir::RETURN_PLACE].ty
                });
                let ty = substitute(tcx, s.typing_env(), args, ty).sinto(s);
                kind = FullDefKind::Const(Const {
                    def_id: def_id.clone(),
                    name: None,
                    param_env,
                    container: None,
                    ty,
                });
            }
            DefIdBase::Real(_) => {
                let mut param_env = if def_id.can_have_generics(s) {
                    get_param_env(s, args, this.typing_parent(s))
                } else {
                    ParamEnv::empty(s, None)
                };
                let (soft_parent, _, _) = this.soft_typing_parent(s);
                param_env.soft_parent = soft_parent;
                if def_id.is_typeck_child(s) {
                    // Record the value of the inference-only type vars.
                    let identity_args = this.rustc_args(s);
                    for param in &mut param_env.generics.params {
                        let GenericParamDefKind::Type {
                            inference_value, ..
                        } = &mut param.kind
                        else {
                            unreachable!("typeck_child inference parameters must be types")
                        };
                        *inference_value =
                            Some(identity_args[param.index as usize].expect_ty().sinto(s));
                    }
                    // Record the extra early regions added into these vars.
                    param_env.extra_early_regions = extra_early_regions.sinto(s);
                }

                kind = translate_full_def_kind(s, &this, args, param_env);
            }
            DefIdBase::DerivedItem(base, derived_kind) => {
                let base_def = base.full_def_maybe_instantiated(s, args);
                kind = match derived_kind {
                    DerivedItemKind::SingleVariant => {
                        let adt = tcx.adt_def(base.real_rust_def_id());
                        let variant = adt.non_enum_variant();
                        FullDefKind::Variant(Variant {
                            def_id: def_id.clone(),
                            param_env: get_param_env(s, args, this.typing_parent(s)),
                            variant_idx: rustc_abi::FIRST_VARIANT,
                            fields: variant
                                .fields
                                .iter()
                                .map(|f| this.with_def_id(s, &f.did.sinto(s)))
                                .collect(),
                        })
                    }
                    DerivedItemKind::Initializer => {
                        let output = inst_binder(
                            tcx,
                            s.typing_env(),
                            Some(base_def.this().rustc_args(s)),
                            base.type_of(s),
                        );
                        let rustc_sig =
                            ty::Binder::dummy(tcx.mk_fn_sig([], output, ty::FnSigKind::dummy()));
                        FullDefKind::Fn(Fn {
                            def_id: def_id.clone(),
                            name: None,
                            param_env: base_def.param_env().unwrap().clone(),
                            container: None,
                            rustc_sig,
                            sig: rustc_sig.sinto(s),
                        })
                    }
                    DerivedItemKind::IntrinsicFallback => {
                        let mut f = base_def.kind().as_fn().unwrap().clone();
                        f.def_id = def_id.clone();
                        FullDefKind::Fn(f)
                    }
                    DerivedItemKind::ReifyShim => {
                        let mut f = base_def.kind().as_fn().unwrap().clone();
                        f.def_id = def_id.clone();
                        f.container = None;
                        FullDefKind::Fn(f)
                    }
                    DerivedItemKind::ClosureAsFnCast => {
                        let closure = base_def.kind().as_closure().unwrap();
                        let rustc_sig = tcx.signature_unclosure(
                            base_def.this().rustc_args(s).as_closure().sig(),
                            hir::Safety::Safe,
                        );
                        FullDefKind::Fn(Fn {
                            def_id: def_id.clone(),
                            name: None,
                            param_env: ParamEnv {
                                late_bound: Some(LateBinder {
                                    binder: closure.sig.rebind(()),
                                    def_id: base.clone(),
                                }),
                                ..closure.param_env.clone()
                            },
                            container: None,
                            rustc_sig,
                            sig: closure.sig.clone(),
                        })
                    }
                    DerivedItemKind::VTableMethodShim => {
                        let method = base_def.kind().as_fn().unwrap();
                        let (sig_state, rustc_sig) = method
                            .gen_vtable_sig(s)
                            .expect("a vtable shim requires a vtable-safe method");
                        FullDefKind::Fn(Fn {
                            def_id: def_id.clone(),
                            name: None,
                            param_env: method.param_env.clone(),
                            container: None,
                            rustc_sig,
                            sig: rustc_sig.sinto(&sig_state),
                        })
                    }
                    DerivedItemKind::VTableDropShim => {
                        let trait_ref = base_def.kind().as_trait_impl().unwrap().rustc_trait_ref;
                        let dyn_self = dyn_self_ty(tcx, s.typing_env(), trait_ref)
                            .expect("a vtable drop shim requires a dyn-compatible trait");
                        let drop_method = tcx
                            .require_lang_item(LangItem::Destruct, rustc_span::DUMMY_SP)
                            .sinto(s)
                            .make_derived(DerivedItemKind::DropGlueMethodDef)
                            .full_def(s);
                        let rustc_sig = substitute(
                            tcx,
                            s.typing_env(),
                            Some(tcx.mk_args(&[dyn_self.into()])),
                            drop_method.kind().as_fn().unwrap().rustc_sig,
                        );
                        let sig: PolyFnSig<'tcx> = rustc_sig.sinto(s);
                        FullDefKind::Fn(Fn {
                            def_id: def_id.clone(),
                            name: None,
                            param_env: ParamEnv {
                                late_bound: Some(LateBinder {
                                    binder: sig.rebind(()),
                                    def_id: def_id.clone(),
                                }),
                                ..ParamEnv::empty(s, Some(base_def.this()))
                            },
                            container: None,
                            rustc_sig,
                            sig,
                        })
                    }
                    DerivedItemKind::TraitAliasImpl | DerivedItemKind::MarkerImpl => {
                        let rustc_trait_ref = ty::TraitRef::new_from_args(
                            tcx,
                            base.real_rust_def_id(),
                            this.rustc_args(s),
                        );
                        FullDefKind::TraitImpl(TraitImpl {
                            this: this.clone(),
                            param_env: get_param_env(s, args, this.typing_parent(s)),
                            trait_pred: TraitPredicate {
                                trait_ref: rustc_trait_ref.sinto(s),
                                is_positive: true,
                            },
                            rustc_trait_ref,
                            implied_trait_proofs: solve_item_implied_traits(
                                s,
                                base.clone(),
                                rustc_trait_ref.args,
                            ),
                            items: OnceCell::new(),
                        })
                    }
                    DerivedItemKind::FnImpl(_)
                    | DerivedItemKind::DestructImpl
                    | DerivedItemKind::CoroutineImpl
                    | DerivedItemKind::ShimImpl(_) => {
                        let lang_item = match derived_kind {
                            DerivedItemKind::FnImpl(ClosureKind::FnOnce) => LangItem::FnOnce,
                            DerivedItemKind::FnImpl(ClosureKind::FnMut) => LangItem::FnMut,
                            DerivedItemKind::FnImpl(ClosureKind::Fn) => LangItem::Fn,
                            DerivedItemKind::DestructImpl => LangItem::Destruct,
                            DerivedItemKind::ShimImpl(shim) => shim.lang_item(),
                            DerivedItemKind::CoroutineImpl => {
                                coroutine_lang_items(
                                    base_def.kind().as_coroutine().unwrap().kind(s),
                                )
                                .0
                            }
                            _ => unreachable!(),
                        };
                        let trait_def_id = tcx.require_lang_item(lang_item, rustc_span::DUMMY_SP);
                        let trait_ref = {
                            let mut trait_args = vec![base_def.type_of(s).unwrap()];

                            if let DerivedItemKind::FnImpl(..) = derived_kind {
                                // The `Fn*` traits take the tupled inputs of the callable as parameter.
                                let tupled_inputs = |sig: ty::PolyFnSig<'tcx>, late_bound_scope| {
                                    let sig =
                                        tcx.liberate_late_bound_regions(late_bound_scope, sig);
                                    ty::Ty::new_tup(tcx, sig.inputs())
                                };
                                trait_args.push(match base_def.kind() {
                                    FullDefKind::Closure(c) => c.fn_trait_args[1],
                                    FullDefKind::Fn(Fn { rustc_sig, .. })
                                    | FullDefKind::FnPtr(FnPointer { rustc_sig, .. }) => {
                                        tupled_inputs(
                                            *rustc_sig,
                                            base_def
                                                .param_env()
                                                .unwrap()
                                                .late_bound
                                                .as_ref()
                                                .unwrap()
                                                .def_id
                                                .real_rust_def_id(),
                                        )
                                    }
                                    _ => panic!("{:?} is not callable", base_def.def_id()),
                                });
                            }
                            if let DerivedItemKind::CoroutineImpl = derived_kind
                                && lang_item == LangItem::Coroutine
                            {
                                // `Coroutine` takes the resume type as parameter.
                                trait_args
                                    .push(base_def.kind().as_coroutine().unwrap().resume_ty());
                            }

                            ty::TraitRef::new(tcx, trait_def_id, trait_args)
                        };
                        let mut param_env = base_def.param_env().unwrap().clone();
                        // The impl may have more predicates than its base (e.g. `(_, _): Clone`).
                        if args.is_none() {
                            param_env.predicates = def_id.required_predicates(s).sinto(s);
                        }
                        // The `Fn` impls take the late bound params of their base item. For closures,
                        // these late bound regions aren't recorded in the `ParamEnv` so we add them
                        // ourselves.
                        if let DerivedItemKind::FnImpl(_) = derived_kind
                            && let FullDefKind::Closure(closure) = base_def.kind()
                        {
                            param_env.late_bound = Some(LateBinder {
                                binder: closure.sig.rebind(()),
                                def_id: base.clone(),
                            });
                        }
                        let implied_trait_proofs =
                            solve_item_implied_traits(s, trait_ref.def_id.sinto(s), trait_ref.args);
                        FullDefKind::TraitImpl(TraitImpl {
                            this: this.clone(),
                            param_env,
                            trait_pred: TraitPredicate {
                                trait_ref: trait_ref.sinto(s),
                                is_positive: true,
                            },
                            rustc_trait_ref: trait_ref,
                            implied_trait_proofs,
                            items: OnceCell::new(),
                        })
                    }
                    DerivedItemKind::DropGlueMethodDef => {
                        // Rustc's `Destruct` has no methods; we give it `unsafe fn drop_glue(&mut self)`.
                        let parent = base_def.this();
                        let name = Symbol::intern("drop_glue");
                        let rustc_sig = {
                            let region_kind = ty::BoundRegionKind::Anon;
                            let region = ty::Region::new_bound(
                                tcx,
                                ty::INNERMOST,
                                ty::BoundRegion {
                                    var: ty::BoundVar::from_usize(0),
                                    kind: region_kind,
                                },
                            );
                            let sig = tcx.mk_fn_sig(
                                [ty::Ty::new_mut_ref(
                                    tcx,
                                    region,
                                    parent.rustc_args(s)[0].expect_ty(),
                                )],
                                tcx.types.unit,
                                ty::FnSigKind::dummy().set_safety(rustc_hir::Safety::Unsafe),
                            );
                            ty::Binder::bind_with_vars(
                                sig,
                                tcx.mk_bound_variable_kinds(&[ty::BoundVariableKind::Region(
                                    region_kind,
                                )]),
                            )
                        };
                        let sig: PolyFnSig<'tcx> = rustc_sig.sinto(s);
                        FullDefKind::Fn(Fn {
                            def_id: def_id.clone(),
                            name: Some(name),
                            param_env: ParamEnv {
                                late_bound: Some(LateBinder {
                                    binder: sig.rebind(()),
                                    def_id: def_id.clone(),
                                }),
                                ..get_param_env(s, args, Some(parent.clone()))
                            },
                            container: Some(AssocItemContainer::TraitContainer),
                            rustc_sig,
                            sig,
                        })
                    }
                    DerivedItemKind::BuiltinAssocItemImpl(decl_def_id) => {
                        let parent = base_def.this();
                        let timpl = base_def.kind().as_trait_impl().unwrap();
                        let decl_def = decl_def_id.full_def(s);
                        let container = AssocItemContainer::TraitImplContainer {
                            implemented_trait_item:
                                ItemRef::translate_from_frontend_def_id_maybe_resolve(
                                    s,
                                    decl_def_id.clone(),
                                    timpl.rustc_trait_ref.args,
                                    AssocItemResolution::None,
                                ),
                        };
                        let param_env = ParamEnv::empty(s, Some(parent));
                        match decl_def.kind() {
                            FullDefKind::Fn(method_decl) => {
                                let rustc_sig = substitute(
                                    tcx,
                                    s.typing_env(),
                                    Some(timpl.rustc_trait_ref.args),
                                    method_decl.rustc_sig,
                                );
                                let sig: PolyFnSig<'tcx> = rustc_sig.sinto(s);
                                FullDefKind::Fn(Fn {
                                    def_id: def_id.clone(),
                                    name: method_decl.name,
                                    param_env: ParamEnv {
                                        late_bound: Some(LateBinder {
                                            binder: sig.rebind(()),
                                            def_id: def_id.clone(),
                                        }),
                                        ..param_env
                                    },
                                    container: Some(container),
                                    rustc_sig,
                                    sig,
                                })
                            }
                            FullDefKind::AssocTy(ty_decl) => {
                                let value = ty::Ty::new_projection(
                                    tcx,
                                    ty::IsRigid::No,
                                    decl_def_id.real_rust_def_id(),
                                    timpl.rustc_trait_ref.args,
                                )
                                .sinto(s);
                                let implied_trait_proofs = solve_item_implied_traits(
                                    s,
                                    decl_def_id.clone(),
                                    timpl.rustc_trait_ref.args,
                                );
                                FullDefKind::AssocTy(AssocTy {
                                    def_id: def_id.clone(),
                                    name: ty_decl.name,
                                    param_env,
                                    implied_predicates: GenericPredicates { predicates: vec![] },
                                    container,
                                    kind: AssocTyKind::Virtual {
                                        value,
                                        implied_trait_proofs,
                                    },
                                })
                            }
                            _ => unreachable!("unexpected built-in associated item"),
                        }
                    }
                    DerivedItemKind::VTableImpl => {
                        let timpl = base_def.kind().as_trait_impl().unwrap();
                        let item = timpl
                            .trait_pred()
                            .trait_ref
                            .make_derived(s, DerivedItemKind::VTableDef);
                        FullDefKind::Static(Static {
                            def_id: def_id.clone(),
                            param_env: timpl.param_env().clone(),
                            ty: Ty::new(s, TyKind::Adt(AdtTy { item })),
                        })
                    }
                    DerivedItemKind::VTableDef => FullDefKind::Adt(Adt {
                        param_env: base_def.param_env().unwrap().clone(),
                        rustc_self_ty: None,
                        adt_kind: AdtKind::VTable,
                        variants: Default::default(),
                        repr: rustc_abi::ReprOptions::default().sinto(s),
                    }),
                };
            }
            DefIdBase::Alloc(_) => {
                kind = FullDefKind::Static(Static {
                    def_id: def_id.clone(),
                    param_env: ParamEnv::empty(s, None),
                    ty: def_id
                        .type_of(s)
                        .instantiate_identity()
                        .skip_normalization()
                        .sinto(s),
                });
            }
            DefIdBase::ImplAssocItem(_) => {
                panic!("virtual trait impl associated items do not have `FullDef`s")
            }
        }

        FullDef { this, kind }
    }

    pub fn def_id(&self) -> &DefId {
        &self.this.def_id
    }

    /// Reference to the item itself.
    pub fn this(&self) -> &ItemRef<'tcx> {
        &self.this
    }

    pub fn kind(&self) -> &FullDefKind<'tcx> {
        &self.kind
    }

    /// The span of the definition of this item (e.g. for a function this is its signature).
    pub fn span(&self, s: &impl BaseState<'tcx>) -> Span {
        self.def_id().def_span(s)
    }

    /// The span of the whole definition (including e.g. the function body).
    pub fn source_span(&self, s: &impl BaseState<'tcx>) -> Option<Span> {
        let tcx = s.base().tcx;
        match self.def_id().derived_base().base {
            DefIdBase::Real(def_id) => Some(tcx.source_span(def_id.as_local()?)),
            DefIdBase::Promoted(def_id, promoted) => Some(rustc_const_uneval::promoted_body(
                tcx,
                def_id,
                promoted,
                |body| body.span,
            )),
            _ => None,
        }
    }

    /// The text of the whole definition.
    pub fn source_text(&self, s: &impl BaseState<'tcx>) -> Option<String> {
        let tcx = s.base().tcx;
        self.source_span(s)
            .filter(|source_span| source_span.ctxt().is_root())
            .and_then(|source_span| tcx.sess.source_map().span_to_snippet(source_span).ok())
    }

    /// Attributes on this definition, if applicable.
    pub fn attributes(&self, s: &impl BaseState<'tcx>) -> &'tcx [rustc_attr_ir::Attribute] {
        self.def_id().attrs(s.base().tcx)
    }

    /// Inline attribute for a function or closure. Returns `InlineAttr::None` for other items.
    pub fn inline(&self, s: &impl BaseState<'tcx>) -> InlineAttr {
        if !matches!(
            self.def_id().kind,
            DefKind::Fn(FnKind::TopLevel | FnKind::Assoc) | DefKind::Closure
        ) {
            return InlineAttr::None;
        }
        let def_id = self.def_id().derived_base();
        if let DefIdBase::Real(id) = def_id.base
            && matches!(
                def_id.kind,
                DefKind::Fn(FnKind::TopLevel | FnKind::Assoc) | DefKind::Closure
            )
        {
            s.base().tcx.codegen_fn_attrs(id).inline
        } else {
            InlineAttr::None
        }
    }

    /// Whether this definition is public, for definitions where visibility makes sense.
    pub fn visibility(&self, s: &impl BaseState<'tcx>) -> Option<bool> {
        self.def_id().visibility(s.base().tcx)
    }

    /// The lang item identifier, if this definition is a lang item.
    pub fn lang_item(&self, s: &impl BaseState<'tcx>) -> Option<Symbol> {
        let def_id = self.def_id().derived_base().as_real_def_id()?;
        Some(s.base().tcx.as_lang_item(def_id)?.name())
    }

    /// The diagnostic item identifier, if this definition is a diagnostic item.
    pub fn diagnostic_item(&self, s: &impl BaseState<'tcx>) -> Option<Symbol> {
        let def_id = self.def_id().derived_base().as_real_def_id()?;
        s.base().tcx.get_diagnostic_name(def_id)
    }

    /// The type of this definition.
    pub fn type_of<S: UnderOwnerState<'tcx>>(&self, s: &S) -> Option<ty::Ty<'tcx>> {
        Some(match &self.kind {
            FullDefKind::Adt(adt) => adt.rustc_self_ty?,
            FullDefKind::Closure(closure) => closure.fn_trait_args[0],
            FullDefKind::Coroutine(coroutine) => coroutine.self_ty,
            _ => {
                let def_id = self.def_id().derived_base();
                let args = self.this().rustc_args(s);
                inst_binder(s.base().tcx, s.typing_env(), Some(args), def_id.type_of(s))
            }
        })
    }

    /// Evaluate the value of a `Const` or `Static` item. Returns `None` for other
    /// items, or if the item can't be evaluated (see [`read_const`]).
    pub fn evaluate<S>(&self, s: &S, mode: ReadMode) -> Option<ConstantExpr<'tcx>>
    where
        S: BaseState<'tcx>,
    {
        let def_id = self.def_id();
        let s = &s.with_frontend_owner(def_id);
        let tcx = s.base().tcx;
        let (src, span) = match (self.kind(), &def_id.base) {
            (FullDefKind::Const(_), &DefIdBase::Real(def_id)) => {
                let args = self.this().rustc_args(s);
                (ConstSource::Item { def_id, args }, tcx.def_span(def_id))
            }
            (FullDefKind::Const(_), &DefIdBase::Promoted(def_id, promoted)) => {
                let args = self.this().rustc_args(s);
                let src = ConstSource::Promoted {
                    def_id,
                    args,
                    promoted,
                };
                // The span of the promoted expression.
                let span = self
                    .source_span(s)
                    .map_or_else(|| tcx.def_span(def_id), Into::into);
                (src, span)
            }
            (FullDefKind::Static(_), &DefIdBase::Real(def_id)) => {
                let src = ConstSource::Global(GlobalRef::Static(def_id));
                (src, tcx.def_span(def_id))
            }
            (FullDefKind::Static(_), &DefIdBase::Alloc(alloc_id)) => {
                let src = ConstSource::Global(GlobalRef::Alloc(alloc_id));
                (src, rustc_span::DUMMY_SP)
            }
            _ => return None,
        };
        read_const(s, span, src, mode)
    }

    /// View this definition as an associated item, if it is one.
    pub fn as_associated_item(&self) -> Option<AssocItem<'tcx, '_>> {
        match self.kind() {
            FullDefKind::Fn(f) => f.as_associated_item(),
            FullDefKind::Const(c) => c.as_associated_item(),
            FullDefKind::AssocTy(t) => Some(t.as_associated_item()),
            _ => None,
        }
    }

    /// Returns the generics and predicates for definitions that have those.
    pub fn param_env(&self) -> Option<&ParamEnv<'tcx>> {
        match self.kind() {
            FullDefKind::Adt(d) => Some(d.param_env()),
            FullDefKind::Trait(d) => Some(d.param_env()),
            FullDefKind::TyAlias(d) => Some(d.param_env()),
            FullDefKind::AssocTy(d) => Some(d.param_env()),
            FullDefKind::Fn(d) => Some(d.param_env()),
            FullDefKind::FnPtr(d) => Some(d.param_env()),
            FullDefKind::Closure(d) => Some(d.param_env()),
            FullDefKind::Coroutine(d) => Some(d.param_env()),
            FullDefKind::Const(d) => Some(d.param_env()),
            FullDefKind::Variant(v) => Some(v.param_env()),
            FullDefKind::Field(f) => Some(f.param_env()),
            FullDefKind::Static(d) => Some(d.param_env()),
            FullDefKind::TraitImpl(d) => Some(d.param_env()),
            FullDefKind::InherentImpl(d) => Some(d.param_env()),
            _ => None,
        }
    }

    /// Whether the item has any generics at all (including parent generics).
    pub fn has_any_generics(&self) -> bool {
        match self.param_env() {
            Some(p) => p.generics.parent_count != 0 || self.has_own_generics(),
            None => false,
        }
    }

    /// Whether the item has any generics of its own (ignoring parent generics).
    pub fn has_own_generics(&self) -> bool {
        match self.param_env() {
            Some(p) => !p.generics.params.is_empty(),
            None => false,
        }
    }

    /// Whether the item has any generics or predicates of its own (ignoring parent
    /// generics/predicates).
    pub fn has_own_generics_or_predicates(&self) -> bool {
        match self.param_env() {
            Some(p) => {
                let has_predicates =
                    if matches!(self.kind(), FullDefKind::Fn(_) | FullDefKind::Const(_))
                        && self.as_associated_item().is_some()
                    {
                        // Assoc fns and consts have a special `Self: Trait` predicate inserted, which
                        // we don't want to consider as an "own predicate".
                        p.predicates.predicates.len() > 1
                    } else {
                        !p.predicates.predicates.is_empty()
                    };
                self.has_own_generics() || has_predicates
            }
            None => false,
        }
    }

    /// Lists the children of this item that can be named, in the way of normal rust paths. For
    /// types, this includes inherent items.
    pub fn nameable_children(&self, s: &impl BaseState<'tcx>) -> Vec<(Symbol, DefId)> {
        let mut children = match self.kind() {
            // Extern blocks don't introduce a namespace: their items are named in the enclosing
            // module, not relative to the block.
            FullDefKind::Mod(_) if matches!(self.def_id().kind, DefKind::Mod { _extern: true }) => {
                vec![]
            }
            FullDefKind::Mod(m) => m
                .items(s)
                .iter()
                .filter_map(|(opt_ident, def_id)| Some((opt_ident.as_ref()?.0, def_id.clone())))
                .collect(),
            FullDefKind::Adt(adt) if matches!(adt.adt_kind(), AdtKind::Enum) => adt
                .variants()
                .iter()
                .map(|variant_item| {
                    let variant = &variant_item.def_id;
                    let name = s.base().tcx.item_name(variant.real_rust_def_id()).sinto(s);
                    (name, variant.clone())
                })
                .collect(),
            FullDefKind::InherentImpl(i) => i
                .items(s)
                .iter()
                .filter_map(|item_id| {
                    let def = item_id.full_def(s);
                    Some((def.as_associated_item().unwrap().name()?, item_id.clone()))
                })
                .collect(),
            FullDefKind::Trait(t) => t
                .items(s)
                .iter()
                .filter_map(|item_id| {
                    let def = item_id.full_def(s);
                    Some((def.as_associated_item().unwrap().name()?, item_id.clone()))
                })
                .collect(),
            FullDefKind::TraitImpl(timpl) => timpl
                .items(s)
                .iter()
                .filter_map(|item| Some((item.name(s)?, item.def_id()?.clone())))
                .collect(),
            _ => vec![],
        };
        // Add inherent impl items if any.
        if let Some(rust_def_id) = self.def_id().as_real_def_id() {
            let tcx = s.base().tcx;
            for impl_def_id in tcx.inherent_impls(rust_def_id) {
                children.extend(
                    tcx.associated_items(*impl_def_id)
                        .in_definition_order()
                        .filter_map(|assoc| Some((assoc.opt_name()?, assoc.def_id).sinto(s))),
                );
            }
        }
        children
    }
}

/// Imbues [`rustc_hir::def::DefKind`] with a lot of extra information.
#[derive(Debug, Clone, EnumAsInner)]
#[allow(clippy::large_enum_variant)]
pub enum FullDefKind<'tcx> {
    // Types
    /// ADts (`Struct`, `Enum` and `Union` map to this variant).
    Adt(Adt<'tcx>),
    /// Type alias: `type Foo = Bar;`
    TyAlias(TyAlias<'tcx>),
    /// Type from an `extern` block.
    ForeignTy,
    /// Associated type: `trait MyTrait { type Assoc; }`
    AssocTy(AssocTy<'tcx>),
    /// Opaque type, aka `impl Trait`.
    OpaqueTy,

    /// A trait or trait alias, e.g. `trait Clone { ... }` or `trait IntIterator = Iterator<Item =
    /// i32>;`.
    Trait(Trait<'tcx>),
    /// A trait implementation, e.g. `impl<T> SomeTrait for Option<T> { ... }`.
    TraitImpl(TraitImpl<'tcx>),
    /// An inherent implementation block, e.g. `impl MyStruct { ... }`.
    InherentImpl(InherentImpl<'tcx>),

    // Functions
    /// A standalone or associated function: `fn foo() {}` or `impl MyStruct { fn associated() {}
    /// }` or `trait Foo { fn associated() {} }`
    Fn(Fn<'tcx>),
    /// Synthetic item representing a particular shape of function pointer types.
    /// E.g. `for<'a> fn(&'a u32) -> Adt<'a, u32>` is considered to be an instantiation of the fake
    /// item `for<'a> fn(&'a A) -> Adt<'a, B>` with `A=B=u32`. Note how the item can therefore
    /// have trait clauses if some Adt does.
    FnPtr(FnPointer<'tcx>),
    /// A closure or coroutine-closure.
    Closure(Closure<'tcx>),
    /// A coroutine, i.e. the state machine behind a `#[coroutine]` closure, an `async` block or a
    /// `gen` block.
    Coroutine(Coroutine<'tcx>),

    /// A constant or associated constant e.g. `const FOO: u32 = 42;`, `trait Trait { const FOO:
    /// u32; }`, `const { 42 }`.
    Const(Const<'tcx>),
    /// A `static` e.g. `static FOO: u32 = 42;`
    Static(Static<'tcx>),

    // Crates and modules
    ExternCrate,
    Use,
    /// A module or an `extern` block.
    Mod(Mod),

    /// A type, constant, or lifetime parameter.
    Param(ParamKind),

    // ADT parts
    /// An enum variant, or the single variant of a struct or union.
    Variant(Variant<'tcx>),
    /// A field in a struct, enum or union. e.g.
    /// - `bar` in `struct Foo { bar: u8 }`
    /// - `Foo::Bar::0` in `enum Foo { Bar(u8) }`
    Field(Field<'tcx>),

    // Others
    /// Macros
    Macro,
    /// A use of `global_asm!`.
    GlobalAsm,
    /// A synthetic coroutine body created by the lowering of a coroutine-closure, such as an async
    /// closure.
    SyntheticCoroutineBody,
}

/// Construct the `FullDefKind` for this item.
///
/// If `args` is `Some`, instantiate the whole definition with these generics; otherwise keep the
/// polymorphic definition.
// Note: this is tricky to get right, we have to make sure to instantiate every single field that
// may contain a type/const/trait reference.
fn translate_full_def_kind<'tcx, S>(
    s: &S,
    this: &ItemRef<'tcx>,
    args: Option<ty::GenericArgs<'tcx>>,
    param_env: ParamEnv<'tcx>,
) -> FullDefKind<'tcx>
where
    S: BaseState<'tcx>,
{
    let frontend_def_id = &this.def_id;
    let s = &s.with_frontend_owner(frontend_def_id);
    let def_id = frontend_def_id.real_rust_def_id();
    let tcx = s.base().tcx;

    let args_or_default = this.rustc_args(s);
    let type_of_self = || {
        let args = args_or_default;
        inst_binder(tcx, s.typing_env(), Some(args), frontend_def_id.type_of(s))
    };
    match frontend_def_id.kind {
        DefKind::Adt(adt_kind @ (AdtKind::Struct | AdtKind::Union | AdtKind::Enum)) => {
            let def = tcx.adt_def(def_id);
            let variants = if def.is_enum() {
                def.variants()
                    .iter()
                    .map(|variant| this.with_def_id(s, &variant.def_id.sinto(s)))
                    .collect()
            } else {
                let single_variant = this.make_derived(s, DerivedItemKind::SingleVariant);
                [single_variant].into_iter().collect()
            };

            FullDefKind::Adt(Adt {
                rustc_self_ty: Some(type_of_self()),
                param_env,
                adt_kind,
                variants,
                repr: def.repr().sinto(s),
            })
        }
        DefKind::Ty(TyDefKind::Alias) => FullDefKind::TyAlias(TyAlias {
            param_env,
            ty: type_of_self().sinto(s),
        }),
        DefKind::Ty(TyDefKind::Foreign) => FullDefKind::ForeignTy,
        DefKind::Ty(TyDefKind::Assoc) => {
            let assoc_item = tcx.associated_item(def_id);
            let mut name = assoc_item.opt_name();
            if name.is_none()
                && let ty::AssocKind::Type { data } = assoc_item.kind
                && let ty::AssocTypeData::Rpitit(rpitit) = data
            {
                // Rustc represents return-position `impl Trait` in a trait method as an unnamed
                // associated type. We name it after the method: `fn foo() -> impl Bar` gets the
                // associated type name `foo_ty`. This name need not be unique, e.g. `fn foo() ->
                // (impl Bar, impl Bar)`.
                let (ty::ImplTraitInTraitData::Trait { fn_def_id, .. }
                | ty::ImplTraitInTraitData::Impl { fn_def_id, .. }) = rpitit;
                let fn_name = tcx.item_name(fn_def_id);
                name = Some(Symbol::intern(&format!("{fn_name}_ty")))
            };
            FullDefKind::AssocTy(AssocTy {
                def_id: frontend_def_id.clone(),
                name,
                param_env,
                implied_predicates: get_implied_predicates(s, args),
                container: AssocItemContainer::sfrom_instantiated(s, &assoc_item, args),
                kind: AssocTyKind::Normal { args },
            })
        }
        DefKind::Ty(TyDefKind::Opaque) => FullDefKind::OpaqueTy,
        DefKind::Trait => FullDefKind::Trait(Trait {
            def_id: frontend_def_id.clone(),
            args,
            param_env,
            implied_predicates: get_implied_predicates(s, args),
            items: OnceCell::new(),
        }),
        DefKind::InherentImpl => FullDefKind::InherentImpl(InherentImpl {
            def_id: frontend_def_id.clone(),
            args,
            param_env,
            items: OnceCell::new(),
        }),
        DefKind::TraitImpl => {
            let trait_ref = tcx.impl_trait_ref(def_id);
            let trait_ref = inst_binder(tcx, s.typing_env(), args, trait_ref);
            let polarity = tcx.impl_polarity(def_id);
            let trait_pred = TraitPredicate {
                trait_ref: trait_ref.sinto(s),
                is_positive: matches!(polarity, ty::ImplPolarity::Positive),
            };
            // Trait proofs required by the trait.
            let required_trait_proofs =
                solve_item_implied_traits(s, trait_ref.def_id.sinto(s), trait_ref.args);
            FullDefKind::TraitImpl(TraitImpl {
                this: this.clone(),
                param_env,
                trait_pred,
                rustc_trait_ref: trait_ref,
                implied_trait_proofs: required_trait_proofs,
                items: OnceCell::new(),
            })
        }
        DefKind::Fn(kind) => {
            let (rustc_sig, container) = if kind == FnKind::Assoc {
                let item = tcx.associated_item(def_id);
                (
                    get_method_sig(tcx, s.typing_env(), def_id, args),
                    Some(AssocItemContainer::sfrom_instantiated(s, &item, args)),
                )
            } else {
                (
                    inst_binder(tcx, s.typing_env(), args, tcx.fn_sig(def_id)),
                    None,
                )
            };
            let sig: PolyFnSig<'tcx> = rustc_sig.sinto(s);
            FullDefKind::Fn(Fn {
                def_id: frontend_def_id.clone(),
                name: tcx.opt_item_name(def_id),
                param_env: ParamEnv {
                    late_bound: Some(LateBinder {
                        binder: sig.rebind(()),
                        def_id: frontend_def_id.clone(),
                    }),
                    ..param_env
                },
                container,
                rustc_sig,
                sig,
            })
        }
        DefKind::Closure if tcx.coroutine_kind(def_id).is_some() => {
            let coroutine = args_or_default.as_coroutine();
            FullDefKind::Coroutine(Coroutine {
                self_ty: ty::Ty::new_coroutine(tcx, def_id, args_or_default),
                param_env,
                upvar_tys: coroutine.upvar_tys().sinto(s),
            })
        }
        DefKind::Closure => {
            let closure_ty = ty::Ty::new_closure(tcx, def_id, args_or_default);
            let closure = args_or_default.as_closure();

            let raw_sig = closure.sig();
            let sig = tcx.signature_unclosure(raw_sig, hir::Safety::Safe);
            let input_ty = tcx.liberate_late_bound_regions(def_id, raw_sig).inputs()[0];
            let frontend_sig: PolyFnSig<'tcx> = sig.sinto(s);
            FullDefKind::Closure(Closure {
                param_env,
                sig: frontend_sig,
                tupled_inputs: ty::Ty::new_tup(tcx, sig.skip_binder().inputs()),
                fn_trait_args: [closure_ty, input_ty],
                upvar_tys: closure.upvar_tys().sinto(s),
            })
        }
        DefKind::Const(kind) => {
            let container = if kind == ConstKind::Assoc {
                Some(AssocItemContainer::sfrom_instantiated(
                    s,
                    &tcx.associated_item(def_id),
                    args,
                ))
            } else {
                None
            };
            FullDefKind::Const(Const {
                def_id: frontend_def_id.clone(),
                name: tcx.opt_item_name(def_id),
                param_env,
                container,
                ty: type_of_self().sinto(s),
            })
        }
        DefKind::Static { .. } => FullDefKind::Static(Static {
            def_id: frontend_def_id.clone(),
            param_env,
            ty: type_of_self().sinto(s),
        }),
        DefKind::ExternCrate => FullDefKind::ExternCrate,
        DefKind::Use => FullDefKind::Use,
        DefKind::Mod { .. } => FullDefKind::Mod(Mod {
            def_id: frontend_def_id.clone(),
            items: OnceCell::new(),
        }),
        DefKind::Param(kind) => FullDefKind::Param(kind),
        DefKind::AdtVariant => {
            let adt = tcx.adt_def(tcx.parent(def_id));
            let variant_idx = adt.variant_index_with_id(def_id);
            let variant = adt.variant(variant_idx);
            FullDefKind::Variant(Variant {
                def_id: frontend_def_id.clone(),
                param_env,
                variant_idx,
                fields: variant
                    .fields
                    .iter()
                    .map(|f| this.with_def_id(s, &f.did.sinto(s)))
                    .collect(),
            })
        }
        DefKind::AdtField => FullDefKind::Field(Field {
            def_id: frontend_def_id.clone(),
            param_env,
            ty: type_of_self().sinto(s),
        }),
        DefKind::Macro => FullDefKind::Macro,
        DefKind::GlobalAsm => FullDefKind::GlobalAsm,
        DefKind::SyntheticCoroutineBody => FullDefKind::SyntheticCoroutineBody,
        DefKind::Adt(
            AdtKind::Array | AdtKind::Slice | AdtKind::Tuple | AdtKind::Str | AdtKind::VTable,
        )
        | DefKind::Ty(TyDefKind::FnPtr) => {
            unreachable!("synthetic definitions are translated separately")
        }
    }
}

/// The combination of type generics and related predicates.
///
/// The frontend serves as a bridge between rustc's handling of generics and a more consistent scheme.
/// `ParamEnv` lists all the kinds of variables that may be mentioned in this item's scope: its
/// normal generics, its late bound lifetimes if any, and extra lifetimes that come from the fact
/// that we partially instantiate some definitions to hide type parameters that rustc only uses for
/// inference (namely, closures and inline consts get special inference-only parameters; we retain
/// their inferred value, and the lifetimes mentioned therein become the `extra_early_regions`
/// parameters).
#[derive(Debug, Clone)]
pub struct ParamEnv<'tcx> {
    /// "True" generic parameters of the item, matching what rustc uses i.e. `TyCtxt::generics_of`.
    ///
    /// This does not include parameters of its parent; any `GenericArgs` for this item will start
    /// with a prefix that apply to the parents, and a suffix that corresponds to this `TyGenerics`
    /// list.
    pub generics: TyGenerics<'tcx>,
    /// The item's late-bound parameters: when the item denotes a `for<'a> fn(...)` higher-ranked
    /// function, these are the parameters bound in that higher-ranked binder. They however can
    /// show up outside the signature, namely inside the function body as well as nested items like
    /// closures and inline consts.
    ///
    /// See those blog posts for more explanations early vs late params:
    /// - https://smallcultfollowing.com/babysteps/blog/2013/10/29/intermingled-parameter-lists/
    /// - https://smallcultfollowing.com/babysteps/blog/2013/11/04/intermingled-parameter-lists/
    pub late_bound: Option<LateBinder<()>>,
    /// Extra early regions that we add to replace regions that rustc normally erases. We represent
    /// them with placeholders so the types that mention them can still flow through rustc APIs.
    pub extra_early_regions: Vec<PlaceholderRegion<'tcx>>,
    /// Required predicates for the item (see `traits::utils::required_predicates`).
    pub predicates: GenericPredicates<'tcx>,
    /// A reference to the parent of this item, with appropriate args.
    pub parent: Option<ItemRef<'tcx>>,
    /// Like `parent`, but also includes enclosing closures and inline consts, which don't count
    /// for rustc's argument lists but do count for e.g. late bound variables. See also
    /// [`ItemRef::soft_typing_parent`].
    pub soft_parent: Option<ItemRef<'tcx>>,
}

impl<'tcx> ParamEnv<'tcx> {
    pub fn for_each_generics(
        &self,
        s: &impl BaseState<'tcx>,
        f: &mut impl FnMut(&GenericParamDef),
    ) {
        if let Some(parent) = &self.parent {
            let def = parent.def_id.full_def(s);
            def.param_env().unwrap().for_each_generics(s, f);
        }
        for param in &self.generics.params {
            f(param)
        }
    }

    pub fn empty(s: &impl BaseState<'tcx>, parent: Option<&ItemRef<'tcx>>) -> ParamEnv<'tcx> {
        ParamEnv {
            generics: TyGenerics {
                parent: parent.map(|p| p.def_id.clone()),
                parent_count: parent
                    .map(|parent| parent.def_id.generics_of(s).count())
                    .unwrap_or(0),
                params: vec![],
            },
            predicates: GenericPredicates { predicates: vec![] },
            late_bound: None,
            extra_early_regions: vec![],
            parent: parent.cloned(),
            soft_parent: parent.cloned(),
        }
    }
}

/// ADts (`Struct`, `Enum` and `Union` map to this).
#[derive(Debug, Clone)]
pub struct Adt<'tcx> {
    /// The (instantiated) rustc type if any (`None` for vtables).
    rustc_self_ty: Option<ty::Ty<'tcx>>,
    param_env: ParamEnv<'tcx>,
    adt_kind: AdtKind,
    variants: IndexVec<VariantIdx, ItemRef<'tcx>>,
    repr: ReprOptions<'tcx>,
}

impl<'tcx> Adt<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    pub fn adt_kind(&self) -> AdtKind {
        self.adt_kind
    }
    /// The variants, in definition order.
    pub fn variants(&self) -> &IndexVec<VariantIdx, ItemRef<'tcx>> {
        &self.variants
    }
    pub fn repr(&self) -> &ReprOptions<'tcx> {
        &self.repr
    }
}

/// An item which is known to be an associated item.
#[derive(Debug, Clone, Copy)]
pub enum AssocItem<'tcx, 'a> {
    Fn(&'a Fn<'tcx>),
    Const(&'a Const<'tcx>),
    Ty(&'a AssocTy<'tcx>),
}

impl<'tcx, 'a> AssocItem<'tcx, 'a> {
    pub fn def_id(&self) -> &'a DefId {
        match *self {
            Self::Fn(f) => &f.def_id,
            Self::Const(c) => &c.def_id,
            Self::Ty(t) => &t.def_id,
        }
    }

    pub fn name(&self) -> Option<Symbol> {
        match *self {
            Self::Fn(f) => f.name(),
            Self::Const(c) => c.name(),
            Self::Ty(t) => t.name(),
        }
    }

    pub fn param_env(&self) -> &'a ParamEnv<'tcx> {
        match *self {
            Self::Fn(f) => f.param_env(),
            Self::Const(c) => c.param_env(),
            Self::Ty(t) => t.param_env(),
        }
    }

    pub fn container(&self) -> &'a AssocItemContainer<'tcx> {
        match *self {
            Self::Fn(f) => f.container.as_ref().unwrap(),
            Self::Const(c) => c.container.as_ref().unwrap(),
            Self::Ty(t) => &t.container,
        }
    }

    /// Whether this is a trait declaration item with a default value.
    pub fn has_default(&self, s: &impl BaseState<'tcx>) -> bool {
        if matches!(self.container(), AssocItemContainer::TraitContainer)
            && let Some(def_id) = self.def_id().as_real_def_id()
        {
            s.tcx().defaultness(def_id).has_value()
        } else {
            false
        }
    }

    /// The trait this item belongs to or implements. `None` for inherent items.
    pub fn trait_ref(&self, s: &impl BaseState<'tcx>) -> Option<TraitRef<'tcx>> {
        match self.container() {
            AssocItemContainer::TraitContainer => self.param_env().parent.clone(),
            AssocItemContainer::TraitImplContainer {
                implemented_trait_item,
            } => {
                let s = &s.with_frontend_owner(self.def_id());
                implemented_trait_item.typing_parent(s)
            }
            AssocItemContainer::InherentImplContainer => None,
        }
    }

    /// The trait item this item declares or implements. `None` for inherent items.
    pub fn implemented_trait_item_id(&self) -> Option<&'a DefId> {
        match self.container() {
            AssocItemContainer::TraitContainer => Some(self.def_id()),
            AssocItemContainer::TraitImplContainer {
                implemented_trait_item,
            } => Some(&implemented_trait_item.def_id),
            AssocItemContainer::InherentImplContainer => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AssocItemContainer<'tcx> {
    TraitContainer,
    TraitImplContainer {
        /// The associated item (in the trait declaration) that is being implemented.
        implemented_trait_item: ItemRef<'tcx>,
    },
    InherentImplContainer,
}

impl<'tcx> AssocItemContainer<'tcx> {
    /// Translate the container of an associated item, and optionally instantiate it with the
    /// provided arguments.
    pub fn sfrom_instantiated<S: BaseState<'tcx>>(
        s: &S,
        item: &ty::AssocItem,
        item_args: Option<ty::GenericArgs<'tcx>>,
    ) -> Self {
        let tcx = s.base().tcx;
        match item.container {
            ty::AssocContainer::Trait => AssocItemContainer::TraitContainer,
            ty::AssocContainer::TraitImpl(implemented_item_id) => {
                let item_def_id = item.def_id.sinto(s);
                // We want to solve traits in the context of this item.
                let s = &s.with_frontend_owner(&item_def_id);
                let item_args = item_args.unwrap_or_else(|| item_def_id.identity_args(s));
                let container_id = item.container_id(tcx);
                let container_args = item_args.truncate_to(tcx, tcx.generics_of(container_id));
                let implemented_item_id = implemented_item_id.unwrap();
                let implemented_trait_ref = tcx
                    .impl_trait_ref(container_id)
                    .instantiate(tcx, container_args);
                let implemented_trait_ref = normalize(tcx, s.typing_env(), implemented_trait_ref);
                let implemented_trait_item = {
                    let implemented_item_id = implemented_item_id.sinto(s);
                    let generics =
                        item_args.rebase_onto(tcx, container_id, implemented_trait_ref.args);
                    // Don't resolve, otherwise we'll always get the impl item id back.
                    ItemRef::translate_from_frontend_def_id_maybe_resolve(
                        s,
                        implemented_item_id,
                        generics,
                        AssocItemResolution::None,
                    )
                };
                AssocItemContainer::TraitImplContainer {
                    implemented_trait_item,
                }
            }
            ty::AssocContainer::InherentImpl => AssocItemContainer::InherentImplContainer,
        }
    }
}

/// Type alias: `type Foo = Bar;`
#[derive(Debug, Clone)]
pub struct TyAlias<'tcx> {
    param_env: ParamEnv<'tcx>,
    ty: Ty<'tcx>,
}

impl<'tcx> TyAlias<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    pub fn ty(&self) -> &Ty<'tcx> {
        &self.ty
    }
}

/// Associated type: `trait MyTrait { type Assoc; }`
#[derive(Debug, Clone)]
pub struct AssocTy<'tcx> {
    def_id: DefId,
    name: Option<Symbol>,
    param_env: ParamEnv<'tcx>,
    implied_predicates: GenericPredicates<'tcx>,
    container: AssocItemContainer<'tcx>,
    kind: AssocTyKind<'tcx>,
}

#[derive(Debug, Clone)]
pub enum AssocTyKind<'tcx> {
    Normal {
        args: Option<ty::GenericArgs<'tcx>>,
    },
    Virtual {
        value: Ty<'tcx>,
        implied_trait_proofs: Vec<TraitProof<'tcx>>,
    },
}

impl<'tcx> AssocTy<'tcx> {
    /// The name of this associated type. For RPITITs we generate a name of the form
    /// `{method_name}_ty`. This name need not be unique, e.g. `fn foo() -> (impl Bar, impl Bar)`.
    pub fn name(&self) -> Option<Symbol> {
        self.name
    }
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    pub fn implied_predicates(&self) -> &GenericPredicates<'tcx> {
        &self.implied_predicates
    }
    pub fn as_associated_item(&self) -> AssocItem<'tcx, '_> {
        AssocItem::Ty(self)
    }
    /// The value for this associated type, along with proofs of the required predicates. If
    /// we're in a trait decl, this has a value iff the type has a default; if we're in a trait
    /// impl, this has a value iff the impl provides its own value for it.
    pub fn value(&self, s: &impl BaseState<'tcx>) -> Option<(Ty<'tcx>, Vec<TraitProof<'tcx>>)> {
        let args = match &self.kind {
            AssocTyKind::Normal { args } => *args,
            AssocTyKind::Virtual {
                value,
                implied_trait_proofs,
            } => return Some((value.clone(), implied_trait_proofs.clone())),
        };
        let s = &s.with_frontend_owner(&self.def_id);
        let tcx = s.base().tcx;
        let def_id = self.def_id.real_rust_def_id();
        if tcx.defaultness(def_id).has_value() {
            let ty = inst_binder(tcx, s.typing_env(), args, self.def_id.type_of(s));
            let args = args.unwrap_or_else(|| self.def_id.identity_args(s));
            let trait_proofs = solve_item_implied_traits(s, def_id.sinto(s), args);
            Some((ty.sinto(s), trait_proofs))
        } else {
            None
        }
    }
}

#[derive(Debug, Clone)]
pub struct Trait<'tcx> {
    def_id: DefId,
    args: Option<ty::GenericArgs<'tcx>>,
    param_env: ParamEnv<'tcx>,
    implied_predicates: GenericPredicates<'tcx>,
    /// Computed on demand, see [`Trait::items`].
    items: OnceCell<Vec<DefId>>,
}

impl<'tcx> Trait<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    pub fn implied_predicates(&self) -> &GenericPredicates<'tcx> {
        &self.implied_predicates
    }
    /// The special `Self: Trait` clause.
    pub fn self_predicate(&self, s: &impl BaseState<'tcx>) -> TraitPredicate<'tcx> {
        let s = &s.with_frontend_owner(&self.def_id);
        get_self_predicate(s, self.args)
    }
    /// Associated items, in definition order. Empty for trait aliases.
    pub fn items(&self, s: &impl BaseState<'tcx>) -> &[DefId] {
        if self.is_alias(s) {
            return &[];
        }
        self.items
            .get_or_init(|| assoc_items_of(&s.with_frontend_owner(&self.def_id)))
    }
    /// `dyn Trait<Args.., Ty = <Self as Trait>::Ty..>` for this trait. This is `Some` iff this
    /// trait is dyn-compatible.
    pub fn dyn_self(&self, s: &impl BaseState<'tcx>) -> Option<Ty<'tcx>> {
        let s = &s.with_frontend_owner(&self.def_id);
        get_trait_decl_dyn_self_ty(s, self.args).sinto(s)
    }
    /// Whether this is a trait alias.
    pub fn is_alias(&self, s: &impl BaseState<'tcx>) -> bool {
        matches!(
            s.base().tcx.def_kind(self.def_id.real_rust_def_id()),
            rustc_hir::def::DefKind::TraitAlias
        )
    }
    /// Whether this is an `unsafe trait`, i.e. implementing it requires `unsafe impl`.
    pub fn is_unsafe(&self, s: &impl BaseState<'tcx>) -> bool {
        !self.is_alias(s) && s.base().tcx.trait_is_unsafe(self.def_id.real_rust_def_id())
    }
    /// Whether this is an auto trait.
    pub fn is_auto(&self, s: &impl BaseState<'tcx>) -> bool {
        !self.is_alias(s) && s.base().tcx.trait_is_auto(self.def_id.real_rust_def_id())
    }
    /// The module to which impls of this trait are restricted, if any (as in `impl(crate) trait
    /// Trait { ... }`).
    pub fn impl_restriction(&self, s: &impl BaseState<'tcx>) -> Option<DefId> {
        if self.is_alias(s) {
            return None;
        }
        let tcx = s.base().tcx;
        let def_id = self.def_id.real_rust_def_id();
        match tcx.trait_def(def_id).impl_restriction {
            ty::RestrictionKind::Unrestricted => None,
            ty::RestrictionKind::Restricted(mod_id, _) => Some(mod_id.sinto(s)),
        }
    }
}

#[derive(Debug, Clone)]
pub struct TraitImpl<'tcx> {
    this: ItemRef<'tcx>,
    param_env: ParamEnv<'tcx>,
    /// The trait that is implemented by this impl block.
    trait_pred: TraitPredicate<'tcx>,
    rustc_trait_ref: ty::TraitRef<'tcx>,
    /// The trait proofs required to satisfy the predicates on the trait declaration. E.g.:
    /// ```ignore
    /// trait Foo: Bar {}
    /// impl Foo for () {} // would supply a proof for `Self: Bar`.
    /// ```
    implied_trait_proofs: Vec<TraitProof<'tcx>>,
    /// Computed on demand, see [`TraitImpl::items`].
    items: OnceCell<Vec<ImplAssocItem<'tcx>>>,
}

/// An associated item in a trait impl. This can be an item provided by the trait impl, or an item
/// that reuses the trait decl default value.
#[derive(Debug, Clone)]
pub struct ImplAssocItem<'tcx> {
    /// The definition of the item from the trait declaration. This is an `AssocTy`, `Fn` or
    /// `Const`.
    pub decl_def_id: DefId,
    /// The value of the implemented item, if any.
    pub value: Option<TraitItemBinder<'tcx, ImplAssocItemValue<'tcx>>>,
}

/// The binding context to use when translating a trait impl associated item.
#[derive(Debug, Clone)]
pub struct TraitItemBinder<'tcx, T> {
    pub def_id: DefId,
    /// Parameters bound by the item.
    pub param_env: ParamEnv<'tcx>,
    pub skip_binder: T,
}

/// The item is provided by the trait impl.
#[derive(Debug, Clone)]
pub struct ImplAssocItemValue<'tcx> {
    /// The definition of the item in the trait impl. This is an `AssocTy`, `Fn` or
    /// `Const`.
    pub item: ItemRef<'tcx>,
    /// Value of the associated type, if carried directly. `None` for methods and consts.
    pub assoc_ty_value: Option<Ty<'tcx>>,
    /// Trait proofs for the implied associated type bounds. E.g.:
    /// ```ignore
    /// trait Foo {
    ///     type Type<T>: Clone,
    /// }
    /// impl Foo for () {
    ///     type Type<T>: Arc<T>; // would supply a proof for `Arc<T>: Clone`.
    /// }
    /// ```
    /// Empty for methods and consts.
    pub implied_trait_proofs: Vec<TraitProof<'tcx>>,
}

impl<'tcx> TraitImpl<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }

    /// The trait that is implemented by this impl block.
    pub fn trait_pred(&self) -> &TraitPredicate<'tcx> {
        &self.trait_pred
    }

    /// Whether this is an `unsafe impl`.
    pub fn is_unsafe(&self, s: &impl BaseState<'tcx>) -> bool {
        let tcx = s.base().tcx;
        match &self.this.def_id.base {
            DefIdBase::Real(def_id) => tcx.impl_trait_header(*def_id).safety.is_unsafe(),
            DefIdBase::DerivedItem(base, DerivedItemKind::MarkerImpl) => {
                tcx.trait_is_unsafe(base.real_rust_def_id())
            }
            DefIdBase::DerivedItem(..) => false,
            _ => unreachable!(),
        }
    }

    /// `dyn Trait<Args.., Ty = <Self as Trait>::Ty..>` for the implemented trait. Is `None` if the
    /// trait is not dyn-compatible or, for virtual impls, if we failed to re-prove the predicate
    /// in the current environment (builtin impls can be finicky).
    // FIXME: understand this None case better
    pub fn dyn_self(&self, s: &impl BaseState<'tcx>) -> Option<Ty<'tcx>> {
        let s = &s.with_frontend_owner(&self.this.def_id);
        // The environment may lack the predicates needed to prove the trait holds; translating the
        // `dyn Trait` type would then report errors, so we check first.
        // Marker impls are given no predicates, so `solve_trait` always fails on them; but
        // `dyn Marker` is always ok, so we skip the check for them.
        if let Some(kind) = self.this.def_id.as_derived()
            && *kind != DerivedItemKind::MarkerImpl
            && solve_trait(s, ty::Binder::dummy(self.rustc_trait_ref))
                .kind
                .is_error()
        {
            return None;
        }
        dyn_self_ty(s.base().tcx, s.typing_env(), self.rustc_trait_ref).sinto(s)
    }
    /// The trait proofs required to satisfy the predicates on the trait declaration. E.g.:
    /// ```ignore
    /// trait Foo: Bar {}
    /// impl Foo for () {} // would supply a proof for `Self: Bar`.
    /// ```
    pub fn implied_trait_proofs(&self) -> &[TraitProof<'tcx>] {
        &self.implied_trait_proofs
    }
    /// Associated items, in the order of the trait declaration. Includes defaulted items.
    pub fn items(&self, s: &impl BaseState<'tcx>) -> &[ImplAssocItem<'tcx>] {
        self.items.get_or_init(|| self.compute_items(s))
    }

    fn compute_items(&self, s: &impl BaseState<'tcx>) -> Vec<ImplAssocItem<'tcx>> {
        use rustc_trait_elaboration::ItemId;
        let this = &self.this;
        let s = &s.with_frontend_owner(&this.def_id);
        let tcx = s.base().tcx;
        let trait_ref = self.rustc_trait_ref;
        let args = this.rustc_args(s);

        let trait_def = self.trait_pred.trait_ref.def_id.full_def(s);
        let items = trait_def.kind().as_trait().unwrap().items(s);
        items
            .iter()
            .map(|decl_def_id| {
                let decl_def_id = decl_def_id.clone();
                let assoc_item =
                    decl_def_id.find_in_impl(&s.base_state(), s.typing_env(), &this.def_id, args);
                let value = assoc_item.map(|(impl_assoc_def_id, impl_args, _)| {
                    let virtual_item = VirtualImplAssocItem::new(
                        this.def_id.clone(),
                        decl_def_id.clone(),
                        impl_assoc_def_id.clone(),
                    );
                    let virtual_item_def_id = DefId::make_assoc_item_impl(s, virtual_item.clone());
                    let s = &s.with_frontend_owner(&virtual_item_def_id);
                    let item_decl_args = virtual_item.args_for_item_decl(s, trait_ref.args);
                    let item_impl_args = virtual_item.args_for_item_impl(s, impl_args);
                    let assoc_ty_value = matches!(decl_def_id.kind, DefKind::Ty(TyDefKind::Assoc))
                        .then(|| {
                            inst_binder(
                                tcx,
                                s.typing_env(),
                                Some(item_impl_args),
                                impl_assoc_def_id.type_of(s),
                            )
                            .sinto(s)
                        });
                    let required_trait_proofs =
                        solve_item_implied_traits(s, decl_def_id.clone(), item_decl_args);
                    let param_env = {
                        // Pass `None` to get the generics, but add the known parent.
                        // FIXME: maybe a custom enum instead of `Option<Args>`.
                        let mut param_env = get_param_env(s, None, Some(this.clone()));
                        param_env.generics.parent = Some(this.def_id.clone());
                        param_env.late_bound =
                            late_bound_for_def(s, &impl_assoc_def_id, Some(item_impl_args));
                        param_env
                    };
                    let item = ItemRef::translate_from_frontend_def_id(
                        s,
                        impl_assoc_def_id,
                        item_impl_args,
                    );
                    let value = ImplAssocItemValue {
                        item,
                        assoc_ty_value,
                        implied_trait_proofs: required_trait_proofs,
                    };
                    TraitItemBinder {
                        def_id: virtual_item_def_id,
                        param_env,
                        skip_binder: value,
                    }
                });

                ImplAssocItem { decl_def_id, value }
            })
            .collect()
    }
}

impl<'tcx> ImplAssocItem<'tcx> {
    /// The name of this item, if it has one. We give RPITITs a generated name of the form
    /// `{method_name}_ty`.
    pub fn name(&self, s: &impl BaseState<'tcx>) -> Option<Symbol> {
        self.decl_def_id
            .full_def(s)
            .as_associated_item()
            .unwrap()
            .name()
    }

    /// The id of the item declaration.
    pub fn decl_def_id(&self) -> &DefId {
        &self.decl_def_id
    }
    /// The id of the item implementation, if there is one.
    pub fn def_id(&self) -> Option<&DefId> {
        Some(&self.value.as_ref()?.skip_binder.item.def_id)
    }
}

#[derive(Debug, Clone)]
pub struct InherentImpl<'tcx> {
    def_id: DefId,
    args: Option<ty::GenericArgs<'tcx>>,
    param_env: ParamEnv<'tcx>,
    /// Computed on demand, see [`InherentImpl::items`].
    items: OnceCell<Vec<DefId>>,
}

impl<'tcx> InherentImpl<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    /// The type to which this block applies.
    pub fn ty(&self, s: &impl BaseState<'tcx>) -> Ty<'tcx> {
        let s = &s.with_frontend_owner(&self.def_id);
        inst_binder(
            s.base().tcx,
            s.typing_env(),
            self.args,
            self.def_id.type_of(s),
        )
        .sinto(s)
    }
    /// Associated items, in definition order.
    pub fn items(&self, s: &impl BaseState<'tcx>) -> &[DefId] {
        self.items
            .get_or_init(|| assoc_items_of(&s.with_frontend_owner(&self.def_id)))
    }
}

/// The associated items of the trait or inherent impl that owns `s`, in definition order.
fn assoc_items_of<'tcx, S: UnderOwnerState<'tcx>>(s: &S) -> Vec<DefId> {
    let tcx = s.base().tcx;
    let def_id = s.owner().real_rust_def_id();
    if tcx.lang_items().destruct_trait() == Some(def_id) {
        // We give a fake `unsafe fn drop_glue(&mut self)` method to `Destruct`.
        return vec![s.owner().make_derived(DerivedItemKind::DropGlueMethodDef)];
    }
    tcx.associated_items(def_id)
        .in_definition_order()
        .map(|assoc| assoc.def_id.sinto(s))
        .collect()
}

sinto_reexport!(rustc_attr_ir::InlineAttr);

/// Standalone or associated function: `fn foo() {}` or `impl MyStruct { fn associated() {} }` or
/// `trait Foo { fn associated() {} }`
#[derive(Debug, Clone)]
pub struct Fn<'tcx> {
    def_id: DefId,
    name: Option<Symbol>,
    param_env: ParamEnv<'tcx>,
    /// If this is an associated function, contains details about the relationship to its
    /// container.
    container: Option<AssocItemContainer<'tcx>>,
    rustc_sig: ty::PolyFnSig<'tcx>,
    sig: PolyFnSig<'tcx>,
}

impl<'tcx> Fn<'tcx> {
    /// The function's name, if it has one.
    pub fn name(&self) -> Option<Symbol> {
        self.name
    }
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    /// View this function as an associated item, if it is one.
    pub fn as_associated_item(&self) -> Option<AssocItem<'tcx, '_>> {
        self.container.as_ref()?;
        Some(AssocItem::Fn(self))
    }
    pub fn sig(&self) -> &PolyFnSig<'tcx> {
        &self.sig
    }

    /// The signature of this method declaration as stored in a vtable, i.e. with its `Self` type
    /// replaced by the given `dyn Trait<..>` type.
    fn vtable_sig_with_dyn_self(
        &self,
        s: &impl UnderOwnerState<'tcx>,
        dyn_self: ty::Ty<'tcx>,
    ) -> ty::PolyFnSig<'tcx> {
        let tcx = s.base().tcx;
        // dyn_self is of form `dyn Trait<Args...>`, we extract the trait args
        let ty::Dynamic(preds, _) = dyn_self.kind() else {
            panic!("Unexpected dyn_self: {:?}", dyn_self);
        };
        // Safe to use `skip_binder` because we know the predicate we built in dyn_self_ty has no bound
        // vars.
        let ty::ExistentialPredicate::Trait(trait_ref) = preds[0].skip_binder() else {
            panic!("No principal trait found in dyn_self: {:?}", dyn_self);
        };

        // Build a full list of args for the trait: dyn_self + trait args
        // Note: trait_ref.args doesn't include Self (it's existential), so we prepend dyn_self
        let mut full_args = vec![ty::GenericArg::from(dyn_self)];
        full_args.extend(trait_ref.args.iter());
        let trait_args = tcx.mk_args(&full_args);

        // Instantiate and normalize the signature.
        let sig = substitute(tcx, s.typing_env(), Some(trait_args), self.rustc_sig);
        // By-value receivers use `*mut Self` in the vtable, like rustc's vtable shims.
        if self.vtable_receiver_is_by_value(s) {
            sig.map_bound(|mut sig| {
                let mut inputs_and_output = sig.inputs_and_output.to_vec();
                inputs_and_output[0] = ty::Ty::new_mut_ptr(tcx, inputs_and_output[0]);
                sig.inputs_and_output = tcx.mk_type_list(&inputs_and_output);
                sig
            })
        } else {
            sig
        }
    }

    /// The vtable signature of the method, along with the state of its container.
    fn gen_vtable_sig(
        &self,
        s: &impl BaseState<'tcx>,
    ) -> Option<(StateWithOwner<'tcx>, ty::PolyFnSig<'tcx>)> {
        let tcx = s.base().tcx;
        let assoc = self.as_associated_item()?;
        let trait_ref = assoc.trait_ref(s)?;
        let method_decl_id = assoc.implemented_trait_item_id()?;
        let trait_id = trait_ref.def_id.real_rust_def_id();
        if !tcx.is_dyn_compatible(trait_id) {
            return None;
        }

        let decl_assoc_item = tcx.associated_item(method_decl_id.real_rust_def_id());
        if !rustc_trait_selection::traits::is_vtable_safe_method(tcx, trait_id, decl_assoc_item) {
            return None;
        }

        // Move into the context of the container (trait decl or impl) instead of the method.
        let parent = self.param_env.parent.as_ref()?;
        let s = s.with_frontend_owner(&parent.def_id);
        let trait_ref = ty::TraitRef::new_from_args(tcx, trait_id, trait_ref.rustc_args(&s));
        let dyn_self = dyn_self_ty(tcx, s.typing_env(), trait_ref)?;
        let method_decl = method_decl_id.full_def(&s);
        let sig = method_decl
            .kind()
            .as_fn()
            .unwrap()
            .vtable_sig_with_dyn_self(&s, dyn_self);
        Some((s, sig))
    }

    /// The function signature when this method is used in a vtable. `None` if this function is not
    /// a method or is not vtable safe. `Some(sig)` if it is vtable safe, where `sig` is the trait
    /// method declaration's signature with `Self` replaced by `dyn Trait` and associated types
    /// normalized.
    pub fn vtable_sig(&self, s: &impl BaseState<'tcx>) -> Option<PolyFnSig<'tcx>> {
        let (s, sig) = self.gen_vtable_sig(s)?;
        Some(sig.sinto(&s))
    }
    /// For a vtable-safe method, the fields to follow from its vtable receiver to the built-in
    /// pointer that carries the vtable.
    pub fn vtable_receiver_path(&self, s: &impl BaseState<'tcx>) -> Vec<FieldIdx> {
        let Some((s, vtable_sig)) = self.gen_vtable_sig(s) else {
            return vec![];
        };
        let tcx = s.base().tcx;
        let receiver = tcx
            .instantiate_bound_regions_with_erased(vtable_sig)
            .inputs()[0];
        // The path doesn't depend on the source type, so we can use the trivial `dyn T -> dyn T`,
        // which doesn't panic if `Source: ?Sized`.
        compute_unsizing_metadata(&s, receiver, receiver).0
    }
    /// Whether this is a method that takes `self: Self` by value.
    pub fn vtable_receiver_is_by_value(&self, s: &impl BaseState<'tcx>) -> bool {
        let Some(assoc) = self.as_associated_item() else {
            return false;
        };
        let Some(decl_id) = assoc.implemented_trait_item_id() else {
            return false;
        };
        let Some(rust_decl_id) = decl_id.as_real_def_id() else {
            return false;
        };
        if !matches!(
            s.tcx().associated_item(rust_decl_id).kind,
            ty::AssocKind::Fn { has_self: true, .. }
        ) {
            return false;
        }
        let decl = decl_id.full_def(s);
        let decl = decl.kind().as_fn().unwrap();
        decl.rustc_sig.input(0).skip_binder().is_param(0)
    }
}

impl<'tcx> FullDef<'tcx> {
    /// The body that rustc generates for this function, if there is one (e.g. `call_once` for a
    /// `Fn` closure).
    pub fn shim_body(&self, s: &impl BaseState<'tcx>) -> Option<mir::Body<'tcx>> {
        let s = &s.with_frontend_owner(self.def_id());
        let tcx = s.tcx();
        let instance = if self.def_id().as_derived() == Some(&DerivedItemKind::ReifyShim) {
            let target = self.def_id().peel_derived();
            let args = self.this().rustc_args(s);
            let (def_id, args) = if let Some(def_id) = target.as_real_def_id() {
                (def_id, args)
            } else {
                // Rustc knows the synthetic `call*` methods of closures by their trait method.
                let target = target.full_def_maybe_instantiated(s, Some(args));
                let assoc = target.as_associated_item()?;
                let AssocItemContainer::TraitImplContainer {
                    implemented_trait_item,
                } = assoc.container()
                else {
                    return None;
                };
                (
                    implemented_trait_item.def_id.as_real_def_id()?,
                    implemented_trait_item.rustc_args(s),
                )
            };
            let shim = ty::ShimKind::Reify(def_id, None);
            ty::Instance {
                def: ty::InstanceKind::Shim(shim),
                args,
            }
        } else {
            let assoc = self.kind().as_fn()?.as_associated_item()?;
            let AssocItemContainer::TraitImplContainer {
                implemented_trait_item,
                ..
            } = assoc.container()
            else {
                return None;
            };
            let method = implemented_trait_item.def_id.as_real_def_id()?;
            let args = implemented_trait_item.rustc_args(s);
            // `Instance::try_resolve` is not meant for polymorphic contexts: it may ICE on an
            // unnormalizable type. We exit early on unnormalizable types instead.
            let args = tcx
                .try_normalize_erasing_regions(s.typing_env(), ty::Unnormalized::new_wip(args))
                .ok()?;
            ty::Instance::try_resolve(tcx, s.typing_env(), method, args).ok()??
        };
        let ty::InstanceKind::Shim(_) = instance.def else {
            return None;
        };
        let mir = tcx.instance_mir(instance.def).clone();
        Some(if instance.def.has_polymorphic_mir_body() {
            ty::EarlyBinder::bind(tcx, mir)
                .instantiate(tcx, instance.args)
                .skip_normalization()
        } else {
            mir
        })
    }
}

#[derive(Debug, Clone)]
pub struct FnPointer<'tcx> {
    rustc_sig: ty::PolyFnSig<'tcx>,
    param_env: ParamEnv<'tcx>,
    sig: PolyFnSig<'tcx>,
}

impl<'tcx> FnPointer<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }

    pub fn sig(&self) -> &PolyFnSig<'tcx> {
        &self.sig
    }
}

/// A closure or coroutine-closure.
#[derive(Debug, Clone)]
pub struct Closure<'tcx> {
    /// `[closure_ty, tupled_args_ty]`: the args of the `Fn*` traits for this closure.
    /// The signature's bound regions are liberated in these types, and the `extra_regions` may be
    /// mentioned as well.
    fn_trait_args: [ty::Ty<'tcx>; 2],
    /// The closure inherits its ordinary generics from its parent. It does have type parameters,
    /// used by rustc for inference purposes. These are hidden from the `ParamEnv`. Any erased
    /// lifetimes found in these inferred generics are replaced with placeholder regions, stored in
    /// `extra_early_regions`.
    param_env: ParamEnv<'tcx>,
    sig: PolyFnSig<'tcx>,
    /// The inputs of `sig`, tupled as the `Fn*` traits take them, e.g. `(A, B, C)`.
    tupled_inputs: ty::Ty<'tcx>,
    /// The captured variables, which together form the closure's state.
    upvar_tys: Vec<Ty<'tcx>>,
}

impl<'tcx> Closure<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    pub fn kind(&self, s: &impl BaseState<'tcx>) -> ClosureKind {
        let ty::Closure(_, args) = *self.fn_trait_args[0].kind() else {
            unreachable!()
        };
        args.as_closure().kind().sinto(s)
    }
    pub fn sig(&self) -> &PolyFnSig<'tcx> {
        &self.sig
    }
    /// The inputs of `sig`, tupled as the `Fn*` traits take them, e.g. `(A, B, C)`.
    ///  `s` must have the closure as owner.
    pub fn tupled_inputs<S: UnderOwnerState<'tcx>>(&self, s: &S) -> Ty<'tcx> {
        self.tupled_inputs.sinto(s)
    }
    pub fn upvar_tys(&self) -> &[Ty<'tcx>] {
        &self.upvar_tys
    }
}

/// A coroutine, i.e. the state machine behind a `#[coroutine]` closure, an `async` block or a
/// `gen` block.
#[derive(Debug, Clone)]
pub struct Coroutine<'tcx> {
    /// The coroutine type.
    self_ty: ty::Ty<'tcx>,
    /// Like closures, coroutines inherit their generics from their parent.
    param_env: ParamEnv<'tcx>,
    /// The captured variables.
    upvar_tys: Vec<Ty<'tcx>>,
}

impl<'tcx> Coroutine<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    pub fn kind(&self, s: &impl BaseState<'tcx>) -> hir::CoroutineKind {
        let ty::Coroutine(def_id, _) = *self.self_ty.kind() else {
            unreachable!()
        };
        s.base().tcx.coroutine_kind(def_id).unwrap()
    }
    /// The type of the values passed to `Coroutine::resume`.
    pub fn resume_ty(&self) -> ty::Ty<'tcx> {
        let ty::Coroutine(_, args) = *self.self_ty.kind() else {
            unreachable!()
        };
        args.as_coroutine().resume_ty()
    }
    pub fn upvar_tys(&self) -> &[Ty<'tcx>] {
        &self.upvar_tys
    }
}

/// A constant, including associated, anonymous, and promoted constants.
#[derive(Debug, Clone)]
pub struct Const<'tcx> {
    def_id: DefId,
    name: Option<Symbol>,
    param_env: ParamEnv<'tcx>,
    /// If this is an associated constant, contains the details of the container.
    container: Option<AssocItemContainer<'tcx>>,
    ty: Ty<'tcx>,
}

impl<'tcx> Const<'tcx> {
    /// The name of this constant. `None` for anonymous and promoted constants.
    pub fn name(&self) -> Option<Symbol> {
        self.name
    }
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    /// View this constant as an associated item, if it is one.
    pub fn as_associated_item(&self) -> Option<AssocItem<'tcx, '_>> {
        self.container.as_ref()?;
        Some(AssocItem::Const(self))
    }
    pub fn ty(&self) -> &Ty<'tcx> {
        &self.ty
    }
    pub fn kind(&self) -> ConstKind {
        let DefKind::Const(kind) = self.def_id.kind else {
            unreachable!()
        };
        kind
    }
}

#[derive(Debug, Clone)]
pub struct Static<'tcx> {
    def_id: DefId,
    param_env: ParamEnv<'tcx>,
    ty: Ty<'tcx>,
}

impl<'tcx> Static<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }
    /// Whether it's a `unsafe static`, `safe static` (inside extern only) or just a `static`.
    pub fn safety(&self, s: &impl BaseState<'tcx>) -> Safety {
        if let Some(def_id) = self.def_id.as_real_def_id() {
            let RDefKind::Static { safety, .. } = s.base().tcx.def_kind(def_id) else {
                unreachable!()
            };
            safety.sinto(s)
        } else {
            Safety::Safe
        }
    }
    /// Whether it's a `static mut` or just a `static`.
    pub fn mutability(&self, s: &impl BaseState<'tcx>) -> Mutability {
        let tcx = s.base().tcx;
        match self.def_id.base {
            DefIdBase::Real(def_id) => GlobalRef::Static(def_id).mutability(tcx),
            DefIdBase::Alloc(alloc_id) => GlobalRef::Alloc(alloc_id).mutability(tcx),
            DefIdBase::DerivedItem(_, DerivedItemKind::VTableImpl) => Mutability::Not,
            _ => unreachable!(),
        }
    }
    /// Whether it's a `#[thread_local] static`.
    pub fn thread_local(&self, s: &impl BaseState<'tcx>) -> bool {
        if let Some(def_id) = self.def_id.as_real_def_id() {
            s.base().tcx.is_thread_local_static(def_id)
        } else {
            false
        }
    }
    pub fn ty(&self) -> &Ty<'tcx> {
        &self.ty
    }
}

/// A module or an `extern` block.
#[derive(Debug, Clone)]
pub struct Mod {
    def_id: DefId,
    /// Computed on demand, see [`Mod::items`].
    items: OnceCell<Vec<(Option<Ident>, DefId)>>,
}

impl Mod {
    pub fn items<'tcx>(&self, s: &impl BaseState<'tcx>) -> &[(Option<Ident>, DefId)] {
        self.items.get_or_init(|| {
            let tcx = s.base().tcx;
            let def_id = self.def_id.real_rust_def_id();
            if matches!(self.def_id.kind, DefKind::Mod { _extern: true }) {
                get_foreign_mod_children(tcx, def_id)
                    .into_iter()
                    .map(|def_id| (tcx.opt_item_ident(def_id), def_id).sinto(s))
                    .collect()
            } else {
                get_mod_children(tcx, def_id).sinto(s)
            }
        })
    }
}

/// An enum variant, or the single variant of a struct or union.
#[derive(Debug, Clone)]
pub struct Variant<'tcx> {
    def_id: DefId,
    param_env: ParamEnv<'tcx>,
    variant_idx: VariantIdx,
    fields: IndexVec<FieldIdx, ItemRef<'tcx>>,
}

impl<'tcx> Variant<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }

    pub fn name(&self, s: &impl BaseState<'tcx>) -> Symbol {
        let def_id = self.def_id.derived_base().real_rust_def_id();
        s.base().tcx.item_name(def_id).sinto(s)
    }

    pub fn variant_idx(&self) -> VariantIdx {
        self.variant_idx
    }

    pub fn discr_val(&self, s: &impl BaseState<'tcx>) -> DiscriminantValue<'tcx> {
        let s = &s.with_frontend_owner(&self.def_id);
        let tcx = s.base().tcx;
        if matches!(
            self.def_id.derived_base().kind,
            DefKind::Adt(AdtKind::Struct | AdtKind::Union)
        ) {
            DiscriminantValue {
                val: 0,
                ty: tcx.types.isize.sinto(s),
            }
        } else {
            let adt_id = self.def_id.parent(s).unwrap().real_rust_def_id();
            tcx.adt_def(adt_id)
                .discriminant_for_variant(tcx, self.variant_idx)
                .sinto(s)
        }
    }

    /// The fields in definition order. Fields of tuple structs and variants are anonymous.
    pub fn fields(&self) -> &IndexVec<FieldIdx, ItemRef<'tcx>> {
        &self.fields
    }
}

/// A field of a struct, enum variant, or union.
#[derive(Debug, Clone)]
pub struct Field<'tcx> {
    def_id: DefId,
    param_env: ParamEnv<'tcx>,
    ty: Ty<'tcx>,
}

impl<'tcx> Field<'tcx> {
    pub fn param_env(&self) -> &ParamEnv<'tcx> {
        &self.param_env
    }

    /// The name of the field. The fields of tuple structs and tuple variants are anonymous; in
    /// this case we return `None`.
    pub fn name(&self, s: &impl BaseState<'tcx>) -> Option<Symbol> {
        let name = s.tcx().item_name(self.def_id.real_rust_def_id());
        // rustc names anonymous fields with their index.
        name.as_str()
            .parse::<usize>()
            .is_err()
            .then(|| name.sinto(s))
    }

    pub fn ty(&self) -> &Ty<'tcx> {
        &self.ty
    }
}

fn late_bound_for_def<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    def_id: &DefId,
    args: Option<ty::GenericArgs<'tcx>>,
) -> Option<LateBinder<()>> {
    let tcx = s.base().tcx;
    if matches!(def_id.kind, DefKind::Fn(FnKind::TopLevel | FnKind::Assoc)) {
        let sig = if let Some(rust_def_id) = def_id.as_real_def_id() {
            get_method_sig(tcx, s.typing_env(), rust_def_id, args)
        } else {
            let def = def_id.full_def(s);
            let rustc_sig = def.kind().as_fn().unwrap().rustc_sig;
            substitute(tcx, s.typing_env(), args, rustc_sig)
        };
        Some(LateBinder {
            binder: sig.sinto(s).map(|_| ()),
            def_id: def_id.clone(),
        })
    } else {
        None
    }
}

fn get_self_predicate<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    args: Option<ty::GenericArgs<'tcx>>,
) -> TraitPredicate<'tcx> {
    use ty::Upcast;
    let tcx = s.base().tcx;
    let pred: ty::TraitClause = self_trait_ref(s, args).no_bound_vars().unwrap().upcast(tcx);
    pred.sinto(s)
}

fn self_trait_ref<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    args: Option<ty::GenericArgs<'tcx>>,
) -> ty::PolyTraitRef<'tcx> {
    let tcx = s.base().tcx;
    let def_id = s.owner().as_real_def_id().unwrap();
    let typing_env = s.typing_env();
    let pred = self_predicate(tcx, def_id);
    substitute(tcx, typing_env, args, pred)
}

/// Generates a `dyn Trait<Args.., Ty = <Self as Trait>::Ty..>` type for this trait.
fn get_trait_decl_dyn_self_ty<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    args: Option<ty::GenericArgs<'tcx>>,
) -> Option<ty::Ty<'tcx>> {
    let tcx = s.base().tcx;
    let typing_env = s.typing_env();
    let def_id = s.owner();

    let self_tref = ty::TraitRef::new_from_args(
        tcx,
        def_id.real_rust_def_id(),
        args.unwrap_or_else(|| def_id.identity_args(s)),
    );
    rustc_utils::dyn_self_ty(tcx, typing_env, self_tref).map(|ty| {
        if args.is_some() {
            erase_free_regions(tcx, ty)
        } else {
            ty
        }
    })
}

fn get_param_env<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    args: Option<ty::GenericArgs<'tcx>>,
    parent: Option<ItemRef<'tcx>>,
) -> ParamEnv<'tcx> {
    let owner = s.owner();
    let generics = owner.generics_of(s).sinto(s);
    match args {
        None => ParamEnv {
            generics,
            late_bound: None,
            extra_early_regions: vec![],
            predicates: owner.required_predicates(s).sinto(s),
            soft_parent: parent.clone(),
            parent,
        },
        // An instantiated item is monomorphic.
        Some(_) => ParamEnv {
            generics: TyGenerics {
                parent_count: 0,
                params: Default::default(),
                ..generics
            },
            late_bound: None,
            extra_early_regions: vec![],
            predicates: GenericPredicates::default(),
            soft_parent: parent.clone(),
            parent,
        },
    }
}

fn get_implied_predicates<'tcx, S: UnderOwnerState<'tcx>>(
    s: &S,
    args: Option<ty::GenericArgs<'tcx>>,
) -> GenericPredicates<'tcx> {
    let tcx = s.base().tcx;
    let owner = s.owner();
    let typing_env = s.typing_env();
    let mut implied_predicates =
        ItemPredicates::implied(s.base().elab_ctx, &s.base_state(), owner.clone());
    if args.is_some() {
        for pred in implied_predicates.iter_mut() {
            pred.clause = substitute(tcx, typing_env, args, pred.clause);
        }
    }
    implied_predicates.sinto(s)
}
