//! In rust, closures behave like ADTs that implement the FnOnce/FnMut/Fn traits automatically.
//! Function item types also implement those traits automatically.
//!
//! Here we convert closures to a struct containing the closure's state (upvars), along with
//! matching trait impls and fun decls (e.g. a Fn closure will have a trait impl for Fn, FnMut and
//! FnOnce, along with 3 matching method implementations for call, call_mut and call_once).
//! Function item types reuse the same generated trait impls and methods, with an empty state that
//! forwards to the original function item.
//!
//! For example, given the following Rust code:
//! ```ignore
//! pub fn test_closure_capture<T: Clone>() {
//!     let mut v = vec![];
//!     let mut add = |x: &u32| v.push(*x);
//!     add(&0);
//!     add(&1);
//! }
//! ```
//!
//! We generate the equivalent desugared code:
//! ```text
//! struct {test_closure_capture::closure#0}<'a, T: Clone> (&'a mut Vec<u32>);
//!
//! // The 'a comes from captured variables, the 'b comes from the closure higher-kinded signature.
//! impl<'a, 'b, T: Clone> FnMut<(&'b u32,)> for {test_closure_capture::closure#0}<'a, T> {
//!     fn call_mut<'c>(&'c mut self, arg: (&'b u32,)) {
//!         self.0.push(*arg.0);
//!     }
//! }
//!
//! impl<'a, 'b, T: Clone> FnOnce<(&'b u32,)> for {test_closure_capture::closure#0}<'a, T> {
//!     type Output = ();
//!     ...
//! }
//!
//! pub fn test_closure_capture<T: Clone>() {
//!     let mut v = vec![];
//!     let mut add = {test_closure_capture::closure#0} (&mut v);
//!     state.call_mut(&0);
//!     state.call_mut(&1);
//! }
//! ```

use crate::frontend as front;
use itertools::Itertools;
use std::mem;

use super::translate_ctx::*;
use charon_lib::ullbc_ast::*;

pub fn translate_closure_kind(kind: &front::ClosureKind) -> ClosureKind {
    match kind {
        front::ClosureKind::Fn => ClosureKind::Fn,
        front::ClosureKind::FnMut => ClosureKind::FnMut,
        front::ClosureKind::FnOnce => ClosureKind::FnOnce,
    }
}

impl From<ClosureKind> for front::ClosureKind {
    fn from(kind: ClosureKind) -> Self {
        match kind {
            ClosureKind::Fn => Self::Fn,
            ClosureKind::FnMut => Self::FnMut,
            ClosureKind::FnOnce => Self::FnOnce,
        }
    }
}

/// If this trait proof is a built-in impl of a `Fn*` trait, return the `Self` type it is
/// implemented for and the kind of the implemented trait.
pub fn recognize_fn_trait_impl_proof<'a, 'tcx>(
    trait_proof: &'a front::TraitProof<'tcx>,
) -> Option<(front::Binder<&'a front::Ty<'tcx>>, ClosureKind)> {
    let front::TraitProofKind::Builtin {
        trait_data: front::BuiltinTraitData::Other(lang_item),
        ..
    } = &trait_proof.kind
    else {
        return None;
    };
    let kind = match lang_item {
        front::SolverTraitLangItem::FnOnce => ClosureKind::FnOnce,
        front::SolverTraitLangItem::FnMut => ClosureKind::FnMut,
        front::SolverTraitLangItem::Fn => ClosureKind::Fn,
        _ => return None,
    };
    let Some(front::GenericArg::Type(self_ty)) = trait_proof
        .pred
        .frontend_skip_binder_ref()
        .generic_args
        .first()
    else {
        unreachable!("no `Self` type arg on a `Fn*` trait ref")
    };
    Some((trait_proof.pred.rebind(self_ty), kind))
}

#[derive(Copy, Clone)]
enum CallableKind {
    Closure(ClosureKind),
    FnDef,
    FnPtr,
}

#[derive(Copy, Clone)]
struct Callable<'tcx, 'a> {
    kind: CallableKind,
    item: &'a front::ItemRef<'tcx>,
    sig: &'a front::PolyFnSig<'tcx>,
}

impl<'tcx, 'a> Callable<'tcx, 'a> {
    fn for_closure(
        s: &impl front::BaseState<'tcx>,
        closure: &'a front::ClosureTy<'tcx>,
        sig: &'a front::PolyFnSig<'tcx>,
    ) -> Self {
        Self {
            item: &closure.item,
            kind: CallableKind::Closure(translate_closure_kind(&closure.kind(s))),
            sig,
        }
    }

    fn for_closure_def(s: &impl front::BaseState<'tcx>, def: &'a front::FullDef<'tcx>) -> Self {
        let closure = def.kind().as_closure().unwrap();
        Self {
            item: def.this(),
            kind: CallableKind::Closure(translate_closure_kind(&closure.kind(s))),
            sig: closure.sig(),
        }
    }

    fn from_def(s: &impl front::BaseState<'tcx>, def: &'a front::FullDef<'tcx>) -> Option<Self> {
        let (kind, sig) = match def.kind() {
            front::FullDefKind::Closure(_) => return Some(Self::for_closure_def(s, def)),
            front::FullDefKind::Fn(f) => (CallableKind::FnDef, f.sig()),
            front::FullDefKind::FnPtr(f) => (CallableKind::FnPtr, f.sig()),
            _ => return None,
        };
        Some(Self {
            kind,
            item: def.this(),
            sig,
        })
    }

    fn kind(self) -> CallableKind {
        self.kind
    }

    fn item(self) -> &'a front::ItemRef<'tcx> {
        self.item
    }

    fn sig(self) -> &'a front::PolyFnSig<'tcx> {
        self.sig
    }
}

/// References to callable items are subtle because there are three sources of lifetimes on top of
/// the normal generics: closure upvars, the higher-kindedness of the callable itself, and the
/// late-bound generics of the `call`/`call_mut` methods. One must be careful to choose the right
/// method from these.
impl<'tcx> ItemTransCtx<'tcx, '_> {
    /// Translate a reference to a callable item that takes late-bound lifetimes. The binder binds
    /// the late-bound lifetimes of the callable itself, if it is higher-kinded.
    fn translate_callable_bound_ref_with_late_bound(
        &mut self,
        span: Span,
        callable: Callable<'tcx, '_>,
    ) -> Result<RegionBinder<DeclRef<ItemId>>, Error> {
        if !matches!(
            callable.item().def_id.as_derived(),
            Some(front::DerivedItemKind::FnImpl(_) | front::DerivedItemKind::ClosureAsFnCast)
        ) {
            raise_error!(
                self,
                span,
                "Called `translate_callable_bound_ref_with_late_bound` on `{:?}`; \
                use `translate_closure_ref_with_upvars` instead",
                callable.item().def_id
            )
        }
        let dref: DeclRef<ItemId> = self.translate_item(span, callable.item())?;
        self.translate_region_binder(span, callable.sig(), |ctx, _| {
            let mut dref = dref.move_under_binder();
            // The regions for these item kinds have the fn late bound regions at the end.
            dref.generics
                .set_trailing_regions_to_identity(&ctx.innermost_binder().params);
            Ok(dref)
        })
    }
}

impl<'tcx> ItemTransCtx<'tcx, '_> {
    /// Translate a reference to the closure ADT.
    pub fn translate_closure_type_ref(
        &mut self,
        span: Span,
        closure: &front::ItemRef<'tcx>,
    ) -> Result<TypeDeclRef, Error> {
        self.translate_type_decl_ref(span, closure)
    }

    /// For stateless closures, translate a function reference to the top-level function that
    /// executes the closure code without taking the state as parameter.If you want to instantiate
    /// the binder, use the lifetimes from `self.closure_late_regions`.
    pub fn translate_stateless_closure_as_fn_ref(
        &mut self,
        span: Span,
        closure: &front::ClosureTy<'tcx>,
    ) -> Result<RegionBinder<FunDeclRef>, Error> {
        let item = closure.item.make_derived(
            self.frontend_state_with_id(),
            front::DerivedItemKind::ClosureAsFnCast,
        );
        let sig = closure.fn_sig(self.frontend_state());
        let callable = Callable {
            item: &item,
            ..Callable::for_closure(self.frontend_state(), closure, &sig)
        };
        let bound_dref = self.translate_callable_bound_ref_with_late_bound(span, callable)?;
        Ok(bound_dref.map(|dref| dref.try_into().unwrap()))
    }

    /// Translate a reference to the chosen closure impl. The resulting value needs lifetime
    /// arguments for late-bound lifetimes. If you want to instantiate the binder, use the
    /// lifetimes from `self.closure_late_regions`.
    pub fn translate_closure_bound_impl_ref(
        &mut self,
        span: Span,
        def: &front::FullDef<'tcx>,
        target_kind: ClosureKind,
    ) -> Result<RegionBinder<TraitImplRef>, Error> {
        let impl_item = def.this().make_derived(
            self.frontend_state_with_id(),
            front::DerivedItemKind::FnImpl(target_kind.into()),
        );
        let callable = Callable {
            item: &impl_item,
            ..Callable::for_closure_def(self.frontend_state(), def)
        };
        let bound_dref = self.translate_callable_bound_ref_with_late_bound(span, callable)?;
        Ok(bound_dref.map(|dref| dref.try_into().unwrap()))
    }

    /// Translate a reference to the chosen callable impl.
    pub fn translate_callable_impl_ref(
        &mut self,
        span: Span,
        item: &front::ItemRef<'tcx>,
        target_kind: ClosureKind,
    ) -> Result<TraitImplRef, Error> {
        let item = item.make_derived(
            self.frontend_state_with_id(),
            front::DerivedItemKind::FnImpl(target_kind.into()),
        );
        self.translate_item(span, &item)
    }

    pub fn translate_closure_info(
        &mut self,
        span: Span,
        def: &front::FullDef<'tcx>,
    ) -> Result<ClosureInfo, Error> {
        use ClosureKind::*;
        let closure = def.kind().as_closure().unwrap();
        let kind = translate_closure_kind(&closure.kind(self.frontend_state()));

        let method_item = def
            .this()
            .make_derived_fn_call_method(self.frontend_state_with_id(), kind.into());
        let closure_body = self.translate_item(span, &method_item)?;

        let fn_once_impl = self.translate_closure_bound_impl_ref(span, def, FnOnce)?;
        let fn_mut_impl = if matches!(kind, FnMut | Fn) {
            Some(self.translate_closure_bound_impl_ref(span, def, FnMut)?)
        } else {
            None
        };
        let fn_impl = if matches!(kind, Fn) {
            Some(self.translate_closure_bound_impl_ref(span, def, Fn)?)
        } else {
            None
        };
        let signature = self.translate_poly_fun_sig(span, closure.sig())?;
        Ok(ClosureInfo {
            kind,
            closure_body,
            fn_once_impl,
            fn_mut_impl,
            fn_impl,
            signature,
        })
    }

    fn get_callable_state_ty(
        &mut self,
        span: Span,
        callable: Callable<'tcx, '_>,
    ) -> Result<Ty, Error> {
        Ok(match callable.kind() {
            CallableKind::Closure(..) => {
                let tref = self.translate_closure_type_ref(span, callable.item())?;
                TyKind::Adt(tref).into_ty()
            }
            CallableKind::FnDef => {
                let fn_ref = self.translate_bound_fn_ptr(span, callable.item())?;
                TyKind::FnDef(fn_ref).into_ty()
            }
            CallableKind::FnPtr => {
                TyKind::FnPtr(self.translate_poly_fun_sig(span, callable.sig())?).into_ty()
            }
        })
    }

    pub fn translate_closure_adt(
        &mut self,
        span: Span,
        closure: &front::Closure<'tcx>,
    ) -> Result<TypeDeclKind, Error> {
        let fields = closure
            .upvar_tys()
            .iter()
            .enumerate()
            .map(|(field_id, ty)| -> Result<_, Error> {
                Ok(Field {
                    span,
                    attr_info: AttrInfo::dummy_private(),
                    name: format!("_{field_id}"),
                    is_positional: true,
                    ty: self.translate_ty(span, ty)?,
                })
            })
            .try_collect()?;
        Ok(TypeDeclKind::Struct(fields))
    }

    pub(crate) fn translate_callable_method_body(
        &mut self,
        span: Span,
        method_def: &front::FullDef<'tcx>,
        target_kind: ClosureKind,
        signature: &FunSig,
    ) -> Result<Body, Error> {
        let base = method_def.this().derived_base(self.frontend_state());
        let def = &self.frontend_def(&base)?;
        let callable = Callable::from_def(self.frontend_state(), def).unwrap();
        match callable.kind() {
            CallableKind::Closure(source_kind) => self.translate_closure_method_body(
                span,
                def,
                source_kind,
                target_kind,
                &callable.item().derived_base(self.frontend_state()),
                signature,
            ),
            CallableKind::FnDef | CallableKind::FnPtr => {
                let Some(body) = method_def.shim_body(self.frontend_state()) else {
                    raise_error!(self, span, "missing shim for function item or pointer");
                };
                Ok(self.translate_body(span, body, &def.source_text(self.frontend_state())))
            }
        }
    }

    fn translate_closure_method_body(
        &mut self,
        span: Span,
        def: &front::FullDef<'tcx>,
        source_kind: ClosureKind,
        target_kind: ClosureKind,
        closure: &front::ItemRef<'tcx>,
        signature: &FunSig,
    ) -> Result<Body, Error> {
        use ClosureKind::*;
        Ok(match (target_kind, source_kind) {
            (Fn, Fn) | (FnMut, FnMut) | (FnOnce, FnOnce) => {
                // Translate the function's body normally
                let mut body = self.translate_def_body(span, def);
                // The body is translated as if the locals are:
                // ret value, state, arg-1, ..., arg-N, [caller location,] rest...
                // However, there is only one argument with the tupled closure arguments;
                // we must thus add a new local for the tupled arg, and move the arg-N locals past
                // the function arguments, giving us:
                // ret value, state, args, [caller location,] arg-1, ..., arg-N, rest...
                // We then add N statements of the form `arg-i := move args.i`,
                // to destructure the arguments.
                let Body::Unstructured(inner_body) = &mut body else {
                    return Ok(body);
                };
                let has_location = self.t_ctx.requires_caller_location(self.item_src.def_id());
                // Remember how many arguments there are
                let closure_arg_count = inner_body.locals.arg_count - 1 - (has_location as usize);
                let first_untupled = 3 + (has_location as usize);

                inner_body.dyn_visit_in_body_mut(|local: &mut LocalId| {
                    let index = local.index();
                    *local = if index < 2 {
                        // ret value, state
                        *local
                    } else if index < 2 + closure_arg_count {
                        // move arg-i
                        LocalId::new(index - 2 + first_untupled)
                    } else if has_location && index == 2 + closure_arg_count {
                        // move caller loc
                        LocalId::new(3)
                    } else {
                        // the rest
                        LocalId::new(index + 1)
                    };
                });

                let GExprBody {
                    locals,
                    body: blocks,
                    ..
                } = inner_body;

                // The (Arg1, Arg2, ..) type.
                let tupled_ty = &signature.inputs[1];

                let mut old_locals = mem::take(&mut locals.locals).into_iter();
                locals.arg_count = 2 + (has_location as usize);
                locals.locals.push(old_locals.next().unwrap()); // ret
                locals.locals.push(old_locals.next().unwrap()); // state
                let tupled_arg = locals.new_var(Some("tupled_args".to_string()), tupled_ty.clone());
                let untupled_args = old_locals.by_ref().take(closure_arg_count).collect_vec();
                if has_location {
                    locals.locals.push(old_locals.next().unwrap()); // caller location
                }
                locals.locals.extend(untupled_args);
                locals.locals.extend(old_locals);

                let untupled_args = locals
                    .locals
                    .iter()
                    .skip(first_untupled)
                    .take(closure_arg_count)
                    .map(|l| &l.ty)
                    .cloned();
                let new_stts = untupled_args.enumerate().map(|(i, ty)| {
                    let nth_field = tupled_arg
                        .clone()
                        .project(ProjectionElem::Field(None, FieldId::new(i)), ty);
                    let local_id = LocalId::new(i + first_untupled);
                    Statement::new(
                        span,
                        StatementKind::Assign(
                            locals.place_for_var(local_id),
                            Rvalue::Use(Operand::Move(nth_field), WithRetag::No),
                        ),
                    )
                });
                blocks[BlockId::ZERO].statements.splice(0..0, new_stts);

                body
            }
            // Target translation:
            //
            // fn call_once(state: Self, args: Args) -> Output {
            //   let temp_ref = &[mut] state;
            //   let ret = self.call[_mut](temp, args);
            //   drop state;
            //   return ret;
            // }
            //
            (FnOnce, Fn | FnMut) => {
                // The frontend (via rustc) gives us the MIR to do this.
                let method_item = closure
                    .make_derived_fn_call_method(self.frontend_state_with_id(), FnOnce.into());
                let method_def = self.frontend_def(&method_item)?;
                let Some(body) = method_def.shim_body(self.frontend_state()) else {
                    raise_error!(self, span, "missing shim for closure");
                };
                let mut body =
                    self.translate_body(span, body, &def.source_text(self.frontend_state()));
                if let Some(body) = body.as_unstructured_mut() {
                    // The shim generated by rustc doesn't declare its receiver mutable.
                    body.locals.locals[LocalId::new(1)].mutable = true;
                }
                body
            }
            // Target translation:
            //
            // fn call_mut(state: &mut Self, args: Args) -> Output {
            //   let reborrow = &*state;
            //   self.call(reborrow, args)
            // }
            (FnMut, Fn) => {
                let method_item = closure
                    .make_derived_fn_call_method(self.frontend_state_with_id(), source_kind.into());
                let fun_id: FunDeclId = self.register_item(span, &method_item);
                let impl_ref = self.translate_callable_impl_ref(span, closure, source_kind)?;
                // TODO: make a trait call to avoid needing to concatenate things ourselves.
                // TODO: can we ask the frontend for the trait ref?
                let fn_op = FnOperand::Regular(FnPtr::new(
                    fun_id.into(),
                    impl_ref.generics.concat(&GenericArgs {
                        regions: vec![self.translate_erased_region()].into(),
                        ..GenericArgs::empty()
                    }),
                ));

                let mut builder = BodyBuilder::new(span, signature.inputs.len());

                let output = builder.new_var(None, signature.output.clone());
                let state = builder.new_var(Some("state".to_string()), signature.inputs[0].clone());
                let args = builder.new_var(Some("args".to_string()), signature.inputs[1].clone());
                let caller_location = signature
                    .inputs
                    .get(2)
                    .map(|ty| builder.new_var(Some("caller_location".to_string()), ty.clone()));
                let deref_state = state.deref();
                let reborrow_ty = TyKind::Ref(
                    self.translate_erased_region(),
                    deref_state.ty.clone(),
                    RefKind::Shared,
                )
                .into_ty();
                let reborrow = builder.new_var(None, reborrow_ty);

                builder.push_statement(StatementKind::Assign(
                    reborrow.clone(),
                    Rvalue::Ref {
                        place: deref_state,
                        kind: BorrowKind::Shared,
                        // The state must be Sized, hence `()` as ptr-metadata
                        ptr_metadata: Operand::mk_const_unit(),
                    },
                ));

                let mut args = vec![Operand::Move(reborrow), Operand::Move(args)];
                if let Some(caller_location) = caller_location {
                    args.push(Operand::Move(caller_location));
                }
                builder.call(
                    output,
                    Call {
                        func: fn_op,
                        args,
                        safety: CallSafety::Inherit,
                    },
                );

                Body::Unstructured(builder.build())
            }
            (Fn, FnOnce) | (Fn, FnMut) | (FnMut, FnOnce) => {
                panic!(
                    "Can't make a closure body for a more restrictive kind \
                    than the closure kind"
                )
            }
        })
    }

    /// Given an item that is a non-capturing closure, generate the equivalent function,
    /// by removing the state from the parameters and untupling the arguments.
    #[tracing::instrument(skip(self, def, signature))]
    pub(crate) fn translate_stateless_closure_as_fn_body(
        &mut self,
        span: Span,
        def: &front::FullDef<'tcx>,
        signature: &FunSig,
    ) -> Result<Body, Error> {
        let closure_item = def.this().peel_derived(self.frontend_state());
        let base_def = self.frontend_def(&closure_item)?;
        let closure = base_def.kind().as_closure().unwrap();

        trace!("About to translate closure as fn:\n{:?}", def.def_id());

        assert!(
            closure.upvar_tys().is_empty(),
            "Only stateless closures can be translated as functions"
        );
        let callable = Callable {
            item: &closure_item,
            ..Callable::for_closure_def(self.frontend_state(), &base_def)
        };
        let state_ty = self.get_callable_state_ty(span, callable)?;

        // Target translation:
        //
        // fn call_fn(arg0: Args[0], ..., argN: Args[N]) -> Output {
        //   let closure: Closure = {};
        //   let args = (arg0, ..., argN);
        //   closure.call(args)
        // }
        let method_item = closure_item
            .make_derived_fn_call_method(self.frontend_state_with_id(), front::ClosureKind::FnOnce);
        let fun_id: FunDeclId = self.register_item(span, &method_item);
        let impl_ref =
            self.translate_callable_impl_ref(span, &closure_item, ClosureKind::FnOnce)?;
        let fn_op = FnOperand::Regular(FnPtr::new(fun_id.into(), impl_ref.generics.clone()));

        let mut builder = BodyBuilder::new(span, signature.inputs.len());

        let output = builder.new_var(None, signature.output.clone());
        let args: Vec<Place> = signature
            .inputs
            .iter()
            .enumerate()
            .map(|(i, ty)| builder.new_var(Some(format!("arg{}", i + 1)), ty.clone()))
            .collect();
        let args_tupled_ty =
            self.translate_ty(span, &closure.tupled_inputs(&self.frontend_state))?;
        let args_tupled = builder.new_var(Some("args".to_string()), args_tupled_ty.clone());
        let state = builder.new_var(Some("state".to_string()), state_ty.clone());

        builder.push_statement(StatementKind::Assign(
            args_tupled.clone(),
            Rvalue::Aggregate(
                AggregateKind::Adt(args_tupled_ty.as_adt().unwrap().clone(), None, None),
                args.into_iter().map(Operand::Move).collect(),
            ),
        ));

        let state_ty_adt = state_ty.as_adt().unwrap();
        builder.push_statement(StatementKind::Assign(
            state.clone(),
            Rvalue::Aggregate(AggregateKind::Adt(state_ty_adt.clone(), None, None), vec![]),
        ));

        let mut args = vec![Operand::Move(state), Operand::Move(args_tupled)];
        if self.t_ctx.requires_caller_location(&method_item.def_id) {
            // manually reify the location to the definition span.
            let def_span = self.tcx.def_span(closure_item.def_id.real_rust_def_id());
            let location = self.translate_caller_location_const(span, def_span)?;
            args.push(Operand::Const(location));
        }
        builder.call(
            output,
            Call {
                func: fn_op,
                args,
                safety: CallSafety::Inherit,
            },
        );

        Ok(Body::Unstructured(builder.build()))
    }
}
