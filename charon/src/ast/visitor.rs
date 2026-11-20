//! Defines two overrideable visitor traits that can be used to conveniently traverse the whole
//! contents of an item. This is useful when e.g. dealing with types, which show up pretty much
//! everywhere in the ast.
//!
//! The crate defines two traits:
//! - `AstVisitable` is a trait implemented by all the types that can be visited by this;
//! - `VisitAst[Mut]` is a (pair of) visitor trait(s) that can be implemented by visitors.
//!   To define a visitor, implement `VisitAst[Mut]` and override the methods you need. Calling
//!   `x.drive[_mut](&mut visitor)` will then traverse `x`, calling the visitor methods on all the
//!   subvalues encountered.
//!
//! Underneath it all, this uses `derive_generic_visitor::Drive[Mut]` to do the actual visiting.
use std::cmp::Ordering;
use std::fmt::Debug;
use std::mem;
use std::path::PathBuf;
use std::{any::Any, hash::Hash};

use crate::ast::from_rustc;
use crate::ast::from_rustc::{
    AttributeKind, DeprecatedSince, Deprecation, Ident, LangItem, OptimizeAttr,
};
use crate::ast::*;
use crate::ids::{Idx, IndexVec};
use crate::utils::type_map::{Mappable, Mapper, TypeMap};
use derive_generic_visitor::*;

/// An overrideable visitor trait that can be used to conveniently traverse the whole contents of
/// an item. This is useful when e.g. dealing with types, which show up pretty much everywhere in
/// the ast.
///
/// This defines three traits:
/// - `AstVisitable` is a trait implemented by all the types listed below; it has a
/// `drive[_mut]` method that takes a `VisitAst[Mut]` visitor and calls its methods on all
/// the relevant subvalues of `self` encountered.
/// - `VisitAst[Mut]` is a (pair of) visitor trait(s) that can be implemented by visitors. To
/// define a visitor, implement `VisitAst[Mut]` and override the methods you need.
///
/// This trait has a `drive[_mut]` method that knows how to drive a `VisitAst[Mut]` visitor. This
/// trait is implemented for all the listed types. If listed as `override`, the corresponding
/// visitor trait has an overrideable method to visit this type. If listed as `drive`, the type
/// will only be visited by recursing into its contents.
///
/// Morally this represents the predicate `for<V: VisitAst[Mut]> Self:
/// Drive[Mut]<AstVisitableWrapper<V>>`
#[visitable_group(
    // Defines the `Visit[Mut]` traits and the `drive[_mut]` method that drives them.
    visitor(drive(&VisitAst)),
    visitor(drive_mut(&mut VisitAstMut)),
    visitor(drive_two(&two ZipAst)),
    // Types that are skipped by normal visitors but compared with `Ord` by `ZipAst`.
    skip_but_ord(
        (),
        AsmKind,
        AsmOperandId,
        AsmOptions,
        AsmRegister,
        BranchId,
        BuiltinImplData,
        BuiltinPathElem,
        CallSafety,
        DeprecatedSince,
        DropKind,
        Error,
        FieldPredecessor,
        FileName,
        GlobalKind,
        IntegerRange,
        ItemOpacity,
        LangItem,
        LifetimeMutability,
        OptimizeAttr,
        OverflowMode,
        PathBuf,
        ReprOptions,
        RuntimeChecks,
        String,
        thin_vec::ThinVec<String>,
        thin_vec::ThinVec<FieldId>,
        UnwindTerminateReason,
        Variance,
        WithRetag,
        bool,
        char,
        crate::options::Preset,
        from_rustc::ExternAbi,
        from_rustc::Linkage,
        i128,
        nonmax::NonMaxU16,
        u128,
        u32,
        u64,
        u8,
        ullbc_ast::UnwindKind,
        usize,
        ustr::Ustr,
    ),
    // Types that are completely skipped, even by `ZipAst`.
    skip(
        DeclarationGroup,
        ImplementsMarkerTraits,
        NotTranslatedReason,
        PredicateOrigin,
        TargetInfo,
        TypeInfo,
        llbc_ast::BlockId,
        llbc_ast::StatementId,
    ),
    // Types that we unconditionally explore.
    drive(
        AsmOperand,
        AsmTemplatePiece,
        Assert,
        AssocConstId,
        AssocItemId,
        AssocItemNames,
        AssocTypeId,
        AttributeKind,
        BinOp,
        BinderKind,
        BorrowKind,
        BorrowckStatement,
        BuiltinAdt,
        BuiltinAssertKind,
        Byte,
        Call,
        CastKind,
        ClosureInfo,
        ClosureKind,
        ConstGenericParam,
        ConstGenericVarId,
        ConstProjectionElem,
        CoroutineInfo,
        CoroutineKind,
        Deprecation,
        Disambiguator,
        Discriminator,
        DynPredicate,
        Field,
        FieldId,
        File,
        FloatTy,
        FloatValue,
        FnOperand,
        FnPtrKind,
        GlobalPlaceKind,
        GlobalProvenance,
        Ident,
        InlineAsm,
        InlineAttr,
        IntTy,
        IntegerTy,
        IntegerValue,
        ItemByVal,
        ItemId,
        LinkedExtern,
        Loc,
        Local,
        LocalId,
        Locals,
        MaybeAssocItemId,
        NullOp,
        OffsetExpr,
        OffsetGuarantee,
        OutlivesPred,
        PathElem,
        PlaceKind,
        PlaceTypeConstraint,
        PointerFragment,
        PtrMetadata,
        RawAttribute,
        RefKind,
        RegionArgs,
        RegionId,
        ScalarTy,
        SerializedSpan,
        Size,
        SpanData,
        SwitchData,
        SwitchScrutinee,
        TraitItemName,
        TraitMethodId,
        TranslatedCrate,
        TypeDeclKind,
        TypeParam,
        TypePattern,
        TypeVarId,
        UIntTy,
        UnOp,
        UnsizingMetadata,
        VTableDecl,
        VTableField,
        Variant,
        VariantId,
        VariantLayout,
        from_rustc::InlineAttr,
        llbc_ast::ExprBody,
        llbc_ast::StatementKind,
        ullbc_ast::BlockData,
        ullbc_ast::BlockId,
        ullbc_ast::ExprBody,
        ullbc_ast::StatementKind,
        ullbc_ast::TerminatorKind,
        for<A: AstVisitable, B: AstVisitable, C: AstVisitable> (A, B, C),
        for<A: AstVisitable, B: AstVisitable> (A, B),
        for<A: AstVisitable, B: AstVisitable> Result<A, B>,
        for<I: Idx, T: AstVisitable> IndexMap<I, T>,
        for<I: Idx, T: AstVisitable> IndexVec<I, T>,
        for<I: Idx, T: AstVisitable> ItemMap<I, T>,
        for<Id: AstVisitable> DeclRef<Id>,
        for<T: AstVisitable> WithCachedTypeInfo<T>,
        HashConsed<InhabitedPredicateKind>,
        HashConsed<Binder<TraitDeclRef>>,
        for<T: AstVisitable> Box<T>,
        for<T: AstVisitable> Option<T>,
        for<T: AstVisitable> Vec<T>,
    ),
    // Types for which we call the corresponding `visit_$ty` method, which by default explores the
    // type but can be overridden.
    override(
        AbortKind,
        AggregateKind,
        AttrInfo,
        Attribute,
        Body,
        ConstantExpr,
        ConstantExprContents,
        ConstantExprKind,
        DeBruijnId,
        FileId,
        FnPtr,
        FunDecl,
        FunDeclId,
        FunDeclRef,
        FunSig,
        FunSource,
        GenericArgs,
        GenericParams,
        GlobalDecl,
        GlobalDeclId,
        GlobalDeclRef,
        GlobalPlace,
        GlobalSource,
        ImplElem,
        ImplRestriction,
        InhabitedPredicate,
        InhabitedPredicateKind,
        ItemMeta,
        Layout,
        MetadataValue,
        Name,
        NotTranslated,
        Operand,
        Place,
        PolyTraitRef,
        ProjectionElem,
        Region,
        RegionParam,
        Rvalue,
        SizeExpr,
        SizeExprKind,
        Span,
        TargetLayouts,
        TraitAssocConst,
        TraitAssocTy,
        TraitAssocTyImpl,
        TraitClauseId,
        TraitDecl,
        TraitDeclId,
        TraitDeclRef,
        TraitDeclSource,
        TraitImpl,
        TraitImplHeader,
        TraitImplId,
        TraitImplRef,
        TraitImplSource,
        TraitMethod,
        TraitParam,
        TraitRef,
        TraitRefContents,
        TraitRefKind,
        TraitTypeConstraint,
        Ty,
        TyKind,
        TypeDecl,
        TypeDeclId,
        TypeDeclRef,
        TypeSource,
        llbc_block: llbc_ast::Block,
        llbc_statement: llbc_ast::Statement,
        ullbc_statement: ullbc_ast::Statement,
        ullbc_terminator: ullbc_ast::Terminator,
        for<T: TypeLevelVar> DeBruijnVar<T>,
        for<T: AstVisitable> Binder<T>,
        for<T: AstVisitable> RegionBinder<T>,
        // This is used for shortcutting visitors; by catching the HashConsed instead of just
        // WithCachedTypeInfo, we can avoid unnecessary clones
        with_cached_type_info: for<T: AstVisitable + HashConsable> HashConsed<WithCachedTypeInfo<T>>,
    )
)]
pub trait AstVisitable: Any {
    /// The name of the type, used for debug logging.
    fn name(&self) -> &'static str {
        std::any::type_name::<Self>()
    }
    /// Visit all occurrences of that type inside `self`, in pre-order traversal.
    fn dyn_visit<T: AstVisitable>(&self, f: impl FnMut(&T))
    where
        Self: Sized,
    {
        let _ = VisitAst::visit(&mut DynVisitor::new_shared::<T>(f), self);
    }
    /// Visit all occurrences of that type inside `self`, in pre-order traversal.
    fn dyn_visit_mut<T: AstVisitable>(&mut self, f: impl FnMut(&mut T))
    where
        Self: Sized,
    {
        let _ = VisitAstMut::visit(&mut DynVisitor::new_mut::<T>(f), self);
    }

    /// Compare two values in an order that doesn't depend on IDs.
    fn cmp_stable(&self, other: &Self, krate: &TranslatedCrate) -> Ordering
    where
        Self: Sized,
    {
        struct StableCmp<'a>(&'a TranslatedCrate);
        impl Visitor for StableCmp<'_> {
            type Break = Ordering;
        }
        impl StableCmp<'_> {
            fn cmp_items(&mut self, left: ItemId, right: ItemId) -> ControlFlow<Ordering> {
                if left == right {
                    return Continue(());
                }
                let krate = self.0;
                match (krate.get_item(left), krate.get_item(right)) {
                    (Some(l), Some(r)) => self.visit(l.item_meta(), r.item_meta()),
                    (l, r) => Ordering::from_ordering(l.is_some().cmp(&r.is_some())),
                }
            }
        }
        macro_rules! visit_id {
            ($fn:ident -> $ty:ty) => {
                fn $fn(&mut self, l: &$ty, r: &$ty) -> ControlFlow<Self::Break> {
                    self.cmp_items((*l).into(), (*r).into())?;
                    // Fall back to the ids if the items are indistinguishable or both missing.
                    self.visit_inner(l, r)
                }
            };
        }
        impl ZipAst for StableCmp<'_> {
            visit_id!(visit_type_decl_id -> TypeDeclId);
            visit_id!(visit_fun_decl_id -> FunDeclId);
            visit_id!(visit_global_decl_id -> GlobalDeclId);
            visit_id!(visit_trait_decl_id -> TraitDeclId);
            visit_id!(visit_trait_impl_id -> TraitImplId);

            fn visit_impl_elem(&mut self, l: &ImplElem, r: &ImplElem) -> ControlFlow<Self::Break> {
                // We need to override this case, as otherwise we get cycles:
                // ImplId -> Name -> ImplElem -> ImplId...
                let (
                    ImplElem::Trait {
                        impl_id: l_id,
                        impl_trait: l_trait,
                        is_negative: l_neg,
                    },
                    ImplElem::Trait {
                        impl_id: r_id,
                        impl_trait: r_trait,
                        is_negative: r_neg,
                    },
                ) = (l, r)
                else {
                    return self.visit_inner(l, r);
                };
                self.visit(l_trait, r_trait)?;
                self.visit(l_neg, r_neg)?;
                let krate = self.0;
                match (krate.trait_impls.get(*l_id), krate.trait_impls.get(*r_id)) {
                    (Some(l), Some(r)) => {
                        self.visit(&l.item_meta.is_local, &r.item_meta.is_local)?;
                        self.visit(&l.item_meta.span, &r.item_meta.span)
                    }
                    (l, r) => Ordering::from_ordering(l.is_some().cmp(&r.is_some())),
                }
            }
            fn visit_item_meta(&mut self, l: &ItemMeta, r: &ItemMeta) -> ControlFlow<Self::Break> {
                self.visit(&l.is_local, &r.is_local)?;
                self.visit(&l.span, &r.span)?;
                self.visit(&l.name, &r.name)
            }
            fn visit_file_id(&mut self, l: &FileId, r: &FileId) -> ControlFlow<Self::Break> {
                // Fast path for the common case.
                if l == r {
                    return Continue(());
                }
                let krate = self.0;
                let key = move |id: &FileId| {
                    let file = &krate.files[*id];
                    let is_std = file.crate_name == "std" || file.crate_name == "core";
                    (!is_std, &file.crate_name, &file.name)
                };
                Ordering::from_ordering(key(l).cmp(&key(r)))
            }
        }

        ZipAst::visit(&mut StableCmp(krate), self, other)
            .break_value()
            .unwrap_or(Ordering::Equal)
    }
}

/// Utility trait to handle merging values when visiting maps, in the case of a key
/// changing. This avoids accidental data loss from keys overriding eachother.
pub trait MergeValue: Sized {
    fn merge(&mut self, other: Self);
}
impl<T: PartialEq + Debug> MergeValue for T {
    fn merge(&mut self, other: Self) {
        assert_eq!(*self, other, "cannot merge two different values of a map");
    }
}
impl MergeValue for TargetLayouts {
    fn merge(&mut self, other: Self) {
        other.0.into_iter().for_each(|(k, v)| {
            assert!(
                !self.contains_key(&k),
                "cannot merge overlapping TargetLayouts"
            );
            self.insert(k, v);
        });
    }
}

/// Insert in `map`, merging with the existing value if the key is already there.
fn insert_or_merge<K: Hash + Eq, T: MergeValue>(map: &mut SeqHashMap<K, T>, k: K, x: T) {
    use indexmap::map::Entry;
    match map.entry(k) {
        Entry::Occupied(mut entry) => entry.get_mut().merge(x),
        Entry::Vacant(entry) => {
            entry.insert(x);
        }
    }
}

/// Manual impl that visits the keys and values, merging the values of keys that became equal.
impl<K: AstVisitable + Hash + Eq, T: AstVisitable + MergeValue> AstVisitable for SeqHashMap<K, T> {
    fn drive<V: VisitAst>(&self, v: &mut V) -> ControlFlow<V::Break> {
        for (k, x) in self {
            v.visit(k)?;
            v.visit(x)?;
        }
        Continue(())
    }
    fn drive_mut<V: VisitAstMut>(&mut self, v: &mut V) -> ControlFlow<V::Break> {
        for (mut k, mut x) in mem::take(self) {
            v.visit(&mut k)?;
            v.visit(&mut x)?;
            insert_or_merge(self, k, x);
        }
        Continue(())
    }
    fn drive_two<V: ZipAst>(&self, other: &Self, v: &mut V) -> ControlFlow<V::Break> {
        V::Break::from_ordering(self.len().cmp(&other.len()))?;
        for ((key, value), (other_key, other_value)) in self.iter().zip(other) {
            v.visit(key, other_key)?;
            v.visit(value, other_value)?;
        }
        Continue(())
    }
}
impl<K: BodyVisitable + Hash + Eq, T: BodyVisitable + MergeValue> BodyVisitable
    for SeqHashMap<K, T>
{
    fn drive_body<V: VisitBody>(&self, v: &mut V) -> ControlFlow<V::Break> {
        for (k, x) in self {
            v.visit(k)?;
            v.visit(x)?;
        }
        Continue(())
    }
    fn drive_body_mut<V: VisitBodyMut>(&mut self, v: &mut V) -> ControlFlow<V::Break> {
        for (mut k, mut x) in mem::take(self) {
            v.visit(&mut k)?;
            v.visit(&mut x)?;
            insert_or_merge(self, k, x);
        }
        Continue(())
    }
}

/// A smaller visitor group just for function bodies. This explores statements, places and
/// operands, but does not recurse into types.
///
/// This defines three traits:
/// - `BodyVisitable` is a trait implemented by all the types listed below; it has a
/// `drive_body[_mut]` method that takes a `VisitBody[Mut]` visitor and calls its methods on all
/// the relevant subvalues of `self` encountered.
/// - `VisitBody[Mut]` is a (pair of) visitor trait(s) that can be implemented by visitors. To
/// define a visitor, implement `VisitBody[Mut]` and override the methods you need.
///
/// Morally this represents the predicate `for<V: VisitBody[Mut]> Self:
/// Drive[Mut]<BodyVisitableWrapper<V>>`
#[visitable_group(
    // Defines the `VisitBody[Mut]` traits and the `drive_body[_mut]` method that drives them.
    visitor(drive_body(&VisitBody)),
    visitor(drive_body_mut(&mut VisitBodyMut)),
    // Types that are ignored when encountered.
    skip(
        (),
        AbortKind,
        AsmKind,
        AsmOperandId,
        AsmOptions,
        AsmRegister,
        AsmTemplatePiece,
        BinOp,
        BorrowKind,
        BranchId,
        BuiltinAdt,
        BuiltinPathElem,
        CallSafety,
        ConstantExpr,
        DropKind,
        Error,
        FieldId,
        FnPtrKind,
        FunDeclId,
        FunDeclRef,
        GenericArgs,
        GlobalDeclRef,
        IntTy,
        IntegerTy,
        IntegerValue,
        LinkedExtern,
        Name,
        NullOp,
        OutlivesPred,
        PathBuf,
        PolyTraitRef,
        RefKind,
        Region,
        RegionArgs,
        RegionId,
        ScalarTy,
        Span,
        String,
        thin_vec::ThinVec<String>,
        thin_vec::ThinVec<FieldId>,
        TraitRef,
        Ty,
        TypeDeclId,
        TypeDeclRef,
        UIntTy,
        UnOp,
        UnwindTerminateReason,
        Variance,
        VariantId,
        WithRetag,
        bool,
        llbc_ast::BlockId,
        llbc_ast::StatementId,
        u32,
        ullbc_ast::UnwindKind,
        usize,
    ),
    // Types that we unconditionally explore.
    drive(
        Assert,
        BorrowckStatement,
        BuiltinAssertKind,
        InlineAsm,
        PlaceKind,
        PlaceTypeConstraint,
        SwitchData,
        SwitchScrutinee,
        llbc_ast::StatementKind,
        ullbc_ast::StatementKind,
        ullbc_ast::TerminatorKind,
        for<A: BodyVisitable, B: BodyVisitable, C: BodyVisitable> (A, B, C),
        for<A: BodyVisitable, B: BodyVisitable> (A, B),
        for<I: Idx, T: BodyVisitable> IndexMap<I, T>,
        for<I: Idx, T: BodyVisitable> IndexVec<I, T>,
        for<T: BodyVisitable, E: BodyVisitable> Result<T, E>,
        for<T: BodyVisitable> Box<T>,
        for<T: BodyVisitable> GExprBody<T>,
        for<T: BodyVisitable> Option<T>,
        for<T: BodyVisitable> Vec<T>,
    ),
    // Types for which we call the corresponding `visit_$ty` method, which by default explores the
    // type but can be overridden.
    override(
        AggregateKind,
        AsmOperand,
        Body,
        Call,
        FnOperand,
        FnPtr,
        Local,
        LocalId,
        Locals,
        Operand,
        Place,
        ProjectionElem,
        Rvalue,
        llbc_block: llbc_ast::Block,
        llbc_statement: llbc_ast::Statement,
        ullbc_block: ullbc_ast::BlockData,
        ullbc_block_id: ullbc_ast::BlockId,
        ullbc_statement: ullbc_ast::Statement,
        ullbc_terminator: ullbc_ast::Terminator,
    )
)]
pub trait BodyVisitable: Any {
    /// Visit all occurrences of that type inside `self`, in pre-order traversal.
    fn dyn_visit_in_body<T: BodyVisitable>(&self, f: impl FnMut(&T))
    where
        Self: Sized,
    {
        let _ = VisitBody::visit(&mut DynVisitor::new_shared::<T>(f), self);
    }

    /// Visit all occurrences of that type inside `self`, in pre-order traversal.
    fn dyn_visit_in_body_mut<T: BodyVisitable>(&mut self, f: impl FnMut(&mut T))
    where
        Self: Sized,
    {
        let _ = VisitBodyMut::visit(&mut DynVisitor::new_mut::<T>(f), self);
    }
}

/// Ast and body visitor that uses dynamic dispatch to call the provided function on the visited
/// values of the right type.
#[derive(Visitor)]
pub struct DynVisitor<F> {
    enter: F,
}
impl DynVisitor<()> {
    pub fn new_shared<T: Any>(mut f: impl FnMut(&T)) -> DynVisitor<impl FnMut(&dyn Any)> {
        let enter = move |x: &dyn Any| {
            if let Some(x) = x.downcast_ref::<T>() {
                f(x);
            }
        };
        DynVisitor { enter }
    }
    pub fn new_mut<T: Any>(mut f: impl FnMut(&mut T)) -> DynVisitor<impl FnMut(&mut dyn Any)> {
        let enter = move |x: &mut dyn Any| {
            if let Some(x) = x.downcast_mut::<T>() {
                f(x);
            }
        };
        DynVisitor { enter }
    }
}
impl<F> VisitAst for DynVisitor<F>
where
    F: FnMut(&dyn Any),
{
    fn visit<T: AstVisitable>(&mut self, x: &T) -> ControlFlow<Self::Break> {
        (self.enter)(x);
        x.drive(self)?;
        Continue(())
    }
}
impl<F> VisitAstMut for DynVisitor<F>
where
    F: FnMut(&mut dyn Any),
{
    fn visit<T: AstVisitable>(&mut self, x: &mut T) -> ControlFlow<Self::Break> {
        (self.enter)(x);
        x.drive_mut(self)?;
        Continue(())
    }
}
impl<F> VisitBody for DynVisitor<F>
where
    F: FnMut(&dyn Any),
{
    fn visit<T: BodyVisitable>(&mut self, x: &T) -> ControlFlow<Self::Break> {
        (self.enter)(x);
        x.drive_body(self)?;
        Continue(())
    }
}
impl<F> VisitBodyMut for DynVisitor<F>
where
    F: FnMut(&mut dyn Any),
{
    fn visit<T: BodyVisitable>(&mut self, x: &mut T) -> ControlFlow<Self::Break> {
        (self.enter)(x);
        x.drive_body_mut(self)?;
        Continue(())
    }
}

pub use wrappers::*;
mod wrappers {
    //! This module defines a bunch of visitor wrappers, in the model described in the `derive_generic_visitor` crate.
    //! Each such wrapper is a non-recursive visitor; the only thing it does is that its `.visit()`
    //! method calls into the appropriate `visit_foo` of the wrapper, then continues visiting with
    //! the wrapped visitor.
    //!
    //! To use such a wrapper, just override the `visit` method of your visitor to call
    //! `TheWrapper::new(self).visit(x)`. This will integrate the wrapper into the normal behavior of
    //! your visitor.
    //!
    //! Each wrapper interacts with its wrapped visitor via a trait. To be able to use several
    //! wrappers at once, they must implement the wrapper-specific trait themselves and forward to
    //! their wrappee visitor. It's a bit annoying as that potentially requires N^2 impls. I don't
    //! know of a better design.
    use std::mem;

    use crate::ast::*;
    use derive_generic_visitor::*;

    /// Struct that we use to be able to use our visitor wrappers with each other to share
    /// functionality, while still making the wrappers composable. We can implement e.g.
    /// `VisitorWithItem for DontLeakImplDetails<Wrapper<V>>` while still retaining the capacity to
    /// implement `impl<V: VisitorWithItem> VisitorWithItem for Wrapper<V>` that forwards to the
    /// inner visitor.
    #[repr(transparent)]
    pub struct DontLeakImplDetails<V>(V);

    impl<V> DontLeakImplDetails<V> {
        pub fn new(v: &mut V) -> &mut Self {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(v) }
        }
        pub fn inner(&mut self) -> &mut V {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(self) }
        }
    }

    impl<V: Visitor> Visitor for DontLeakImplDetails<V> {
        type Break = V::Break;
    }
    impl<V: VisitAst> VisitAst for DontLeakImplDetails<V> {
        /// Just forward to the wrapped visitor.
        fn visit_inner<T>(&mut self, x: &T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive(self.inner())
        }
    }
    impl<V: VisitAstMut> VisitAstMut for DontLeakImplDetails<V> {
        /// Just forward to the wrapped visitor.
        fn visit_inner<T>(&mut self, x: &mut T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive_mut(self.inner())
        }
    }

    /// Visitor wrapper that tracks the depth of binders. To use it, make a visitor that implements
    /// `VisitorWithBinderDepth` and override its `visit` function as follows:
    /// ```ignore
    /// impl VisitAst for MyVisitor {
    ///     fn visit<'a, T: AstVisitable>(&'a mut self, x: &T) -> ControlFlow<Self::Break> {
    ///         VisitWithBinderDepth::new(self).visit(x)
    ///     }
    ///     ...
    /// }
    /// ```
    #[repr(transparent)]
    pub struct VisitWithBinderDepth<V>(V);

    impl<V: VisitorWithBinderDepth> VisitWithBinderDepth<V> {
        pub fn new(v: &mut V) -> &mut Self {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(v) }
        }
        pub fn inner(&mut self) -> &mut V {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(self) }
        }
    }

    pub trait VisitorWithBinderDepth {
        fn binder_depth_mut(&mut self) -> &mut DeBruijnId;
    }

    impl<V: Visitor> Visitor for VisitWithBinderDepth<V> {
        type Break = V::Break;
    }
    impl<V: VisitAst + VisitorWithBinderDepth> VisitAst for VisitWithBinderDepth<V> {
        fn visit_inner<T>(&mut self, x: &T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive(self.inner())
        }
        fn enter_region_binder<T: AstVisitable>(&mut self, _: &RegionBinder<T>) {
            let binder_depth = self.0.binder_depth_mut();
            *binder_depth = binder_depth.incr()
        }
        fn exit_region_binder<T: AstVisitable>(&mut self, _: &RegionBinder<T>) {
            let binder_depth = self.0.binder_depth_mut();
            *binder_depth = binder_depth.decr()
        }
        fn enter_binder<T: AstVisitable>(&mut self, _: &Binder<T>) {
            let binder_depth = self.0.binder_depth_mut();
            *binder_depth = binder_depth.incr()
        }
        fn exit_binder<T: AstVisitable>(&mut self, _: &Binder<T>) {
            let binder_depth = self.0.binder_depth_mut();
            *binder_depth = binder_depth.decr()
        }
    }
    impl<V: VisitAstMut + VisitorWithBinderDepth> VisitAstMut for VisitWithBinderDepth<V> {
        fn visit_inner<T>(&mut self, x: &mut T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive_mut(self.inner())
        }
        fn enter_region_binder<T: AstVisitable>(&mut self, _: &mut RegionBinder<T>) {
            let binder_depth = self.0.binder_depth_mut();
            *binder_depth = binder_depth.incr()
        }
        fn exit_region_binder<T: AstVisitable>(&mut self, _: &mut RegionBinder<T>) {
            let binder_depth = self.0.binder_depth_mut();
            *binder_depth = binder_depth.decr()
        }
        fn enter_binder<T: AstVisitable>(&mut self, _: &mut Binder<T>) {
            let binder_depth = self.0.binder_depth_mut();
            *binder_depth = binder_depth.incr()
        }
        fn exit_binder<T: AstVisitable>(&mut self, _: &mut Binder<T>) {
            let binder_depth = self.0.binder_depth_mut();
            *binder_depth = binder_depth.decr()
        }
    }

    /// Visitor wrapper that tracks the variance of the current position. To use it, make a visitor
    /// that implements [`VisitorWithVariance`] and delegate its `visit` method to this wrapper.
    pub struct VisitWithVariance<'a, 'ctx, V> {
        inner: &'a mut V,
        krate: &'ctx TranslatedCrate,
    }

    impl<'a, 'ctx, V: VisitorWithVariance> VisitWithVariance<'a, 'ctx, V> {
        pub fn new(inner: &'a mut V, krate: &'ctx TranslatedCrate) -> Self {
            Self { inner, krate }
        }
    }

    pub trait VisitorWithVariance {
        fn ambient_variance_mut(&mut self) -> &mut Variance;
    }

    impl<V: Visitor> Visitor for VisitWithVariance<'_, '_, V> {
        type Break = V::Break;
    }

    impl<V: VisitAst + VisitorWithVariance> VisitWithVariance<'_, '_, V> {
        fn with(
            &mut self,
            variance: Variance,
            f: impl FnOnce(&mut Self) -> ControlFlow<V::Break>,
        ) -> ControlFlow<V::Break> {
            let old = *self.inner.ambient_variance_mut();
            *self.inner.ambient_variance_mut() = Variance::compose(old, variance);
            let result = f(self);
            *self.inner.ambient_variance_mut() = old;
            result
        }

        fn visit_with<T: AstVisitable>(
            &mut self,
            variance: Variance,
            value: &T,
        ) -> ControlFlow<V::Break> {
            self.with(variance, |this| this.visit(value))
        }

        fn visit_inner_with(&mut self, variance: Variance, ty: &Ty) -> ControlFlow<V::Break> {
            self.with(variance, |this| this.visit_inner(ty))
        }
    }

    impl<V: VisitAst + VisitorWithVariance> VisitAst for VisitWithVariance<'_, '_, V> {
        fn visit_inner<T: AstVisitable>(&mut self, value: &T) -> ControlFlow<Self::Break> {
            value.drive(self.inner)
        }

        fn visit_ty(&mut self, ty: &Ty) -> ControlFlow<Self::Break> {
            match ty.kind() {
                TyKind::Ref(region, inner, kind) => {
                    self.visit(region)?;
                    match kind {
                        RefKind::Shared => self.visit(inner)?,
                        RefKind::Mut => self.visit_with(Variance::Invariant, inner)?,
                    }
                }
                TyKind::RawPtr(inner, RefKind::Shared) => self.visit(inner)?,
                TyKind::RawPtr(inner, RefKind::Mut) => {
                    self.visit_with(Variance::Invariant, inner)?;
                }
                TyKind::FnPtr(..)
                | TyKind::Adt(..)
                | TyKind::Array(..)
                | TyKind::Slice(..)
                | TyKind::Pattern(..) => {
                    self.visit_inner(ty)?;
                }
                TyKind::TraitType(..)
                | TyKind::DynTrait(..)
                | TyKind::FnDef(..)
                | TyKind::PtrMetadata(..) => {
                    self.visit_inner_with(Variance::Invariant, ty)?;
                }
                TyKind::TypeVar(..) | TyKind::Scalar(..) | TyKind::Never | TyKind::Error(..) => {}
            }
            Continue(())
        }

        fn visit_fun_sig(&mut self, sig: &FunSig) -> ControlFlow<Self::Break> {
            for input in &sig.inputs {
                self.visit_with(Variance::Contravariant, input)?;
            }
            self.visit(&sig.output)?;
            Continue(())
        }

        fn visit_type_decl_ref(&mut self, type_ref: &TypeDeclRef) -> ControlFlow<Self::Break> {
            if let Some(decl) = self.krate.type_decls.get(type_ref.id) {
                let params = &decl.generics;
                for (param, region) in params.regions.iter().zip(&type_ref.generics.regions) {
                    self.visit_with(param.variance, region)?;
                }
                for (param, ty) in params.types.iter().zip(&type_ref.generics.types) {
                    self.visit_with(param.variance, ty)?;
                }
            } else {
                self.visit_with(Variance::Covariant, &type_ref.generics.regions)?;
                self.visit_with(Variance::Covariant, &type_ref.generics.types)?;
            }
            Continue(())
        }
    }

    /// Visitor wrapper that adds item-generic `enter_item` and `exit_item` methods.
    #[repr(transparent)]
    pub struct VisitWithItem<V>(V);

    impl<V> VisitWithItem<V> {
        pub fn new(v: &mut V) -> &mut Self {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(v) }
        }
        pub fn inner(&mut self) -> &mut V {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(self) }
        }
    }

    pub trait VisitorWithItem: VisitAst {
        fn enter_item(&mut self, _item: ItemRef<'_>) {}
        fn exit_item(&mut self, _item: ItemRef<'_>) {}
        fn visit_item(&mut self, item: ItemRef<'_>) -> ControlFlow<Self::Break> {
            self.enter_item(item);
            item.drive(self)?;
            self.exit_item(item);
            Continue(())
        }
    }
    pub trait VisitorWithItemMut: VisitAstMut {
        fn enter_item(&mut self, _item: ItemRefMut<'_>) {}
        fn exit_item(&mut self, _item: ItemRefMut<'_>) {}
        fn visit_item(&mut self, mut item: ItemRefMut<'_>) -> ControlFlow<Self::Break> {
            self.enter_item(item.reborrow());
            item.drive_mut(self)?;
            self.exit_item(item);
            Continue(())
        }
    }

    impl<V: Visitor> Visitor for VisitWithItem<V> {
        type Break = V::Break;
    }
    impl<V: VisitAst + VisitorWithItem> VisitAst for VisitWithItem<V> {
        fn visit_inner<T>(&mut self, x: &T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive(self.inner())
        }
        fn visit_fun_decl(&mut self, x: &FunDecl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRef::Fun(x))
        }
        fn visit_type_decl(&mut self, x: &TypeDecl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRef::Type(x))
        }
        fn visit_global_decl(&mut self, x: &GlobalDecl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRef::Global(x))
        }
        fn visit_trait_decl(&mut self, x: &TraitDecl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRef::TraitDecl(x))
        }
        fn visit_trait_impl(&mut self, x: &TraitImpl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRef::TraitImpl(x))
        }
    }
    impl<V: VisitAstMut + VisitorWithItemMut> VisitAstMut for VisitWithItem<V> {
        fn visit_inner<T>(&mut self, x: &mut T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive_mut(self.inner())
        }
        fn visit_fun_decl(&mut self, x: &mut FunDecl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRefMut::Fun(x))
        }
        fn visit_type_decl(&mut self, x: &mut TypeDecl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRefMut::Type(x))
        }
        fn visit_global_decl(&mut self, x: &mut GlobalDecl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRefMut::Global(x))
        }
        fn visit_trait_decl(&mut self, x: &mut TraitDecl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRefMut::TraitDecl(x))
        }
        fn visit_trait_impl(&mut self, x: &mut TraitImpl) -> ControlFlow<Self::Break> {
            self.0.visit_item(ItemRefMut::TraitImpl(x))
        }
    }

    /// Visitor wrapper that catches references to top-level items.
    #[repr(transparent)]
    pub struct VisitWithItemRef<V>(V);

    impl<V> VisitWithItemRef<V> {
        pub fn new(v: &mut V) -> &mut Self {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(v) }
        }
        pub fn inner(&mut self) -> &mut V {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(self) }
        }
    }

    pub trait VisitorWithItemRef: VisitAst {
        fn enter_item_ref(&mut self, _item_id: ItemId, _args: &GenericArgs) {}
        fn exit_item_ref(&mut self, _item_id: ItemId, _args: &GenericArgs) {}
        fn visit_item_ref(
            &mut self,
            item_id: ItemId,
            args: &GenericArgs,
        ) -> ControlFlow<Self::Break> {
            self.enter_item_ref(item_id, args);
            self.visit_inner(args)?;
            self.exit_item_ref(item_id, args);
            Continue(())
        }
    }
    pub trait VisitorWithItemRefMut: VisitAstMut {
        fn enter_item_ref(&mut self, _item_id: ItemId, _args: &mut GenericArgs) {}
        fn exit_item_ref(&mut self, _item_id: ItemId, _args: &mut GenericArgs) {}
        fn visit_item_ref(
            &mut self,
            item_id: ItemId,
            args: &mut GenericArgs,
        ) -> ControlFlow<Self::Break> {
            self.enter_item_ref(item_id, args);
            self.visit_inner(args)?;
            self.exit_item_ref(item_id, args);
            Continue(())
        }
    }

    impl<V: Visitor> Visitor for VisitWithItemRef<V> {
        type Break = V::Break;
    }
    impl<V: VisitAst + VisitorWithItemRef> VisitAst for VisitWithItemRef<V> {
        fn visit_inner<T>(&mut self, x: &T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive(self.inner())
        }
        fn visit_type_decl_ref(&mut self, x: &TypeDeclRef) -> ControlFlow<Self::Break> {
            self.0.visit_item_ref(ItemId::Type(x.id), &x.generics)
        }
        fn visit_fun_decl_ref(&mut self, x: &FunDeclRef) -> ControlFlow<Self::Break> {
            self.0.visit_item_ref(ItemId::Fun(x.id), &x.generics)
        }
        fn visit_global_decl_ref(&mut self, x: &GlobalDeclRef) -> ControlFlow<Self::Break> {
            self.0.visit_item_ref(ItemId::Global(x.id), &x.generics)
        }
        fn visit_trait_decl_ref(&mut self, x: &TraitDeclRef) -> ControlFlow<Self::Break> {
            self.0.visit_item_ref(ItemId::TraitDecl(x.id), &x.generics)
        }
        fn visit_trait_impl_ref(&mut self, x: &TraitImplRef) -> ControlFlow<Self::Break> {
            self.0.visit_item_ref(ItemId::TraitImpl(x.id), &x.generics)
        }
        fn visit_fn_ptr(&mut self, x: &FnPtr) -> ControlFlow<Self::Break> {
            match x.kind.as_ref() {
                FnPtrKind::Fun(id) => self.0.visit_item_ref(ItemId::Fun(*id), &x.generics),
                FnPtrKind::Trait(..) => self.visit_inner(x),
            }
        }
    }
    impl<V: VisitAstMut + VisitorWithItemRefMut> VisitAstMut for VisitWithItemRef<V> {
        fn visit_inner<T>(&mut self, x: &mut T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive_mut(self.inner())
        }
        fn visit_type_decl_ref(&mut self, x: &mut TypeDeclRef) -> ControlFlow<Self::Break> {
            self.0.visit_item_ref(ItemId::Type(x.id), &mut x.generics)
        }
        fn visit_fun_decl_ref(&mut self, x: &mut FunDeclRef) -> ControlFlow<Self::Break> {
            self.0.visit_item_ref(ItemId::Fun(x.id), &mut x.generics)
        }
        fn visit_global_decl_ref(&mut self, x: &mut GlobalDeclRef) -> ControlFlow<Self::Break> {
            self.0.visit_item_ref(ItemId::Global(x.id), &mut x.generics)
        }
        fn visit_trait_decl_ref(&mut self, x: &mut TraitDeclRef) -> ControlFlow<Self::Break> {
            self.0
                .visit_item_ref(ItemId::TraitDecl(x.id), &mut x.generics)
        }
        fn visit_trait_impl_ref(&mut self, x: &mut TraitImplRef) -> ControlFlow<Self::Break> {
            self.0
                .visit_item_ref(ItemId::TraitImpl(x.id), &mut x.generics)
        }
        fn visit_fn_ptr(&mut self, x: &mut FnPtr) -> ControlFlow<Self::Break> {
            match x.kind.as_ref() {
                FnPtrKind::Fun(id) => self.0.visit_item_ref(ItemId::Fun(*id), &mut x.generics),
                FnPtrKind::Trait(..) => self.visit_inner(x),
            }
        }
    }

    /// Visitor wrapper that tracks the stack of binders seen so far. See [`VisitWithBinderDepth`] for how to use.
    #[repr(transparent)]
    pub struct VisitWithBinderStack<V>(V);

    impl<V: VisitorWithBinderStack> VisitWithBinderStack<V> {
        // Helper
        fn wrap(v: &mut V) -> &mut Self {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(v) }
        }
        pub fn new(v: &mut V) -> &mut VisitWithItem<DontLeakImplDetails<Self>> {
            // Use the `WithItem` wrapper to simplify the implementation of this wrapper. We use
            // `DontLeakImplDetails` to use the specific `VisitorWithItem` impl we care about
            // instead of the one that forwards to the `VisitorWithItem` of the containted `V`.
            VisitWithItem::new(DontLeakImplDetails::new(Self::wrap(v)))
        }
        pub fn inner(&mut self) -> &mut V {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(self) }
        }
    }

    pub trait VisitorWithBinderStack {
        fn binder_stack_mut(&mut self) -> &mut BindingStack<GenericParams>;
    }

    impl<V: VisitAst + VisitorWithBinderStack> VisitorWithItem
        for DontLeakImplDetails<VisitWithBinderStack<V>>
    {
        fn enter_item(&mut self, item: ItemRef<'_>) {
            self.0
                .0
                .binder_stack_mut()
                .push(item.generic_params().clone());
        }
        fn exit_item(&mut self, _item: ItemRef<'_>) {
            self.0.0.binder_stack_mut().pop();
        }
    }
    impl<V: VisitAstMut + VisitorWithBinderStack> VisitorWithItemMut
        for DontLeakImplDetails<VisitWithBinderStack<V>>
    {
        fn enter_item(&mut self, item: ItemRefMut<'_>) {
            self.0
                .0
                .binder_stack_mut()
                .push(item.as_ref().generic_params().clone());
        }
        fn exit_item(&mut self, _item: ItemRefMut<'_>) {
            self.0.0.binder_stack_mut().pop();
        }
    }

    impl<V: Visitor> Visitor for VisitWithBinderStack<V> {
        type Break = V::Break;
    }
    impl<V: VisitAst + VisitorWithBinderStack> VisitAst for VisitWithBinderStack<V> {
        fn visit_inner<T>(&mut self, x: &T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive(self.inner())
        }
        fn visit_binder<T: AstVisitable>(
            &mut self,
            binder: &Binder<T>,
        ) -> ControlFlow<Self::Break> {
            self.0.binder_stack_mut().push(binder.params.clone());
            let result = self.visit_inner(binder);
            self.0.binder_stack_mut().pop();
            result
        }
        fn visit_region_binder<T: AstVisitable>(
            &mut self,
            binder: &RegionBinder<T>,
        ) -> ControlFlow<Self::Break> {
            self.0.binder_stack_mut().push(binder.to_params());
            let result = self.visit_inner(binder);
            self.0.binder_stack_mut().pop();
            result
        }
    }
    impl<V: VisitAstMut + VisitorWithBinderStack> VisitAstMut for VisitWithBinderStack<V> {
        fn visit_inner<T>(&mut self, x: &mut T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive_mut(self.inner())
        }
        fn visit_binder<T: AstVisitable>(
            &mut self,
            binder: &mut Binder<T>,
        ) -> ControlFlow<Self::Break> {
            self.0.binder_stack_mut().push(binder.params.clone());
            let result = self.visit_inner(binder);
            self.0.binder_stack_mut().pop();
            result
        }
        fn visit_region_binder<T: AstVisitable>(
            &mut self,
            binder: &mut RegionBinder<T>,
        ) -> ControlFlow<Self::Break> {
            self.0.binder_stack_mut().push(binder.to_params());
            let result = self.visit_inner(binder);
            self.0.binder_stack_mut().pop();
            result
        }
    }

    /// Visitor wrapper that tracks the current span. See [`VisitWithBinderDepth`] for how to use.
    #[repr(transparent)]
    pub struct VisitWithSpan<V>(V);

    impl<V: VisitorWithSpan> VisitWithSpan<V> {
        // Helper
        fn wrap(v: &mut V) -> &mut Self {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(v) }
        }
        pub fn new(v: &mut V) -> &mut VisitWithItem<DontLeakImplDetails<Self>> {
            // Use the `WithItem` wrapper to simplify the implementation of this wrapper. We use
            // `DontLeakImplDetails` to use the specific `VisitorWithItem` impl we care about
            // instead of the one that forwards to the `VisitorWithItem` of the containted `V`.
            VisitWithItem::new(DontLeakImplDetails::new(Self::wrap(v)))
        }
        pub fn inner(&mut self) -> &mut V {
            // SAFETY: `repr(transparent)`
            unsafe { std::mem::transmute(self) }
        }
    }

    pub trait VisitorWithSpan {
        fn current_span(&mut self) -> &mut Span;
    }

    impl<V: VisitAst + VisitorWithSpan> VisitorWithItem for DontLeakImplDetails<VisitWithSpan<V>> {
        fn visit_item(&mut self, item: ItemRef<'_>) -> ControlFlow<Self::Break> {
            let old_span = mem::replace(self.0.0.current_span(), item.item_meta().span);
            item.drive(self)?;
            *self.0.0.current_span() = old_span;
            Continue(())
        }
    }
    impl<V: VisitAstMut + VisitorWithSpan> VisitorWithItemMut
        for DontLeakImplDetails<VisitWithSpan<V>>
    {
        fn visit_item(&mut self, mut item: ItemRefMut<'_>) -> ControlFlow<Self::Break> {
            let span = item.as_ref().item_meta().span;
            let old_span = mem::replace(self.0.0.current_span(), span);
            item.drive_mut(self)?;
            *self.0.0.current_span() = old_span;
            Continue(())
        }
    }

    impl<V: Visitor> Visitor for VisitWithSpan<V> {
        type Break = V::Break;
    }
    impl<V: VisitAst + VisitorWithSpan> VisitWithSpan<V> {
        fn visit_inner_track_span<T>(&mut self, x: &T, span: Span) -> ControlFlow<V::Break>
        where
            T: AstVisitable,
            T: for<'s> derive_generic_visitor::Drive<'s, AstVisitableWrapper<Self>>,
        {
            let old_span = mem::replace(self.0.current_span(), span);
            self.visit_inner(x)?;
            *self.0.current_span() = old_span;
            Continue(())
        }
    }
    impl<V: VisitAstMut + VisitorWithSpan> VisitWithSpan<V> {
        fn visit_inner_mut_track_span<T>(&mut self, x: &mut T, span: Span) -> ControlFlow<V::Break>
        where
            T: AstVisitable,
            T: for<'s> derive_generic_visitor::DriveMut<'s, AstVisitableWrapper<Self>>,
        {
            let old_span = mem::replace(self.0.current_span(), span);
            self.visit_inner(x)?;
            *self.0.current_span() = old_span;
            Continue(())
        }
    }
    impl<V: VisitAst + VisitorWithSpan> VisitAst for VisitWithSpan<V> {
        fn visit_inner<T>(&mut self, x: &T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive(self.inner())
        }
        fn visit_trait_param(&mut self, x: &TraitParam) -> ControlFlow<Self::Break> {
            match x.span {
                Some(span) => self.visit_inner_track_span(x, span),
                None => self.visit_inner(x),
            }
        }
        fn visit_ullbc_statement(&mut self, x: &ullbc_ast::Statement) -> ControlFlow<Self::Break> {
            self.visit_inner_track_span(x, x.span)
        }
        fn visit_ullbc_terminator(
            &mut self,
            x: &ullbc_ast::Terminator,
        ) -> ControlFlow<Self::Break> {
            self.visit_inner_track_span(x, x.span)
        }
        fn visit_llbc_statement(&mut self, x: &llbc_ast::Statement) -> ControlFlow<Self::Break> {
            self.visit_inner_track_span(x, x.span)
        }
        fn visit_llbc_block(&mut self, x: &llbc_ast::Block) -> ControlFlow<Self::Break> {
            self.visit_inner_track_span(x, x.span)
        }
    }
    impl<V: VisitAstMut + VisitorWithSpan> VisitAstMut for VisitWithSpan<V> {
        fn visit_inner<T>(&mut self, x: &mut T) -> ControlFlow<Self::Break>
        where
            T: AstVisitable,
        {
            x.drive_mut(self.inner())
        }
        fn visit_trait_param(&mut self, x: &mut TraitParam) -> ControlFlow<Self::Break> {
            match x.span {
                Some(span) => self.visit_inner_mut_track_span(x, span),
                None => self.visit_inner(x),
            }
        }
        fn visit_ullbc_statement(
            &mut self,
            x: &mut ullbc_ast::Statement,
        ) -> ControlFlow<Self::Break> {
            self.visit_inner_mut_track_span(x, x.span)
        }
        fn visit_ullbc_terminator(
            &mut self,
            x: &mut ullbc_ast::Terminator,
        ) -> ControlFlow<Self::Break> {
            self.visit_inner_mut_track_span(x, x.span)
        }
        fn visit_llbc_statement(
            &mut self,
            x: &mut llbc_ast::Statement,
        ) -> ControlFlow<Self::Break> {
            self.visit_inner_mut_track_span(x, x.span)
        }
        fn visit_llbc_block(&mut self, x: &mut llbc_ast::Block) -> ControlFlow<Self::Break> {
            self.visit_inner_mut_track_span(x, x.span)
        }
    }

    /// Combo impls to be able to use some wrappers together.
    impl<V: VisitorWithSpan> VisitorWithSpan for VisitWithBinderStack<V> {
        fn current_span(&mut self) -> &mut Span {
            self.0.current_span()
        }
    }
    impl<V: VisitorWithSpan> VisitorWithSpan for VisitWithItem<V> {
        fn current_span(&mut self) -> &mut Span {
            self.0.current_span()
        }
    }
    impl<V: VisitorWithSpan> VisitorWithSpan for DontLeakImplDetails<V> {
        fn current_span(&mut self) -> &mut Span {
            self.0.current_span()
        }
    }
    impl<V: VisitorWithBinderDepth> VisitorWithBinderDepth for VisitWithItemRef<V> {
        fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
            self.0.binder_depth_mut()
        }
    }
}

/// A cache for rewrites of hash-consed values.
pub struct HashConsMemo<K> {
    map: TypeMap<MemoMapper<K>>,
}

struct MemoMapper<K>(std::marker::PhantomData<K>);
impl<K: Hash + Eq + Mappable> Mapper for MemoMapper<K> {
    type Value<T: Mappable> = rustc_hash::FxHashMap<(HashConsed<T>, K), HashConsed<T>>;
}

impl<K> Default for HashConsMemo<K> {
    fn default() -> Self {
        Self {
            map: Default::default(),
        }
    }
}

impl<K: Hash + Eq + Mappable> HashConsMemo<K> {
    pub fn get<T: HashConsable>(&mut self, x: HashConsed<T>, key: K) -> Option<HashConsed<T>> {
        self.map.or_default::<T>().get(&(x, key)).cloned()
    }
    pub fn insert<T: HashConsable>(&mut self, x: HashConsed<T>, key: K, new: HashConsed<T>) {
        self.map.or_default::<T>().insert((x, key), new);
    }
}

/// A visitor that memoizes its rewrites of hash-consed values. It has two pieces of state: `imm`,
/// which is immutable and shared across the visit (exposed via `Deref`), and `state`, which is
/// mutable. The memo is cached by the value, and `state`; this means `state` can't have side
/// effects, as those won't occur on visits that get replayed from the cache!
///
/// Additionally, closed values ([`TypeInfo::is_closed`]) are memoized ignoring `state`. This means
/// we implicitly expect `state` to only be used to model the environment of an item.
///
/// To use it, implement `VisitAstMut` for `MemoizedVisitor<YourImm, YourState>` and make it visit
/// hash-consed values with `visit_memoized` (see `remove_unused_clauses` for an example):
/// ```ignore,rs
/// impl VisitAstMut for MemoizedVisitor<MyImm, MyState> {
///     fn visit_with_cached_type_info<T: AstVisitable + HashConsable>(
///         &mut self,
///         x: &mut HashConsed<WithCachedTypeInfo<T>>,
///     ) -> ControlFlow<Self::Break> {
///         self.visit_memoized(x)
///     }
///     ...
/// }
/// ```
pub struct MemoizedVisitor<I, S> {
    imm: I,
    pub state: S,
    memo: HashConsMemo<Option<S>>,
}

impl<I, S> MemoizedVisitor<I, S> {
    pub fn new(imm: I, state: S) -> Self {
        Self {
            imm,
            state,
            memo: Default::default(),
        }
    }
}

// Hide `imm` behind `Deref` so that it can't be mutated.
impl<I, S> std::ops::Deref for MemoizedVisitor<I, S> {
    type Target = I;
    fn deref(&self) -> &I {
        &self.imm
    }
}

// We don't support breaking, so that it is explicit in intent and clients don't have to guess what
// we do on breaks. Some passes may use it for error propagation, which shouldn't be cached anyways.
impl<I, S> Visitor for MemoizedVisitor<I, S> {
    type Break = Infallible;
}

impl<I, S: Clone + Hash + Eq + Mappable> MemoizedVisitor<I, S>
where
    Self: VisitAstMut,
{
    /// Visit `x`, or reuse the result of a previous visit of the same value in the same state.
    pub fn visit_memoized<T: AstVisitable + HashConsable>(
        &mut self,
        x: &mut HashConsed<WithCachedTypeInfo<T>>,
    ) -> ControlFlow<<Self as Visitor>::Break> {
        let key = (!x.type_info().is_closed()).then(|| self.state.clone());
        if let Some(new) = self.memo.get(x.clone(), key.clone()) {
            *x = new;
            return Continue(());
        }
        let old = x.clone();
        // We don't memoize breaks, as some passes use it for error propagation.
        // Namely, `StackDepthLimitExceeded` in `expand_associated_types`.
        self.visit_inner(x)?;
        self.memo.insert(old, key, x.clone());
        Continue(())
    }
}

/// A visitor that only memoizes rewrites of closed hash-consed values ([`TypeInfo::is_closed`]),
/// unlike [`MemoizedVisitor`] which also supports non-closed values. **It carries arbitrary mutable
/// state, but rewrites of closed values cannot depend on it!**
///
/// This is meant to be a simpler and easier to use interface for these cases, to avoid having to
/// do an interior-mutability dance + checking whether values are closed + copying memos around.
///
/// To use it, the visitor should store a `HashConsMemo<()>` to memoize values, and visit
/// hash-consed values with `visit_closed_memoized` (see `remove_adt_clauses` for an example):
/// ```ignore,rs
/// impl VisitorWithClosedMemo for MyVisitor<'_> {
///     fn closed_memo(&mut self) -> &mut HashConsMemo<()> {
///         self.memo
///     }
/// }
/// impl VisitAstMut for MyVisitor<'_> {
///     fn visit_with_cached_type_info<T: AstVisitable + HashConsable>(
///         &mut self,
///         x: &mut HashConsed<WithCachedTypeInfo<T>>,
///     ) -> ControlFlow<Self::Break> {
///         self.visit_closed_memoized(x)
///     }
/// }
/// ```
pub trait VisitorWithClosedMemo: VisitAstMut {
    /// Give access to the stored memoization map.
    fn closed_memo(&mut self) -> &mut HashConsMemo<()>;

    /// Visit `x`, or reuse the result of a previous visit of the same value if it is closed.
    fn visit_closed_memoized<T: AstVisitable + HashConsable>(
        &mut self,
        x: &mut HashConsed<WithCachedTypeInfo<T>>,
    ) -> ControlFlow<Self::Break> {
        if !x.type_info().is_closed() {
            return self.visit_inner(x);
        }
        if let Some(new) = self.closed_memo().get(x.clone(), ()) {
            *x = new;
            return Continue(());
        }
        let old = x.clone();
        // We don't memoize breaks, as some passes use it for error propagation.
        // Namely, `StackDepthLimitExceeded` in `expand_associated_types`.
        self.visit_inner(x)?;
        self.closed_memo().insert(old, (), x.clone());
        Continue(())
    }
}
