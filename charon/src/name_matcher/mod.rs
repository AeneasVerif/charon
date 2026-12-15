use std::cmp::Ordering;

use serde::{Deserialize, Serialize};

use crate::{ast::*, formatter::IntoFormatter, pretty::Pretty};

mod parser;

pub use Pattern as NamePattern;

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Pattern {
    pub elems: Vec<PatElem>,
}

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PatElem {
    /// An identifier, optionally with generic arguments. E.g. `std` or `Box<_>`.
    Ident {
        name: String,
        generics: Vec<PatTy>,
        /// For pretty-printing only: whether this is the name of a trait.
        is_trait: bool,
    },
    /// An inherent or trait implementation block. For inherent impls, the pattern matches the
    /// implemented type. For traits, it matches the trait and the implemented type is the first
    /// element of the pattern generics.
    Impl(Box<Pattern>),
    /// A `*` or `_`.
    Glob,
}

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PatTy {
    /// A path, like `my_crate::foo::Type<_, usize>`
    Pat(Pattern),
    /// `&T`, `&mut T`
    Ref(RefKind, Box<Self>),
    /// `(A, B, ..)`
    Tuple(Vec<Self>),
}

impl Pattern {
    pub fn parse(i: &str) -> Result<Self, nom::error::Error<String>> {
        use std::str::FromStr;
        Self::from_str(i)
    }
    /// Construct a pattern that matches all the impls for that trait.
    pub fn impl_for(trait_pat: Self) -> Self {
        Pattern {
            elems: vec![PatElem::Impl(Box::new(trait_pat))],
        }
    }

    fn len(&self) -> usize {
        self.elems.len()
    }

    pub fn matches(&self, ctx: &TranslatedCrate, name: &Name) -> bool {
        self.matches_with_generics(ctx, name, None)
    }

    pub fn matches_item(&self, ctx: &TranslatedCrate, item: ItemRef<'_>) -> bool {
        let generics = item.identity_args();
        let name = &item.item_meta().name;
        self.matches_with_generics(ctx, name, Some(&generics))
    }

    pub fn matches_with_generics(
        &self,
        ctx: &TranslatedCrate,
        name: &Name,
        args: Option<&GenericArgs>,
    ) -> bool {
        let elems: Vec<_> = name.elems().collect();
        let mut scrutinee_elems = elems.as_slice();
        let instantiated_args: Option<GenericArgs>;
        let mut args: Option<&GenericArgs> = args;
        if let [prefix @ .., PathElem::Instantiated(instantiation)] = scrutinee_elems {
            // An `Instantiated` suffix is appended when the generics of an item are modified; it
            // records the map from the new generics to the old ones.
            instantiated_args = match args {
                None => None,
                Some(args) if instantiation.params.is_empty() => {
                    // HACK: Monomorphization doesn't handle late-bound regions properly, so we
                    // append them here manually.
                    assert!(
                        args.len() == args.regions.len(),
                        "In pattern \"{}\" matching against name \"{}\": we have both monomorphized generics {} and regular generics {}",
                        self,
                        name.with_ctx(&ctx.into_fmt()),
                        instantiation.skip_binder.with_ctx(&ctx.into_fmt()),
                        args.with_ctx(&ctx.into_fmt())
                    );
                    // We can ignore the binder because binding levels shouldn't affect matching.
                    let mut mono_args = instantiation.skip_binder.clone();
                    mono_args.regions.extend(args.regions.iter().cloned());
                    Some(mono_args)
                }
                Some(args) => {
                    assert!(
                        generic_args_match_params(&instantiation.params, args),
                        "In pattern \"{}\" matching against name \"{}\": the instantiated item generics {} do not match the item parameters",
                        self,
                        name.with_ctx(&ctx.into_fmt()),
                        args.with_ctx(&ctx.into_fmt())
                    );
                    Some(instantiation.as_ref().clone().apply(args))
                }
            };
            args = instantiated_args.as_ref();
            scrutinee_elems = prefix;
        };
        // Patterns that start with an impl block match that impl block anywhere. A name can contain
        // several impls (e.g. the `Fn*` impls of a closure defined in a trait method), so we try
        // each one as a starting point.
        if let Some(PatElem::Impl(_)) = self.elems.first() {
            for (i, elem) in scrutinee_elems.iter().enumerate() {
                if elem.is_impl() && self.matches_prefix(ctx, &scrutinee_elems[i..], args) {
                    return true;
                }
            }
            return false;
        }
        self.matches_prefix(ctx, scrutinee_elems, args)
    }

    /// Whether the pattern matches a prefix of these elements.
    fn matches_prefix(
        &self,
        ctx: &TranslatedCrate,
        scrutinee_elems: &[&PathElem],
        args: Option<&GenericArgs>,
    ) -> bool {
        // The pattern is longer than the scrutinee; they don't match.
        if self.elems.len() > scrutinee_elems.len() {
            return false;
        }
        // The pattern is shorter or equal to the scrutinee: it matches if their shared
        // prefix matches.
        let same_length = self.elems.len() == scrutinee_elems.len();
        for (i, pat) in self.elems.iter().enumerate() {
            let is_last = same_length && i + 1 == self.elems.len();
            let args = if is_last { args } else { None };
            if !pat.matches_with_generics(ctx, scrutinee_elems[i], args) {
                return false;
            }
        }
        true
    }

    pub fn matches_ty(&self, ctx: &TranslatedCrate, ty: &Ty) -> bool {
        if let [PatElem::Glob] = self.elems.as_slice() {
            return true;
        }
        match ty.kind() {
            TyKind::Adt(tref) => {
                let type_name = ctx.item_name(tref.id);
                self.matches_with_generics(ctx, type_name, Some(&tref.generics))
            }
            TyKind::Array(ty, len, _) => {
                let type_name = Name::from_path(&["Array"]);
                let args = GenericArgs {
                    regions: [].into(),
                    types: [ty.clone()].into(),
                    const_generics: [len.clone()].into(),
                    trait_refs: [].into(),
                };
                self.matches_with_generics(ctx, &type_name, Some(&args))
            }
            TyKind::Slice(ty, _) => {
                let type_name = Name::from_path(&["Slice"]);
                let args = GenericArgs {
                    regions: [].into(),
                    types: [ty.clone()].into(),
                    const_generics: [].into(),
                    trait_refs: [].into(),
                };
                self.matches_with_generics(ctx, &type_name, Some(&args))
            }
            TyKind::Pattern(ty, _) => self.matches_ty(ctx, ty),
            TyKind::Scalar(ty) => matches!(
                self.elems.as_slice(),
                [PatElem::Ident { name, generics, .. }]
                    if generics.is_empty() && name == &ty.to_string()
            ),
            TyKind::TypeVar(..)
            | TyKind::Never
            | TyKind::Ref(..)
            | TyKind::RawPtr(..)
            | TyKind::TraitType(..)
            | TyKind::DynTrait(..)
            | TyKind::FnPtr(..)
            | TyKind::FnDef(..)
            | TyKind::PtrMetadata(..)
            | TyKind::Error(..) => false,
        }
    }

    pub fn matches_const(&self, _ctx: &TranslatedCrate, _c: &ConstantExpr) -> bool {
        if let [PatElem::Glob] = self.elems.as_slice() {
            return true;
        }
        todo!("non-trivial const generics patterns aren't implemented")
    }

    /// Compares two patterns that match the same name, in terms of precision. A pattern that is
    /// fully included in another (i.e. matches a subset of values) is considered "less precise".
    /// Returns nonsense if the patterns don't match the same name.
    pub fn compare(&self, other: &Self) -> Ordering {
        use Ordering::*;
        use PatElem::*;
        match self.len().cmp(&other.len()) {
            o @ (Less | Greater) => return o,
            _ if self.len() == 0 => return Equal,
            Equal => {}
        }
        match (self.elems.last().unwrap(), other.elems.last().unwrap()) {
            (Glob, Glob) => Equal,
            (Glob, _) => Less,
            (_, Glob) => Greater,
            // TODO: compare precision of the generics.
            _ => Equal,
        }
    }
}

fn generic_args_match_params(params: &GenericParams, args: &GenericArgs) -> bool {
    params.regions.len() == args.regions.len()
        && params.types.len() == args.types.len()
        && params.const_generics.len() == args.const_generics.len()
        && params.trait_clauses.len() == args.trait_refs.len()
}

/// Orders patterns by precision: the maximal pattern is the most precise. COmparing patterns only
/// makes sense if they match the same name.
impl Ord for Pattern {
    fn cmp(&self, other: &Self) -> Ordering {
        self.compare(other)
    }
}
impl PartialOrd for Pattern {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PatElem {
    fn matches_with_generics(
        &self,
        ctx: &TranslatedCrate,
        elem: &PathElem,
        args: Option<&GenericArgs>,
    ) -> bool {
        match (self, elem) {
            (PatElem::Glob, _) => true,
            (
                PatElem::Ident {
                    name: pat_ident,
                    generics,
                    ..
                },
                PathElem::Ident(ident, _),
            ) => {
                // `crate` is a special keyword that referes to the current crate.
                let same_ident =
                    pat_ident == ident || (pat_ident == "crate" && ident == &ctx.crate_name);
                same_ident && PatTy::matches_generics(ctx, generics, args)
            }
            (
                PatElem::Ident {
                    name: pat_ident,
                    generics,
                    ..
                },
                PathElem::Builtin(builtin, _),
            ) => {
                !builtin.is_tuple()
                    && pat_ident == builtin.ident()
                    && PatTy::matches_generics(ctx, generics, args)
            }
            (PatElem::Impl(pat), PathElem::Impl(ImplElem::Ty(impl_ty))) => {
                pat.matches_ty(ctx, &impl_ty.skip_binder)
            }
            (PatElem::Impl(pat), PathElem::Impl(ImplElem::Trait { impl_trait, .. })) => {
                let impl_trait = &impl_trait.skip_binder;
                let trait_name = ctx.item_name(impl_trait.id);
                pat.matches_with_generics(ctx, trait_name, Some(&impl_trait.generics))
            }
            _ => false,
        }
    }
}

impl PatTy {
    pub fn matches_generics(
        ctx: &TranslatedCrate,
        pats: &[Self],
        generics: Option<&GenericArgs>,
    ) -> bool {
        let Some(generics) = generics else {
            // If we'r ematching on a plain name without generics info, we ignore pattern generics.
            return true;
        };
        if pats.is_empty() {
            // If no generics are provided, this counts as a match.
            return true;
        }
        // We don't include regions in patterns.
        if pats.len() != generics.types.len() + generics.const_generics.len() {
            return false;
        }
        let (type_pats, const_pats) = pats.split_at(generics.types.len());
        let types_match = generics
            .types
            .iter()
            .zip(type_pats)
            .all(|(ty, pat)| pat.matches_ty(ctx, ty));
        let consts_match = generics
            .const_generics
            .iter()
            .zip(const_pats)
            .all(|(c, pat)| pat.matches_const(ctx, c));
        types_match && consts_match
    }

    pub fn matches_ty(&self, ctx: &TranslatedCrate, ty: &Ty) -> bool {
        match (self, ty.kind()) {
            (PatTy::Pat(p), _) => p.matches_ty(ctx, ty),
            (PatTy::Ref(pat_mtbl, p_ty), TyKind::Ref(_, ty, ty_mtbl)) => {
                pat_mtbl == ty_mtbl && p_ty.matches_ty(ctx, ty)
            }
            (PatTy::Tuple(pats), TyKind::Adt(tref)) if tref.is_tuple() => {
                let fields = ty.as_tuple_fields(ctx);
                pats.len() == fields.len()
                    && pats
                        .iter()
                        .zip(&fields)
                        .all(|(pat, ty)| pat.matches_ty(ctx, ty))
            }
            _ => false,
        }
    }

    pub fn matches_const(&self, ctx: &TranslatedCrate, c: &ConstantExpr) -> bool {
        match self {
            PatTy::Pat(p) => p.matches_const(ctx, c),
            PatTy::Ref(..) | PatTy::Tuple(..) => false,
        }
    }
}

#[test]
fn test_compare() {
    use Ordering::*;
    let tests = [
        ("_", Less, "crate"),
        ("crate::_", Less, "crate::foo"),
        ("crate::foo", Less, "crate::foo::_"),
    ];
    for (x, o, y) in tests {
        let x = Pattern::parse(x).unwrap();
        let y = Pattern::parse(y).unwrap();
        assert_eq!(x.compare(&y), o);
    }
}
