use rustc_hash::FxHashMap as HashMap;
use std::collections::hash_map::Entry;

use crate::ast::*;

use crate::transform::{TransformCtx, ctx::TransformPass};

enum FoundName {
    Unique { long: Name, ids: Vec<ItemId> },
    Multiple,
}

fn register_short_name_candidate(
    short_names: &mut HashMap<PathElem, FoundName>,
    short: PathElem,
    long: Name,
    id: ItemId,
) {
    match short_names.entry(short) {
        Entry::Occupied(mut e) => match e.get_mut() {
            FoundName::Unique {
                long: found_long,
                ids,
            } => {
                if *found_long == long {
                    ids.push(id)
                } else {
                    e.insert(FoundName::Multiple);
                }
            }
            FoundName::Multiple => {}
        },
        Entry::Vacant(e) => {
            e.insert(FoundName::Unique {
                long,
                ids: vec![id],
            });
        }
    }
}

pub struct Transform;
impl TransformPass for Transform {
    fn transform_ctx(&self, ctx: &mut TransformCtx) {
        let krate = &ctx.translated;
        let mut new_short_names = SeqHashMap::default();
        let mut short_names: HashMap<PathElem, FoundName> = Default::default();
        for (id, name) in krate.all_item_names() {
            if krate.not_translated_reason(id) == Some(&NotTranslatedReason::Removed) {
                continue;
            }
            let mut long = name.clone();
            // Trait impls are sufficiently unique information, so truncate starting from the
            // rightmost impl.
            let elems: Vec<_> = name.elems().collect();
            if let Some((i, _)) = elems
                .iter()
                .enumerate()
                .rfind(|(_, elem)| matches!(elem, PathElem::Impl(ImplElem::Trait { .. })))
            {
                long = elems[i..].iter().copied().cloned().collect();
                new_short_names.insert(id, long.clone());
            }

            let long = long.uninstantiated().clone();
            // Ignoring monomorphizations and disambiguators, if a name is the only one to end with
            // a given suffix, we accumulate the ids of all the items with that name (there may be
            // several thanks to monomorphizations).
            let candidate = match long.last() {
                Some(PathElem::Ident(ident, _)) => {
                    Some(PathElem::Ident(*ident, Disambiguator::ZERO))
                }
                // Tuples and `str` are excluded: those are types with a syntax of their own.
                Some(PathElem::Builtin(builtin, _)) if !builtin.is_tuple() && !builtin.is_str() => {
                    Some(PathElem::Builtin(*builtin, Disambiguator::ZERO))
                }
                Some(PathElem::Impl(ImplElem::Trait {
                    impl_trait,
                    is_negative,
                    ..
                })) if long.len() == 1 => {
                    trait_impl_short_name(krate, &impl_trait.skip_binder, *is_negative)
                        .map(|short| PathElem::Ident(short.into(), Disambiguator::ZERO))
                }

                _ => None,
            };
            if let Some(short) = candidate {
                register_short_name_candidate(&mut short_names, short, long, id);
            }
        }

        for (short, found) in short_names {
            if let FoundName::Unique { ids, .. } = found {
                for id in ids {
                    let mut short_name = Name::default();
                    short_name.push(short.clone());
                    if let Some(mono @ PathElem::Instantiated(..)) = krate.item_name(id).last() {
                        short_name.push(mono.clone());
                    }
                    new_short_names.insert(id, short_name);
                }
            }
        }
        ctx.translated.short_names = new_short_names;
    }
}

fn trait_impl_short_name(
    krate: &TranslatedCrate,
    impl_trait: &TraitDeclRef,
    is_negative: bool,
) -> Option<String> {
    fn args_to_idents(krate: &TranslatedCrate, generics: &GenericArgs) -> Vec<String> {
        generics
            .types
            .iter()
            .filter_map(|t| ty_to_idents(krate, t))
            .collect()
    }

    fn ty_to_idents(krate: &TranslatedCrate, ty: &Ty) -> Option<String> {
        Some(match ty.kind() {
            TyKind::Scalar(scalar) => scalar.to_string(),
            TyKind::Slice(..) => "slice".to_owned(),
            TyKind::Array(..) => "array".to_owned(),
            TyKind::Ref(_, _, RefKind::Shared) => "ref".to_owned(),
            TyKind::Ref(_, _, RefKind::Mut) => "ref_mut".to_owned(),
            TyKind::Adt(tref) => item_to_ident(krate, ItemId::Type(tref.id))?,
            _ => return None,
        })
    }

    fn item_to_ident(krate: &TranslatedCrate, id: ItemId) -> Option<String> {
        Some(krate.item_name(id).short_str()?.to_owned())
    }

    let (self_ty, partial_trait_ref) = impl_trait.split_self();
    let self_ty = self_ty.as_ref()?;

    let mut candidate = vec!["impl".to_owned()];
    if is_negative {
        candidate.push("not".to_owned());
    }
    candidate.push(item_to_ident(krate, impl_trait.id.into())?);
    candidate.extend(args_to_idents(krate, &partial_trait_ref.generics));
    candidate.push("for".to_owned());
    candidate.push(if let TyKind::TypeVar(_) = self_ty.kind() {
        "T".to_string()
    } else {
        ty_to_idents(krate, self_ty)?
    });
    if let TyKind::Adt(tref) = self_ty.kind() {
        candidate.extend(args_to_idents(krate, &tref.generics));
    };
    Some(candidate.join("_"))
}
