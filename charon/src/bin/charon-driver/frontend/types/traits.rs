use crate::frontend::prelude::*;

use rustc_middle::ty;

sinto_reexport!(
    ty::AssocKind,
    ty::AssocConstData,
    ty::AssocTypeData,
    ty::ImplTraitInTraitData
);

/// Reflects [`ty::TraitRef`]
/// Contains the def_id and arguments passed to the trait. The first type argument is the `Self`
/// type. The trait proofs are the _required_ predicate for this trait; currently they are always
/// empty because we consider all trait predicates as implied.
/// `self.in_trait` is always `None` because a trait can't be associated to another one.
pub type TraitRef<'tcx> = ItemRef<'tcx>;

impl<'tcx, S: UnderOwnerState<'tcx>> SInto<S, TraitRef<'tcx>> for ty::TraitRef<'tcx> {
    fn sinto(&self, s: &S) -> TraitRef<'tcx> {
        translate_item_ref(s, self.def_id, self.args)
    }
}
