//! Trait impls that rustc considers to exist but doesn't give a `DefId` to.
use std::assert_matches;

use crate::hax::prelude::*;

/// Identifies a built-in trait impl that has no `DefId` in rustc.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VirtualImplId {
    /// The item whose type implements the trait.
    pub self_item: DefId,
    /// The implemented trait.
    pub trait_: VirtualTrait,
}

impl VirtualImplId {
    pub fn new(self_item: DefId, trait_: VirtualTrait) -> Self {
        // TODO(virtual_impl): remove this once we add more traits.
        assert_matches!(
            trait_,
            VirtualTrait::FnOnce | VirtualTrait::FnMut | VirtualTrait::Fn,
            "only `Fn*` impls get a `DefId` for now"
        );
        Self { self_item, trait_ }
    }

    /// The `DefId` of the impl.
    pub fn impl_def_id<'tcx>(&self, s: &impl BaseState<'tcx>) -> DefId {
        DefIdContents {
            base: DefIdBase::VirtualImpl(self.clone()),
            kind: DefKind::Impl { of_trait: true },
        }
        .make_def_id(s)
    }

    /// The `DefId` of the (only) method of the impl.
    pub fn method_def_id<'tcx>(&self, s: &impl BaseState<'tcx>) -> DefId {
        DefIdContents {
            base: DefIdBase::VirtualAssocFn(self.clone()),
            kind: DefKind::AssocFn,
        }
        .make_def_id(s)
    }

    /// The name of the method of the impl.
    // TODO(virtual_impl): this should be removed, rustc can do this for us.
    pub fn method_name(&self) -> &'static str {
        match self.trait_ {
            VirtualTrait::FnOnce => "call_once",
            VirtualTrait::FnMut => "call_mut",
            VirtualTrait::Fn => "call",
            VirtualTrait::Destruct => unreachable!(),
        }
    }
}
