use crate::frontend::prelude::*;

use rustc_middle::ty;

sinto_reexport!(rustc_abi::Align);

/// Reflects [`ty::util::Discr`]
#[derive(Debug, Clone, AdtInto)]
#[args(< S: UnderOwnerState<'tcx>>, from: ty::util::Discr<'tcx>, state: S as gstate)]
pub struct DiscriminantValue<'tcx> {
    pub val: u128,
    pub ty: Ty<'tcx>,
}

impl<'tcx, S: UnderOwnerState<'tcx>> SInto<S, AdtKind> for ty::AdtKind {
    fn sinto(&self, _s: &S) -> AdtKind {
        match self {
            ty::AdtKind::Struct => AdtKind::Struct,
            ty::AdtKind::Union => AdtKind::Union,
            ty::AdtKind::Enum => AdtKind::Enum,
        }
    }
}

/// Reflects [`rustc_abi::ReprOptions`].
#[derive(Debug, Clone, AdtInto)]
#[args(< S: UnderOwnerState<'tcx>>, from: rustc_abi::ReprOptions, state: S as s)]
pub struct ReprOptions<'tcx> {
    /// Whether an explicit integer representation was specified.
    #[value(self.int.is_some())]
    pub int_specified: bool,
    /// The actual discriminant type resulting from the representation options.
    #[value({
        use rustc_middle::ty::util::IntTypeExt;
        self.discr_type().to_ty(s.base().tcx).sinto(s)
    })]
    pub typ: Ty<'tcx>,
    pub align: Option<Align>,
    pub pack: Option<Align>,
    #[value(ReprFlags { is_c: self.c(), is_transparent: self.transparent(), is_simd: self.simd() })]
    pub flags: ReprFlags,
}

/// The representation flags without the ones irrelevant outside of rustc.
#[derive(Debug, Default, Clone)]
pub struct ReprFlags {
    pub is_c: bool,
    pub is_transparent: bool,
    pub is_simd: bool,
}
