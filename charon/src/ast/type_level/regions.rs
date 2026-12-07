use crate::ast::*;
use derive_generic_visitor::*;
use enum_as_inner::EnumAsInner;
use serde_state::{DeserializeState, SerializeState};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(state_implements = DedupSerializerState)] // Avoid corecursive impls due to perfect derive
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("R"))]
pub enum Region {
    /// Region variable. See `DeBruijnVar` for details.
    Var(RegionDbVar),
    /// The longest lifetime outlived by `T`. `'llo<T>: 'a` is equivalent to `T: 'a` for all `'a`.
    Llo(Ty),
    /// The longest lifetime outlived by both arguments. `'a ∩ 'b: 'x` is equivalent to `'a: 'x`
    /// and `'b: 'x` for all `'x`. `'a ∩ 'b` is also equal to `'llo<&'a &'b ()>`.
    Intersection(Box<(Region, Region)>),
    /// Static region
    Static,
    /// Body-local region, considered existentially-bound at the level of a body.
    Body(RegionId),
    /// Erased region
    Erased,
}

impl Region {
    /// The greatest lifetime outlived by both regions.
    pub fn intersection(self, other: Self) -> Self {
        if self == other || other.is_static() {
            self
        } else if self.is_static() {
            other
        } else {
            Self::Intersection(Box::new((self, other)))
        }
    }
}
