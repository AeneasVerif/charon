pub trait HasLifetimeAssoc<'a> {
    type Assoc;
}

pub type FnAlias<B> = for<'a> fn(<B as HasLifetimeAssoc<'a>>::Assoc);

pub trait HasTwoLifetimeAssoc<'a, 'b> {
    type Assoc;
}

pub type NestedFnAlias<B> = for<'a> fn(for<'b> fn(<B as HasTwoLifetimeAssoc<'a, 'b>>::Assoc));

pub trait HasMixedLifetimeAssoc<'outer, 'late> {
    type Assoc;
}

pub type MixedFnAlias<'outer, B> =
    for<'late> fn(<B as HasMixedLifetimeAssoc<'outer, 'late>>::Assoc);

// Repeated projections should share a clause.
pub type RepeatedFnAlias<B> = (
    for<'a> fn(<B as HasLifetimeAssoc<'a>>::Assoc),
    for<'b> fn(<B as HasLifetimeAssoc<'b>>::Assoc),
);

// An explicit higher-ranked bound should not be duplicated just because its lifetime has
// a different name from the one in the function signature.
pub type BoundedFnAlias<B: for<'a> HasLifetimeAssoc<'a>> =
    for<'b> fn(<B as HasLifetimeAssoc<'b>>::Assoc);

pub trait HasAssoc {
    type Assoc;
}

// The outer projection's trait ref itself contains a projection to resolve.
pub type NestedProjection<B> = <<B as HasAssoc>::Assoc as HasAssoc>::Assoc;

// Only the outer lifetime is lifted; the binder inside the trait ref stays in place.
pub type BoundWithinTrait<B> = for<'a> fn(<for<'b> fn(&'a B, &'b B) as HasAssoc>::Assoc);

pub struct NeedsAssoc<'a, B: HasLifetimeAssoc<'a>>(pub <B as HasLifetimeAssoc<'a>>::Assoc);

// Bounds needed by an ADT must also be collected under the function binder.
pub type AdtFnAlias<B> = for<'a> fn(NeedsAssoc<'a, B>);
