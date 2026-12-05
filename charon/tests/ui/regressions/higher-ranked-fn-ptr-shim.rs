//@ known-failure
// `FnPtrShape::extract_shape` on `for<'de> fn(&'de T) -> <Y as Yokeable<'de>>::Output`
// produces a synthetic `ParamEnv` missing `for<'a> B: Yokeable<'a>`, which used to ICE inside
// `VirtualTraitImpl::method_shim` instead of raising a translation diagnostic.
pub trait Yokeable<'a>: 'static {
    type Output: 'a;
}

pub fn attach_to_cart<Y: for<'a> Yokeable<'a>, T: 'static, F>(_f: F)
where
    F: for<'de> FnOnce(&'de T) -> <Y as Yokeable<'de>>::Output,
{
}

pub fn attach_to_cart_badly<Y: for<'a> Yokeable<'a>, T: 'static>(
    f: for<'de> fn(&'de T) -> <Y as Yokeable<'de>>::Output,
) {
    attach_to_cart::<Y, T, _>(f)
}
