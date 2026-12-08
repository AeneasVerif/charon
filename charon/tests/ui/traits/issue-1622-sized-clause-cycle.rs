pub struct W<T>(pub T);

pub trait Op<F> {
    type Out;
}

pub trait Tr<R> {}

pub fn f<F>()
where
    W<u8>: Op<F>,
    u8: Tr<<W<u8> as Op<F>>::Out>,
{
}
