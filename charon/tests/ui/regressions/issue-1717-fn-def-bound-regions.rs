//@ known-failure
struct Wrapper<'a, T>(&'a u8, T);

fn trait_method<T>()
where
    for<'a> Wrapper<'a, T>: From<&'a u8>,
{
    let input = 0;
    let _ = Wrapper::<T>::from(&input);
}

impl<'a, T> Wrapper<'a, T> {
    fn new(input: &'a u8, value: T) -> Self {
        Self(input, value)
    }
}

fn inherent_method<T>(value: T) {
    let input = 0;
    let _ = Wrapper::<T>::new(&input, value);
}
