//@ charon-args=--precise-drops
fn with_call_lifetime<'a, T>(x: &'a u8, owned: T) {
    let _ = move |arg: &u8| {
        let _ = (&owned, x);
        *arg
    };
}
