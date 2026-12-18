fn call<F: FnOnce(fn(&u8))>() {}

fn test() {
    call::<fn(fn(&u8))>()
}
