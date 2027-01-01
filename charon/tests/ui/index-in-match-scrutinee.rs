//! The temporaries of `a[i]` must end at the start of each arm: the code after the `match` ends up
//! inside the second arm because the first one returns.
fn f(a: &mut [u32; 4], i: usize) {
    match a[i] {
        0 => return,
        _ => {}
    }
    a[0] = 1;
}
