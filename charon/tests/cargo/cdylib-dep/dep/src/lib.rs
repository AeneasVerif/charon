#[unsafe(no_mangle)]
pub extern "C" fn exported_alloc() -> usize {
    vec![1u8, 2, 3].len()
}

pub fn make_vec() -> Vec<u8> {
    vec![1, 2, 3]
}
