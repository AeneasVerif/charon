//@ revisions=poly,mono
//@[mono] charon-args=--monomorphize

pub fn closure(x: u32) {
    let f = move || x;
    let mut g = f.clone();
    g.clone_from(&f);
}

pub fn closure_generic<T: Clone>(x: T) {
    let f = move || x.clone();
    let _ = f.clone();
}

pub fn tuple(x: &(u32, u8), y: &mut (u32, u8)) -> (u32, u8) {
    y.clone_from(x);
    x.clone()
}

pub fn tuple_generic<T: Clone>(x: &(T, u8)) -> (T, u8) {
    x.clone()
}

fn id(x: u32) -> u32 {
    x
}

pub fn fn_item() {
    let f = id;
    let _ = f.clone();
}

pub fn fn_ptr(f: fn(u32) -> u32) -> fn(u32) -> u32 {
    f.clone()
}
