//@ charon-args=--monomorphize

fn main() {
    let c = |_x: &u8| ();
    let d = c;
    d(&0);
    let _e = [c; 2];
}
