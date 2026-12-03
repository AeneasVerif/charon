struct S { limit: usize }
impl S {
    fn g<'a>(&'a self) -> usize {
        let y: &'a [u8] = b"";
        y.len() + self.limit
    }
}

trait T { fn h<'a>(&'a self) -> usize; }
struct U { limit: usize }
impl T for U {
    fn h<'a>(&'a self) -> usize {
        let y: &'a [u8] = b"";
        y.len() + self.limit
    }
}

fn main() {
    let s = S{limit:1}; let u = U{limit:2};
    println!("{} {}", s.g(), u.h());
}
