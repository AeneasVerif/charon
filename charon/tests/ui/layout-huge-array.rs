//@ known-failure
//@ charon-args=--print-layouts
use std::cell::Cell;

struct Huge([u8; (1 << 47) - 1]);
struct HugeCells([Cell<u8>; (1 << 47) - 1]);
union HugeUnion {
    a: [u8; (1 << 47) - 1],
}
struct HugeMixed([(u8, Cell<u8>); (1 << 46) - 1]);
union HugePadded {
    a: [(u8, u16); (1 << 45) - 1],
    b: u32,
}
