//@ charon-args=--print-layouts
use std::cell::Cell;
use std::mem::ManuallyDrop;

struct Plain(u32, u64);
struct WithCell(u8, Cell<u32>, u16);
struct Nested(u32, WithCell);
enum Enum {
    A(u8, Cell<u8>),
    B(Cell<u32>),
}
struct Array([Cell<u16>; 3], u8);
union Union {
    a: u32,
    b: ManuallyDrop<Cell<u16>>,
}
struct Generic<T>(Cell<T>);
