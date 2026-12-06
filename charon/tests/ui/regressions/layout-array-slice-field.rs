//@ charon-args=--print-layouts --collect-instantiated-layouts
// When recording field layouts for a monomorphic generic ADT, peel `Array` and `Slice`
// wrappers so the element type's monomorphic layout is also recorded.
struct ArrayHolder<T>([Option<T>; 4]);
struct NestedArrayHolder<T>([[Option<T>; 2]; 3]);
struct SliceHolder<T>([Option<T>]);

fn use_holders(_: ArrayHolder<u8>, _: NestedArrayHolder<bool>, _: &SliceHolder<u16>) {}
