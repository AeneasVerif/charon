//@ charon-args=--opaque=core --opaque=alloc
use std::marker::PhantomData;

struct A<'a, 'b> {
    x: &'a mut u32,
    y: &'b u32,
    z: Box<&'b mut u32>,
}

struct B<'a, 'b>(A<'a, 'b>);

// The lifetimes don't have the same position in the inner type.
struct Inner<'a>(&'a mut u32);
struct Outer<'x, 'y>(&'x u32, Inner<'y>);
struct Swapped<'x, 'y>(A2<'y, 'x>);
struct A2<'a, 'b>(&'a mut u32, &'b u32);
struct AfterType<'a, 'b, T>(&'a T, HasTypeFirst<'b, T>);
struct HasTypeFirst<'b, T>(T, &'b mut T);

// Recursive types: what we find doesn't depend on where we start.
struct Node<'a, 'b>(&'a u32, Option<Box<Node<'a, 'b>>>, Wrap<'b>);
enum Wrap<'b> {
    Some(&'b mut u32),
    Rec(Box<Node<'b, 'b>>),
    None,
}
struct SharedList<'a>(&'a u32, Option<Box<SharedList<'a>>>);
// Each level swaps the lifetimes.
struct Alternate<'a, 'b>(&'a mut u32, &'b u32, Option<Box<Alternate<'b, 'a>>>);
// The types inside this one are unbounded.
struct Growing<'a, T>(T, &'a u32, Option<Box<Growing<'a, (T, T, &'a u32)>>>);

// The lifetime may be used by the hidden type.
trait Tr {
    fn f(&mut self);
}
trait TrLt<'a> {}
struct DynLt<'a>(Box<dyn Tr + 'a>);
struct DynArg<'a, 'b>(Box<dyn TrLt<'a> + 'b>);
struct DynStatic<'a>(Box<dyn TrLt<'a>>, &'a u32);
struct DynMut<'a>(&'a mut (dyn Tr + 'a));

// Associated types: we see through those that don't depend on the parameters.
trait Proj {
    type Out;
}
impl<'a> Proj for &'a u32 {
    type Out = &'a mut u32;
}
impl<'a> Proj for &'a u8 {
    type Out = u8;
}
trait ProjLt<'a> {
    type Out;
}
impl<'a> ProjLt<'a> for u8 {
    type Out = &'a mut u32;
}
trait Gat {
    type Out<'a>;
}
impl Gat for u8 {
    type Out<'a> = &'a mut u32;
}
struct ProjMut<'a>(<&'a u32 as Proj>::Out);
struct ProjNone<'a>(<&'a u8 as Proj>::Out);
struct ProjTraitArg<'a>(<u8 as ProjLt<'a>>::Out);
struct ProjGat<'a>(<u8 as Gat>::Out<'a>);
struct ProjUnknown<'a, 'b, T: ProjLt<'a>>(<T as ProjLt<'a>>::Out, &'b u32);
// The projection is in the inner type, where it depends on `T`.
struct Inst<T: Proj>(T::Out);
struct GatUnknown<'a, 'b, T: Gat>(T::Out<'a>, &'b u32);
struct ProjInner<'a>(Inst<&'a u32>);
struct ProjInnerNone<'a>(Inst<&'a u8>);
struct ProjInnerUnknown<'a, 'b, T: ProjLt<'a>>(ProjUnknown<'a, 'b, T>);

struct Phantom<'a, 'b>(PhantomData<&'a mut u32>, PhantomData<Outer<'b, 'a>>);
struct FnPtr<'a, 'b>(fn(&'a mut u32), for<'x> fn(Outer<'b, 'x>));

// The lifetime comes from a where-clause: the types of the fields don't mention it.
struct ClauseDirect<'a, T: Proj<Out = &'a mut u32>>(T::Out);
struct ClauseInner<'a, T: Proj<Out = &'a mut u32>>(Inst<T>);
struct ClausePeekable<'a, I: Iterator<Item = &'a mut u32>>(std::iter::Peekable<I>);
trait Super<'a>: Proj<Out = &'a mut u32> {}
struct ClauseSuper<'a, T: Super<'a>>(Inst<T>, PhantomData<&'a ()>);
struct ClauseShared<'a, 'b, T: Proj<Out = &'a u32>>(Inst<T>, &'b mut u32);
struct ClauseDyn<'a, T: Proj<Out = Box<dyn Tr + 'a>>>(Inst<T>);

// The number of types inside these grows exponentially with the depth.
struct Grow1<'a, T>(
    &'a u32,
    T,
    Option<Box<Grow2<'a, (T, u8)>>>,
    Option<Box<Grow3<'a, (T, u16)>>>,
);
struct Grow2<'a, T>(
    &'a u32,
    T,
    Option<Box<Grow1<'a, (T, u32)>>>,
    Option<Box<Grow3<'a, (T, u64)>>>,
);
struct Grow3<'a, T>(
    &'a u32,
    T,
    Option<Box<Grow1<'a, (T, i8)>>>,
    Option<Box<Grow2<'a, (T, i16)>>>,
);
