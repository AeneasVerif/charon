//@ ignore
pub struct Unit;

pub enum Choice<T> {
    Empty,
    Value(T),
}

pub use self::Choice::Empty;
