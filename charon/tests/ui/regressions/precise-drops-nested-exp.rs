//@ charon-args=--precise-drops
// This used to call a 10x slowdown per `W` due to repeated traversal of all clauses in the tree.
// TODO: should we add something like `//@ timeout=1s` or something? maybe with a large enough time
// as to avoid flakiness while being able to know that if the timeout is passed, something must be wrong
pub struct W<T>(T);
pub fn f<T>(_x: W<W<W<W<T>>>>) {}
