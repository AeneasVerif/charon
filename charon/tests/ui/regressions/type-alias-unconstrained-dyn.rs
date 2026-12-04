pub trait Manager {
    type Type;
    type Error;
}

// `rustc` does not enforce trait bounds on `type` aliases, so `SyncFn<M>` has no `M: Manager`
// clause in its `ParamEnv`.
type SyncFn<M> = dyn Fn(&mut <M as Manager>::Type) -> Result<(), <M as Manager>::Error>;

pub enum Hook<M: Manager> {
    Fn(Box<SyncFn<M>>),
}
