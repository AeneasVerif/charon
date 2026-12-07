# rustc_body_snatcher

`rustc_body_snatcher` is a subcrate of Charon which handles keeping copies of all bodies that can get [stolen]. Like [`rustc_trait_elaboration`], this is meant to be a sort of extension of rustc.

Stealing enforces a rigid structure on the compiler: all work that uses earlier phases of a body must be done before the work that needs the later phases. This can become hard to manage if we need to do work in an unordered fashion (if Charon were parallel), and for specific things like coroutines, were the same MIR is used for many things. This crate alleviates us of this effort.

[MIR bodies's phases] are, in order, _built_, _promoted_, _elaborated_ and _optimised_. Each phase steals the preceding one. Typically, we only care about one "phase" for the whole translation, e.g. promoted. So we would setup bodysnatcher with `start_snatching` with `MirLevel::Promoted`, while Charon runs. It will then override query (with `override_providers`) that could steal the promoted phase, i.e. the phase that returns elaborated MIR: `mir_drops_elaborated_and_const_checked`.

So long as bodysnatcher is running, all such queries get the promoted body copied, so that future accesses can use it despite it being stolen. This makes this cache _lazy_: if we never run a query that needs elaborated MIR, we never have to copy a body into the cache!

To access a MIR body, we can use `read_body` and `read_promoted`, which will check if the body is cached (i.e. it was stolen); if it is we copy from the cache, otherwise we just copy whatever the compiler gives us for the configured MIR level.

`start_snatching` returns a [`DropGuard`]; once this guard is dropped (at the end of translation, once Charon has fetched all it needs) the cache is dropped and we stop copying bodies. The rest of the rustc pipeline can proceed, without bodysnatcher in the way.

[stolen]: https://rustc-dev-guide.rust-lang.org/mir/passes.html#stealing
[`rustc_trait_elaboration`]: ./rustc_trait_elaboration.md
[MIR bodies's phases]: https://doc.rust-lang.org/beta/nightly-rustc/rustc_middle/mir/enum.MirPhase.html
[`DropGuard`]: https://doc.rust-lang.org/beta/std/mem/struct.DropGuard.html
