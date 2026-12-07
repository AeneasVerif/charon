# rustc_body_snatcher

`rustc_body_snatcher` is a subcrate of Charon which works around ["MIR body stealing"]. Like [`rustc_trait_elaboration`], this is meant to be a sort of extension of rustc compiler internals.

MIR bodies are a large datastructure that gets updated over several phases during the process of compilation. Rustc's query system is normally immutable, so to avoid each phase needing to clone the result of the previous one, the output of a phase is stored in an interior-mutable `Option` called [`Steal`], which is moved out of when the next phase runs (we call this "stealing").

Charon and other analysis tools may however need to access these previous phases, which exposes us to nasty ordering bugs, where e.g. evaluating a constant triggers some stealing which later makes a MIR body inaccessible.

`rustc_body_snatcher` alleviates this issue by cloning the bodies we care about just before they get stolen. We know from the structure of the compiler which queries may steal which bodies, so `rustc_body_snatcher` overrides these queries to preserve the needed bodies. Since those ordering problems are rare, few bodies ever need to be cloned. See the docs of the crate for details of how it proceeds.

["MIR body stealing"]: https://doc.rust-lang.org/nightly/nightly-rustc/rustc_data_structures/steal/struct.Steal.html
[`rustc_trait_elaboration`]: ./rustc_trait_elaboration.md
[`Steal`]: https://doc.rust-lang.org/nightly/nightly-rustc/rustc_data_structures/steal/struct.Steal.html
