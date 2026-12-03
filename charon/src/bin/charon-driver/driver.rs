//! Run the rustc compiler with our custom options and hooks.
use crate::CharonFailure;
use crate::toolchain::CHARON_SYSROOT_VAR;
use crate::translate::translate_crate;
use charon_lib::errors::ErrorCtx;
use charon_lib::options::{self, CliOpts, MirLevel, selected_crate_var};
use charon_lib::transform::TransformCtx;
use charon_lib::utils::arg_value;
use itertools::Itertools;
use rustc_driver::{Callbacks, Compilation};
use rustc_interface::Config;
use rustc_interface::interface::Compiler;
use rustc_middle::ty::{InstanceKind, TyCtxt};
use rustc_middle::util::Providers;
use rustc_session::config::JobsMode;
use rustc_session::output::{OutputType, OutputTypes};
use rustc_span::{ErrorGuaranteed, Symbol};
use rustc_structures::CrateType;
use std::num::NonZero;
use std::sync::atomic::{AtomicBool, Ordering};
use std::{env, fmt};

/// Helper that runs the compiler and catches its fatal errors.
fn run_compiler_with_callbacks(
    args: Vec<String>,
    callbacks: &mut (dyn Callbacks + Send),
) -> Result<(), CharonFailure> {
    rustc_driver::catch_fatal_errors(|| rustc_driver::compiler_entrypoint(&args, callbacks))
        .map_err(|_| CharonFailure::RustcError)
}

/// Tweak options to get usable MIR even for foreign crates.
fn set_mir_options(config: &mut Config) {
    config.opts.unstable_opts.always_encode_mir = true;
    config.opts.unstable_opts.mir_opt_level = Some(0);
    config.opts.unstable_opts.mir_preserve_ub = true;
    let disabled_mir_passes = ["CheckAlignment", "CheckNull"];
    for pass in disabled_mir_passes {
        config
            .opts
            .unstable_opts
            .mir_enable_passes
            .push((pass.to_owned(), false));
    }
}

/// Enable rustc's parallel front-end.
fn set_parallel_frontend(config: &mut Config) {
    if config.opts.unstable_opts.threads.is_none() {
        // Match rustc's `--jobs-frontend=0` behavior.
        const RUSTC_MAX_THREADS_CAP: usize = u8::MAX as usize;
        let threads = std::thread::available_parallelism()
            .map_or(1, |n| n.get())
            .min(RUSTC_MAX_THREADS_CAP);
        if let Some(threads) = NonZero::new(threads).filter(|n| n.get() > 1) {
            config.opts.jobs.frontend = JobsMode::Parallel(threads);
        }
    }
}

// We use a static to be able to pass data to `override_queries`.
static SKIP_BORROWCK: AtomicBool = AtomicBool::new(false);
fn set_skip_borrowck() {
    SKIP_BORROWCK.store(true, Ordering::SeqCst);
}
fn skip_borrowck_if_set(providers: &mut Providers) {
    if SKIP_BORROWCK.load(Ordering::SeqCst) {
        providers.queries.mir_borrowck = |tcx, _def_id| {
            // Empty result, which is what is used for custom_mir bodies.
            Ok(tcx.arena.alloc(Default::default()))
        }
    }
}

fn setup_compiler(
    config: &mut Config,
    options: &CliOpts,
    is_target_crate: bool,
    do_translate: bool,
    emit_artifacts: bool,
    codegen: bool,
) {
    if is_target_crate && let Some(crate_name) = &config.opts.crate_name {
        // Rerun compilation if this variable changes. We don't do that for dependencies built for
        // the host, like build scripts.
        let var = selected_crate_var(crate_name);
        config.track_state = Some(Box::new(move |sess| {
            let value = env::var(&var).ok().map(|value| Symbol::intern(&value));
            let var = Symbol::intern(&var);
            sess.env_depinfo.borrow_mut().insert((var, value));
        }));
    }

    if do_translate {
        if options.skip_borrowck {
            // We use a static to be able to pass data to `override_queries`.
            set_skip_borrowck();
        }

        config.override_queries = Some(|_sess, providers| {
            skip_borrowck_if_set(providers);

            // TODO: catch the MIR in-flight to avoid stealing issues?
            // providers.mir_built = |tcx, def_id| {
            //     let mir = (rustc_interface::DEFAULT_QUERY_PROVIDERS.mir_built)(tcx, def_id);
            //     let mut mir = mir.steal();
            //     // use the mir
            //     tcx.alloc_steal_mir(mir)
            // };
        });

        config.opts.unstable_opts.no_codegen = !codegen;
        if !emit_artifacts {
            config.opts.output_types = OutputTypes::new(&[(OutputType::Object, None)]);
        }
        set_parallel_frontend(config);
    }
    if is_target_crate
        && !codegen
        && config.opts.prints.is_empty()
        && config.opts.crate_types.contains(&CrateType::Rlib)
    {
        // The Miri sysroot doesn't support linking target cdylibs/staticlibs (missing `__rdl_alloc`,
        // see charon#1475). Skip them when building an rlib for Cargo dependencies.
        config
            .opts
            .crate_types
            .retain(|t| !matches!(t, CrateType::Cdylib | CrateType::StaticLib));
    }
    set_mir_options(config);
}

/// Run a couple of rustc queries that don't involve MIR (so that they don't steal it). Returns
/// whether rustc reported errors. This lets us avoid running Charon translation on crates rustc
/// already rejects.
fn precheck_rustc_errors(tcx: TyCtxt<'_>) -> bool {
    type QueryResult = Result<(), ErrorGuaranteed>;

    tcx.par_hir_for_each_module(|module| {
        tcx.ensure_ok().check_mod_attrs(module);
        tcx.ensure_ok().check_mod_unstable_api_usage(module);
    });

    let _: QueryResult = tcx.ensure_result().check_type_wf(());
    for &trait_def_id in tcx.all_local_trait_impls(()).keys() {
        let _: QueryResult = tcx.ensure_result().coherent_trait(trait_def_id);
    }
    let _: QueryResult = tcx.ensure_result().crate_inherent_impls_validity_check(());
    let _: QueryResult = tcx.ensure_result().crate_inherent_impls_overlap_check(());

    tcx.par_hir_body_owners(|def_id| {
        let def_kind = tcx.def_kind(def_id);
        if !matches!(def_kind, rustc_hir::def::DefKind::AnonConst)
            && !tcx.is_typeck_child(def_id.to_def_id())
        {
            tcx.ensure_ok().typeck(def_id);
        }
    });

    tcx.dcx().has_errors().is_some()
}

/// Compute, in parallel, the MIR of the local bodies at the level the translation reads them.
/// rustc computes them after the translation anyway.
fn prefetch_local_mir(tcx: TyCtxt<'_>, level: MirLevel) {
    tcx.par_hir_body_owners(|def_id| {
        if tcx.is_intrinsic_that_must_be_overridden(def_id) {
            return;
        }
        match level {
            MirLevel::Built => tcx.ensure_done().mir_built(def_id),
            MirLevel::Promoted => tcx.ensure_done().mir_promoted(def_id),
            MirLevel::Elaborated => tcx
                .ensure_done()
                .mir_drops_elaborated_and_const_checked(def_id),
            MirLevel::Optimized => {}
        }
    });
}

/// Run rustc checks that normally happen close to codegen, so that we get all the post-mono errors
/// etc.
fn check_late_rustc_errors(tcx: TyCtxt<'_>) {
    tcx.par_hir_body_owners(|def_id| {
        // These have no MIR body that we can check.
        if !tcx.is_intrinsic_that_must_be_overridden(def_id) {
            let _ = tcx.instance_mir(InstanceKind::Item(def_id.to_def_id()));
        }
    });

    if tcx.dcx().err_count() == 0 {
        let _ = tcx.collect_and_partition_mono_items(());
    }
}

/// Run the rustc driver with our custom hooks. Returns `None` if the crate was not compiled with
/// charon (e.g. because it was a dependency). Otherwise returns the translated crate, ready for
/// post-processing transformations.
pub fn run_rustc_driver() -> Result<Option<(TransformCtx, CliOpts)>, CharonFailure> {
    // Retreive the command-line arguments pased to `charon_driver`. The first arg is the path to
    // the current executable, we skip it.
    let mut compiler_args: Vec<String> = env::args().skip(1).collect();
    trace!(
        "charon-driver called with args: {}",
        compiler_args.iter().format(" ")
    );

    // When called using cargo, we tell cargo to use `charon-driver` by setting the `RUSTC_WRAPPER`
    // env var. This uses `charon-driver` for all the crates being compiled.
    // We may however not want to be calling charon on all crates; `CARGO_PRIMARY_PACKAGE` tells us
    // whether the crate was specifically selected or is a dependency.
    let is_workspace_dependency =
        env::var("CHARON_USING_CARGO").is_ok() && env::var("CARGO_PRIMARY_PACKAGE").is_err();
    // Let rustc emit artifacts (metadata, binaries) normally if invoked by `cargo` or when
    // explicitly requested.
    let emit_artifacts =
        env::var("CHARON_USING_CARGO").is_ok() || env::var("CHARON_EMIT_ARTIFACTS").is_ok();
    // Let rustc emit codegen artifacts, more specifically.
    let mut codegen = emit_artifacts;
    // Determines if we are being invoked to build a crate for the "target" architecture, in
    // contrast to the "host" architecture. Host crates are for build scripts and proc macros and
    // still need to be built like normal; target crates need to be processed by Charon.
    //
    // Currently, we detect this by checking for "--target=", which is never set for host crates.
    // This matches what Miri does, which hopefully makes it reliable enough. This relies on us
    // always invoking cargo itself with `--target`, which `charon` ensures.
    let is_target_crate = arg_value(&compiler_args, "--target").is_some();
    // Whether this is the crate we want to translate.
    let is_selected_crate = !is_workspace_dependency && is_target_crate;

    let mut error_ctx = ErrorCtx::new();

    // Retrieve the Charon options by deserializing them from the environment variable
    // (cargo-charon serialized the arguments and stored them in a specific environment
    // variable before calling cargo with `RUSTC_WRAPPER=charon-driver`).
    let options = match env::var(options::CHARON_ARGS)
        .ok()
        .map(|opts| serde_json::from_str::<options::CliOpts>(&opts).unwrap())
    {
        Some(options) => options,
        None if !is_selected_crate => Default::default(),
        None => {
            register_error!(
                error_ctx,
                no_crate,
                "environment variable `CHARON_ARGS` not set; \
                don't call `charon-driver` directly, call `charon rustc` instead"
            );
            return Err(CharonFailure::CharonError(1));
        }
    };

    if options.sysroot.as_deref() == Some("default") {
        // Do nothing
    } else if let Some(sysroot) = options.sysroot.as_ref()
        && sysroot != "miri"
    {
        compiler_args.push(format!("--sysroot={sysroot}"));
    } else if is_target_crate && let Ok(sysroot) = env::var(CHARON_SYSROOT_VAR) {
        // Charon built a sysroot for us to use.
        compiler_args.push(format!("--sysroot={sysroot}"));
        // The Miri sysroot (which is what Charon builds atm) doesn't support codegen.
        codegen = false;
    }

    let output = if !is_selected_crate {
        trace!("Skipping charon; running compiler normally instead.");
        // Run the compiler normally.
        let mut callback = RunCompilerNormallyCallbacks {
            is_target_crate,
            codegen,
        };
        run_compiler_with_callbacks(compiler_args, &mut callback)?;
        None
    } else {
        error_ctx.continue_on_failure = !options.abort_on_error;
        error_ctx.error_on_warnings = options.error_on_warnings;

        for extra_flag in options.rustc_args.iter().cloned() {
            compiler_args.push(extra_flag);
        }

        // Call the Rust compiler with our custom callback.
        let mut callback = CharonCallbacks {
            options: &options,
            emit_artifacts,
            codegen,
            error_ctx: Some(error_ctx),
            transform_ctx: None,
        };
        charon_lib::timing::time("rustc-driver", || {
            run_compiler_with_callbacks(compiler_args, &mut callback)
        })?;
        // If `transform_ctx` is not set here, there was a fatal error.
        let ctx = callback.transform_ctx.ok_or(CharonFailure::RustcError)?;
        Some((ctx, options))
    };
    Ok(output)
}

/// The callbacks for Charon
pub struct CharonCallbacks<'a> {
    options: &'a CliOpts,
    /// Whether rustc should emit the artifacts (metadata, binaries) it normally would. This is
    /// needed under cargo so later crate invocations can consume earlier selected crates.
    emit_artifacts: bool,
    /// Whether to let rustc run codegen as it normally would.
    codegen: bool,
    /// Context for errors; `take()`n by translation.
    error_ctx: Option<ErrorCtx>,
    /// This is to be filled during the extraction; it contains the translated crate. `None` at the
    /// start or if we couldn't translate anything.
    transform_ctx: Option<TransformCtx>,
}
impl<'a> Callbacks for CharonCallbacks<'a> {
    fn config(&mut self, config: &mut Config) {
        setup_compiler(
            config,
            self.options,
            true,
            true,
            self.emit_artifacts,
            self.codegen,
        );
    }

    /// The MIR is modified in place: borrow-checking requires the "promoted" MIR, which causes the
    /// "built" MIR (which results from the conversion to HIR to MIR) to become unaccessible.
    /// Because we require built MIR at the moment, we hook ourselves before MIR-based analysis
    /// passes.
    fn after_expansion<'tcx>(&mut self, compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        // Set up our own `DefId` debug routine.
        rustc_hir::def_id::DEF_ID_DEBUG
            .swap(&(def_id_debug as fn(_, &mut fmt::Formatter<'_>) -> _));

        if charon_lib::timing::time("rustc-precheck-errors", || precheck_rustc_errors(tcx)) {
            return Compilation::Continue;
        }
        charon_lib::timing::time("rustc-prefetch-mir", || {
            prefetch_local_mir(tcx, self.options.mir_level())
        });

        self.transform_ctx = charon_lib::timing::time("translate-crate", || {
            translate_crate::translate(
                tcx,
                self.options,
                self.error_ctx.take().unwrap(),
                compiler.sess.opts.sysroot.path().to_owned(),
            )
        })
        .ok();

        Compilation::Continue
    }
    fn after_analysis<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if !self.emit_artifacts {
            charon_lib::timing::time("rustc-late-checks", || check_late_rustc_errors(tcx));
        }
        Compilation::Continue
    }
}

/// Dummy callbacks used to run the compiler normally when we shouldn't be analyzing the crate.
pub struct RunCompilerNormallyCallbacks {
    is_target_crate: bool,
    codegen: bool,
}

impl Callbacks for RunCompilerNormallyCallbacks {
    fn config(&mut self, config: &mut Config) {
        setup_compiler(
            config,
            &Default::default(),
            self.is_target_crate,
            false,
            true,
            self.codegen,
        );
    }
}

/// Custom `DefId` debug routine that doesn't print unstable values like ids and hashes.
fn def_id_debug(def_id: rustc_hir::def_id::DefId, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    rustc_middle::ty::tls::with_opt(|opt_tcx| {
        if let Some(tcx) = opt_tcx {
            let crate_name = if def_id.is_local() {
                tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE)
            } else {
                tcx.cstore_untracked().crate_name(def_id.krate)
            };
            write!(
                f,
                "{}{}",
                crate_name,
                tcx.def_path(def_id).to_string_no_crate_verbose()
            )?;
        } else {
            write!(f, "<can't access `tcx` to print `DefId` path>")?;
        }
        Ok(())
    })
}
