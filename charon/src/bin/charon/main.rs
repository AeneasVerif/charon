//! Charon is a tool which compiles Rust projects (by querying their MIR) to
//! an easy-to-use format called LLBC (Low-Level Borrow Calculus), which is
//! basically MIR cleaned up and where the control-flow has been reconstructed.
//! This AST is serialized as JSON files.
//!
//!
//! We structured the project by following the approach used by [rust-clippy](https://github.com/rust-lang/rust-clippy).
//! In order to query the results of the Rustc compiler, we need to implement
//! a driver which calls Rustc while giving it some callbacks.
//! The problem is that finding the proper arguments to call Rustc with can
//! be difficult. For instance, provided the project we want to analyse with
//! Charon has already been built (and in particular its dependencies), it is
//! very difficult to provide the proper `--extern` arguments, indicating
//! where to find the compiled external dependencies. For instance, even if
//! we look in the `target` folder, the compiled depedencies are decorated
//! with a hash, and we don't know where this hash comes from.
//! Computing those arguments is, however, Cargo's responsability. As a
//! consequence, we follow Clippy's approach by piggy-backing on Cargo.  We
//! call Cargo as if we were building the project, but set up the environment
//! variable `RUSTC_WRAPPER` so that Cargo calls `charon-driver` instead of
//! Rustc upon building the target project. More specifically:
//! Cargo will call Rustc to build the dependencies, *then* will call
//! charon-driver with the arguments it would have given to Rustc to build
//! the target project.
//! Upon being called, charon-driver (see `charon_driver`) will simply call
//! Rustc with the arguments it was provided (and a few minor modifications).
//! Also, in order to transmit options from cargo-charon (this file)
//! to charon-driver (`charon-driver`), we serialize those options and store
//! them in a specific environment variable, so that charon-driver can
//! deserialize them later and use them to guide the extraction in the
//! callbacks.
use anyhow::{Context, Result};
use charon_lib::{
    export::{CrateData, multi_crate, multi_target},
    formatter::IntoFormatter,
    logger,
    name_matcher::NamePattern,
    options::{CHARON_ARGS, CliOpts, SerializationFormat, selected_crate_var},
    pretty::Pretty,
    utils::{arg_value, arg_values},
};
use clap::Parser;
use cli::{Charon, Cli};
use itertools::Itertools;
use serde::Deserialize;
use std::{
    env,
    path::PathBuf,
    process::{Command, ExitStatus},
};
use toolchain::{
    CHARON_SYSROOT_VAR, HOST_TARGET, setup_miri_sysroot, toolchain_path, toolchain_version,
};

#[macro_use]
extern crate charon_lib;

mod cli;
mod toml_config;
mod toolchain;
mod ui_test;

pub fn main() -> Result<()> {
    // Initialize the logger
    logger::initialize_logger();

    // Parse the command-line
    let cli = Cli::parse();
    let exit_status = match cli.command {
        Charon::PrettyPrint(pretty_print) => {
            let krate =
                charon_lib::deserialize_llbc_with_format(&pretty_print.file, pretty_print.format)?;
            let mut fmt = krate.into_fmt();
            fmt.include_layouts = pretty_print.include_layouts;
            fmt.include_safety = pretty_print.include_safety;
            fmt.hide_storage_statements = pretty_print.hide_storage_statements;
            let mut out = std::io::BufWriter::new(std::io::stdout().lock());
            std::io::Write::write_fmt(&mut out, format_args!("{}\n", krate.with_ctx(&fmt)))?;
            ExitStatus::default()
        }
        Charon::Cargo(subcmd_cargo) => {
            ensure_rustup();
            let mut options = subcmd_cargo.opts;
            let cargo = toolchain::in_toolchain("cargo")?;
            if let Some(toml) = toml_config::read_toml(cargo, &subcmd_cargo.cargo) {
                options = toml.apply(options);
            }
            options.apply_preset();
            options.validate()?;
            let translate = if options.merge_crates {
                translate_merged_crates
            } else {
                translate_with_cargo
            };
            let subcommand = if subcmd_cargo.test {
                CargoSubcommand::Test
            } else {
                CargoSubcommand::Build
            };
            let targets = std::mem::take(&mut options.targets);
            if targets.is_empty() {
                translate(options, subcommand, subcmd_cargo.cargo)?
            } else {
                translate_multi_target(targets, options, |opts: CliOpts, target: &str| {
                    let mut cargo_args = subcmd_cargo.cargo.clone();
                    cargo_args.extend(["--target".to_owned(), target.to_owned()]);
                    translate(opts, subcommand, cargo_args)
                })?
            }
        }
        Charon::Rustc(mut subcmd_rustc) => {
            let mut options = subcmd_rustc.opts;
            options.rustc_args.append(&mut subcmd_rustc.rustc);
            options.apply_preset();
            options.validate()?;
            if options.merge_crates {
                anyhow::bail!("`--merge-crates` is only supported with `charon cargo`");
            }
            let targets = std::mem::take(&mut options.targets);
            if targets.is_empty() {
                translate_without_cargo(options)?
            } else {
                translate_multi_target(targets, options, |mut opts: CliOpts, target: &str| {
                    opts.rustc_args
                        .extend(["--target".to_owned(), target.to_owned()]);
                    translate_without_cargo(opts)
                })?
            }
        }
        Charon::UiTest(args) => ui_test::run(args)?,
        Charon::ToolchainPath(_) => {
            let path = toolchain_path()?;
            println!("{}", path.display());
            ExitStatus::default()
        }
        Charon::PrintSysroot(args) => {
            let target = args.target.as_deref().unwrap_or(HOST_TARGET);
            // Mirrors how `charon-driver` picks a sysroot.
            let sysroot = match miri_sysroot(args.sysroot.as_deref(), target) {
                Some(sysroot) => sysroot,
                None => match args.sysroot.as_deref() {
                    None | Some("default" | "miri") => toolchain_path()?,
                    Some(sysroot) => sysroot.into(),
                },
            };
            println!("{}", sysroot.display());
            ExitStatus::default()
        }
        Charon::ToolchainVersion => {
            println!("{}", toolchain_version());
            ExitStatus::default()
        }
        Charon::Version => {
            println!("{} ({})", charon_lib::VERSION, charon_lib::COMMIT_ID);
            ExitStatus::default()
        }
    };

    handle_exit_status(exit_status)
}

/// Run translation once per target (in parallel), then merge the results.
fn translate_multi_target(
    targets: Vec<String>,
    options: CliOpts,
    translate_one: impl Fn(CliOpts, &str) -> anyhow::Result<ExitStatus> + Sync,
) -> anyhow::Result<ExitStatus> {
    let temp_dir = tempfile::tempdir().context("failed to create temp dir")?;

    // Translate each target in its own thread.
    let krates: Vec<_> = std::thread::scope(|scope| {
        let options = &options;
        let translate_one = &translate_one;
        let temp_dir = temp_dir.path();
        let handles: Vec<_> = targets
            .iter()
            .enumerate()
            .map(|(i, target)| {
                scope.spawn(move || -> anyhow::Result<_> {
                    let (mut opts, format) = options_for_merging(options);
                    let extension = format.output_extension(options.ullbc);
                    let temp_file = temp_dir.join(format!("target_{i}.{extension}"));
                    opts.dest_file = Some(temp_file.clone());
                    // Don't recurse into multi-target.
                    opts.targets.clear();

                    let status = translate_one(opts, target)?;
                    if !status.success() {
                        eprintln!("translation for target {target} failed with status {status}");
                        handle_exit_status(status)?;
                    }

                    let krate = CrateData::deserialize_from_file(&temp_file, format).with_context(
                        || format!("failed to load translation result for target {target}"),
                    )?;
                    Ok(krate)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("target translation thread panicked"))
            .try_collect()
    })?;

    // Merge all crates.
    let merged = multi_target::merge(options.clone(), krates);
    output_merged_crate(&options, merged)
}

/// Run cargo once, translating each selected crate as a local crate, then merge the results.
fn translate_merged_crates(
    options: CliOpts,
    subcommand: CargoSubcommand,
    cargo_args: Vec<String>,
) -> anyhow::Result<ExitStatus> {
    let temp_dir = tempfile::tempdir().context("failed to create temp dir")?;
    let (mut opts, format) = options_for_merging(&options);
    // Each crate is written to `<temp_dir>/<crate_name>.<extension>`.
    opts.dest_dir = Some(temp_dir.path().to_owned());
    opts.dest_file = None;
    let status = translate_with_cargo(opts, subcommand, cargo_args.clone())?;
    if !status.success() {
        return Ok(status);
    }

    // TODO: a lib and a bin of the same package have the same crate name and overwrite each
    // other's output.
    let crate_names = cargo_targets(toolchain::in_toolchain("cargo")?, subcommand, &cargo_args)?
        .into_iter()
        .unique()
        .collect_vec();
    let krates: Vec<_> = crate_names
        .iter()
        .map(|crate_name| {
            let file = temp_dir
                .path()
                .join(crate_name)
                .with_added_extension(format.output_extension(options.ullbc));
            CrateData::deserialize_from_file(&file, format)
                .with_context(|| format!("failed to load translation result for {crate_name}"))
        })
        .try_collect()?;

    let crate_name = match &options.merged_crate_name {
        Some(name) => name.clone(),
        None => crate_names[0].clone(),
    };
    let merged = multi_crate::merge(options.clone(), krates, crate_name);

    // Raise all strict `--start-from` issues, as we don't report those in the
    // individual translations.
    let krate = &merged.translated;
    for pat in &options.start_from {
        let parsed = NamePattern::parse(pat)?;
        if !krate
            .all_items()
            .any(|item| parsed.matches_item(krate, item))
        {
            anyhow::bail!("failed to resolve item path `{pat}`");
        }
    }

    output_merged_crate(&options, merged)
}

/// The options to use for a translation whose output will be merged with others, and the format
/// of that output.
fn options_for_merging(options: &CliOpts) -> (CliOpts, SerializationFormat) {
    let mut opts = options.clone();
    let format = SerializationFormat::Postcard;
    // Suppress per-translation printing; we'll print the merged result.
    opts.print_ullbc = false;
    opts.print_llbc = false;
    // Ensure serialization so we can load the result.
    opts.no_serialize = false;
    opts.format = Some(format.into());
    // Keep variables bound so that we can manipulate them when merging. We'll apply the pass at
    // the end if needed.
    opts.unbind_item_vars = false;
    // Make sure that traits have the same methods translated in each translation. We filter
    // unused methods after merge.
    opts.translate_all_methods = true;
    (opts, format)
}

/// Print and serialize the result of merging, as requested by `options`.
fn output_merged_crate(options: &CliOpts, merged: CrateData) -> anyhow::Result<ExitStatus> {
    if options.print_llbc || options.print_ullbc {
        let mut fmt = merged.translated.into_fmt();
        fmt.include_layouts = options.print_layouts;
        fmt.include_safety = options.print_safety;
        println!("{}", merged.translated.with_ctx(&fmt));
    }

    // Serialize the merged result
    let targets = options.targets(&merged.translated.crate_name);
    merged
        .serialize_to_files(targets, !options.no_dedup_serialized_ast)
        .map_err(|()| anyhow::anyhow!("failed to serialize merged crate"))?;

    Ok(ExitStatus::default())
}

/// The cargo command that compiles the selected crates.
#[derive(Debug, Clone, Copy)]
enum CargoSubcommand {
    /// `cargo build`
    Build,
    /// `cargo test --no-run`
    Test,
}

impl CargoSubcommand {
    fn args(self) -> &'static [&'static str] {
        match self {
            Self::Build => &["build"],
            Self::Test => &["test", "--no-run"],
        }
    }
}

fn translate_with_cargo(
    mut options: CliOpts,
    subcommand: CargoSubcommand,
    mut cargo_args: Vec<String>,
) -> anyhow::Result<ExitStatus> {
    // Cargo controls the directory where the driver is run, so we resolve these paths relative to
    // the current directory.
    options.dest_dir = Some(std::path::absolute(
        options.dest_dir.as_deref().unwrap_or(".".as_ref()),
    )?);
    if let Some(dest_file) = &mut options.dest_file {
        *dest_file = std::path::absolute(&*dest_file)?;
    }
    let target = match arg_values(&cargo_args, "--target").collect_vec().as_slice() {
        [target] => target.to_string(),
        // We resolve a single sysroot for all the crates we build.
        [_, _, ..] => anyhow::bail!(
            "passing several `--target` flags to cargo isn't supported; \
            use charon's `--targets` option instead"
        ),
        [] => {
            // Make sure the build target is explicitly set. This is needed to detect which crates
            // are proc-macro/build-script in `charon-driver`.
            cargo_args.push("--target".to_owned());
            cargo_args.push(HOST_TARGET.to_owned());
            HOST_TARGET.to_owned()
        }
    };

    let sysroot = miri_sysroot(options.sysroot.as_deref(), &target);
    // Cargo caches the output of its compiler queries in `target/.rustc_info.json`, keyed by the
    // compiler wrapper -- we run all cargo commands with the same env to take advantage of it.
    let cargo = || -> anyhow::Result<Command> {
        let mut cmd = toolchain::in_toolchain("cargo")?;
        cmd.env("RUSTC_WRAPPER", toolchain::driver_path());
        cmd.env_remove("RUSTC_WORKSPACE_WRAPPER");
        cmd.env("CHARON_USING_CARGO", "1");
        cmd.env_remove("CARGO_PRIMARY_PACKAGE");
        cmd.env(CHARON_ARGS, serde_json::to_string(&options).unwrap());
        if let Some(sysroot) = &sysroot {
            cmd.env(CHARON_SYSROOT_VAR, sysroot);
        }
        Ok(cmd)
    };

    let mut cmd = cargo()?;
    // We control cargo caching as follows: `charon-driver` declares that if
    // `CHARON_SELECTED_CRATE_{crate_name}` changes, then cache should be invalidated and the
    // driver re-run. We then set it with a fresh value for all the crates that are targeted by the
    // current command (e.g. the workspace roots, or a crate selected with `-p`).
    for crate_name in cargo_targets(cargo()?, subcommand, &cargo_args)? {
        let nonce = fresh_nonce();
        cmd.env(selected_crate_var(&crate_name), &nonce);
    }
    cmd.args(subcommand.args());
    cmd.args(cargo_args);
    trace!("running {cmd:?}");
    Ok(cmd
        .spawn()
        .expect("could not run cargo")
        .wait()
        .expect("failed to wait for cargo?"))
}

/// Returns the names of the crates that `cargo <subcommand> <build_args>` selects, using `cmd` to run cargo.
fn cargo_targets(
    mut cmd: Command,
    subcommand: CargoSubcommand,
    build_args: &[String],
) -> anyhow::Result<Vec<String>> {
    /// The parts of cargo's `--unit-graph` output we use.
    #[derive(Deserialize)]
    struct UnitGraph {
        units: Vec<Unit>,
        roots: Vec<usize>,
    }
    #[derive(Deserialize)]
    struct Unit {
        target: UnitTarget,
    }
    #[derive(Deserialize)]
    struct UnitTarget {
        name: String,
    }

    cmd.args(subcommand.args());
    cmd.args(["--unit-graph", "-Z", "unstable-options"]);
    cmd.args(build_args);
    trace!("running {cmd:?}");
    let output = cmd.output().context("could not run cargo")?;
    if !output.status.success() {
        anyhow::bail!(
            "`cargo {} --unit-graph` failed with {}:\n{}",
            subcommand.args().join(" "),
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let graph: UnitGraph = serde_json::from_slice(&output.stdout)
        .context("could not parse the output of `cargo --unit-graph`")?;
    Ok(graph
        .roots
        .into_iter()
        .map(|root| graph.units[root].target.name.replace('-', "_"))
        .collect())
}

fn translate_without_cargo(mut options: CliOpts) -> anyhow::Result<ExitStatus> {
    ensure_rustup();
    let mut cmd = toolchain::driver_cmd()?;
    let target = match arg_value(&options.rustc_args, "--target") {
        Some(target) => target.to_owned(),
        None => {
            // Make sure the build target is explicitly set. This is needed to detect which crates
            // are proc-macro/build-script in `charon-driver`.
            cmd.arg("--target");
            cmd.arg(HOST_TARGET);
            HOST_TARGET.to_owned()
        }
    };
    if let Some(sysroot) = miri_sysroot(options.sysroot.as_deref(), &target) {
        cmd.env(CHARON_SYSROOT_VAR, sysroot);
    }
    cmd.args(std::mem::take(&mut options.rustc_args));
    cmd.env(CHARON_ARGS, serde_json::to_string(&options).unwrap());
    Ok(cmd
        .spawn()
        .expect("could not run charon-driver")
        .wait()
        .expect("failed to wait for charon-driver?"))
}

/// In the default case, or with `--sysroot=miri`, we ask Miri to build a full-MIR sysroot for the
/// given target. Returns `None` if the user chose another sysroot, or if Miri's setup failed.
fn miri_sysroot(sysroot: Option<&str>, target: &str) -> Option<PathBuf> {
    match sysroot {
        // TODO: add non-miri sysroot we build ourselves, see #1475
        None | Some("miri") => setup_miri_sysroot(target),
        Some(_) => None,
    }
}

/// A sufficiently unique string, used to control cargo caching.
fn fresh_nonce() -> String {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |duration| duration.as_nanos());
    format!("{}-{nanos}", std::process::id())
}

fn ensure_rustup() {
    // FIXME: when using rustup, ensure the toolchain has the right components installed.
    let use_rustup = which::which("rustup").is_ok();
    // This is set by the nix develop environment and the nix builder; in both cases the toolchain
    // is set up in `\$PATH` and the driver should be correctly dynamically linked.
    let correct_toolchain_is_in_path = env::var("CHARON_TOOLCHAIN_IS_IN_PATH").is_ok();

    if !use_rustup && !correct_toolchain_is_in_path {
        panic!(
            "Can't find `rustup`; please install it with your system package manager \\
            or from https://rustup.rs . \\
            If you are using nix, make sure to be in the flake-defined environment \\
            using `nix develop`.",
        )
    }
}

fn handle_exit_status(exit_status: ExitStatus) -> Result<()> {
    if exit_status.success() {
        Ok(())
    } else {
        let code = exit_status.code().unwrap_or(-1);
        // Rethrow the exit code
        std::process::exit(code);
    }
}
