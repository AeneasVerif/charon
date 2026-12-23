//! Tests for running charon with cargo. Cases are set up by hand; this aims to test cargo-specific
//! shenanigans such as dependencies.
use anyhow::{Context, bail, ensure};
use assert_cmd::prelude::CommandCargoExt;
use charon_lib::{ast::FileName, export::CrateData, options::SerializationFormat};
use itertools::Itertools;
use libtest_mimic::Trial;
use regex::Regex;
use std::{
    error::Error,
    ffi::OsStr,
    path::{Path, PathBuf},
    process::Command,
    sync::LazyLock,
};

use util::compare_or_overwrite;
mod util;

static TESTS_DIR: &str = "tests/cargo";

use Expect::*;
enum Expect {
    Success,
    Failure,
}

struct Case {
    /// Directory to run `charon` in.
    dir: PathBuf,
    /// Path of the output pretty-llbc file.
    output_file: PathBuf,
    /// Should charon succeed or fail?
    expect: Expect,
    /// Extra arguments to pass to charon.
    charon_args: Vec<String>,
    /// Extra arguments to pass to cargo.
    cargo_args: Vec<String>,
}

fn perform_test(test_case: &Case) -> anyhow::Result<()> {
    // Clean the cargo cache to avoid caching issues.
    Command::new("cargo")
        .arg("clean")
        .current_dir(&test_case.dir)
        .status()?;
    // Call charon
    let mut cmd = Command::cargo_bin("charon")?;
    cmd.current_dir(&test_case.dir);
    cmd.arg("cargo");
    cmd.arg("--error-on-warnings");
    cmd.arg("--print-llbc");
    if matches!(test_case.expect, Failure) {
        cmd.arg("--no-serialize");
    }
    cmd.arg("--dest-file");
    cmd.arg(test_case.output_file.with_extension("llbc"));
    cmd.args(&test_case.charon_args);
    cmd.arg("--");
    cmd.args(&test_case.cargo_args);
    if matches!(test_case.expect, Failure) {
        cmd.arg("--quiet");
    }

    let cmd_str = format!(
        "charon {}",
        cmd.get_args().map(OsStr::to_string_lossy).join(" ")
    );
    let output = cmd.output()?;

    let success = output.status.success();
    let output = if success {
        output.stdout
    } else {
        output.stderr
    };
    let output = String::from_utf8(output.clone())?;
    // Hide thread id from the output.
    static RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"thread '(\w+)' \(\d+\) (panicked|has overflowed)").unwrap());
    let output = RE.replace_all(&output, "thread '$1' $2");
    // Hide rlib paths from the output.
    static RE2: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"extern location (.*) does not exist:.*\.rlib").unwrap());
    let mut output = RE2
        .replace_all(&output, "extern location $1 does not exist")
        .to_string();
    match test_case.expect {
        Success if !success => bail!("Command: `{cmd_str}`\nCompilation failed: {output}"),
        Failure if success => {
            bail!("Command: `{cmd_str}`\nCompilation succeeded but shouldn't have: {output}")
        }
        Failure if !success => {
            // Hack to avoid differences between CI and local tests.
            let current_dir = std::env::current_dir()?;
            let current_dir = current_dir.to_string_lossy();
            output = output
                .lines()
                .filter(|line| {
                    !line
                        .trim_start()
                        .starts_with("process didn't exit successfully")
                })
                .map(|line| line.replace(&*current_dir, "."))
                .join("\n");
        }
        _ => {}
    }
    compare_or_overwrite(output, &test_case.output_file)?;

    Ok(())
}

/// Check that `charon cargo` reruns the selected crate on every run, keeps its dependencies
/// cached (including host builds of selected crates), and translates a crate that was previously
/// built only as a dependency.
fn workspace_caching(dir: &Path) -> anyhow::Result<()> {
    let tmp = tempfile::tempdir()?;
    // A dedicated target dir, so that we don't race the `workspace` test.
    let target_dir = tmp.path().join("target");
    // Translate `packages` with `charon cargo`; returns the output file and cargo's stderr.
    let run = |step: &str, packages: &[&str]| -> anyhow::Result<(PathBuf, String)> {
        let dest_file = tmp.path().join(format!("{}.llbc", packages.join("-")));
        let mut cmd = Command::cargo_bin("charon")?;
        cmd.current_dir(dir)
            .env("CARGO_TARGET_DIR", &target_dir)
            .arg("cargo")
            .arg("--dest-file")
            .arg(&dest_file)
            .args(["--", "--verbose"]);
        for package in packages {
            cmd.args(["-p", package]);
        }
        let output = cmd.output()?;
        let stderr = String::from_utf8(output.stderr)?;
        ensure!(
            output.status.success(),
            "step {step}: translating {packages:?} failed:\n{stderr}"
        );
        ensure!(
            dest_file.exists(),
            "step {step}: `{}` was not written:\n{stderr}",
            dest_file.display()
        );
        Ok((dest_file, stderr))
    };

    let (crate2_file, stderr) = run("a", &["crate2"])?;
    ensure!(
        stderr.contains("Compiling crate1"),
        "step a: expected cargo to build `crate1`:\n{stderr}"
    );
    std::fs::remove_file(&crate2_file)?;
    let (_, stderr) = run("b", &["crate2"])?;
    ensure!(
        !stderr.contains("Compiling crate1"),
        "step b: expected `crate1` to stay cached:\n{stderr}"
    );
    run("c", &["crate1"])?;
    run("d", &["crate1", "crate2"])?;
    let (_, stderr) = run("e", &["crate1", "crate2"])?;
    ensure!(
        stderr.matches("--crate-name crate1 ").count() == 1,
        "step e: expected only the target build of `crate1` to rerun:\n{stderr}"
    );
    ensure!(
        !stderr.contains("--crate-name build_script_build "),
        "step e: expected `crate2`'s build script to stay cached:\n{stderr}"
    );
    Ok(())
}

/// Check that a relative `--dest-file` is resolved against the directory charon was run from,
/// not the directory of the `--manifest-path` crate.
fn dest_file_with_manifest_path(crate_dir: &Path) -> anyhow::Result<()> {
    let tmp = tempfile::tempdir()?;
    let run_dir = tmp.path().join("run");
    std::fs::create_dir(&run_dir)?;
    let output = Command::cargo_bin("charon")?
        .current_dir(&run_dir)
        // A dedicated target dir, so that we don't race the other tests.
        .env("CARGO_TARGET_DIR", tmp.path().join("target"))
        .args(["cargo", "--dest-file", "out.llbc", "--", "--manifest-path"])
        .arg(crate_dir.join("Cargo.toml"))
        .output()?;
    let stderr = String::from_utf8(output.stderr)?;
    ensure!(output.status.success(), "charon failed:\n{stderr}");
    ensure!(
        run_dir.join("out.llbc").exists(),
        "`out.llbc` was not written to the directory charon ran in:\n{stderr}"
    );
    ensure!(
        !crate_dir.join("out.llbc").exists(),
        "`out.llbc` was written next to the manifest instead"
    );
    Ok(())
}

/// Check that `[package.metadata.charon]` is read from the manifest that cargo finds, rather than
/// from the directory charon was run from.
fn toml_config_from_manifest(crate_dir: &Path) -> anyhow::Result<()> {
    let tmp = tempfile::tempdir()?;
    let manifest_path = format!("--manifest-path={}", crate_dir.join("Cargo.toml").display());
    let runs: [(&Path, &[&str]); 2] = [
        (&crate_dir.join("src"), &[]),
        (tmp.path(), &[&manifest_path]),
    ];
    for (run_dir, cargo_args) in runs {
        // The crate only compiles with the rustc flags from its `Cargo.toml`.
        let output = Command::cargo_bin("charon")?
            .current_dir(run_dir)
            // A dedicated target dir, so that we don't race the `toml` test.
            .env("CARGO_TARGET_DIR", tmp.path().join("target"))
            .args(["cargo", "--print-llbc", "--no-serialize", "--"])
            .args(cargo_args)
            .output()?;
        let stdout = String::from_utf8(output.stdout)?;
        let stderr = String::from_utf8(output.stderr)?;
        ensure!(
            output.status.success(),
            "charon failed in `{}`:\n{stderr}",
            run_dir.display()
        );
        // `start_from` from the `Cargo.toml` leaves this module out.
        ensure!(
            !stdout.contains("::excluded::"),
            "`start_from` was ignored in `{}`:\n{stdout}",
            run_dir.display()
        );
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let root: PathBuf = PathBuf::from(TESTS_DIR).canonicalize()?;
    let mktest = |name: &str,
                  dir: PathBuf,
                  charon_args: &[String],
                  cargo_args: &[String],
                  expect: Expect| {
        let charon_args = charon_args.to_vec();
        let cargo_args = cargo_args.to_vec();
        let output_file = root.join(format!("{name}.out"));
        Trial::test(name, move || {
            let case = Case {
                dir,
                output_file,
                expect,
                charon_args,
                cargo_args,
            };
            perform_test(&case).map_err(|err| err.into())
        })
    };
    let issue_1298 = {
        let name = "issue-1298-absolute-path-for-generated-files";
        let dir = root.join(name);
        let output_file = root.join(format!("{name}.out"));
        Trial::test(name, move || {
            let result: anyhow::Result<()> = (|| {
                let case = Case {
                    dir,
                    output_file: output_file.clone(),
                    expect: Success,
                    charon_args: vec![],
                    cargo_args: vec![],
                };
                perform_test(&case)?;

                // Issue #1298: a file generated under OUT_DIR should be recorded
                // relative to the crate directory.
                let crate_data = CrateData::deserialize_from_file(
                    &output_file.with_extension("llbc"),
                    SerializationFormat::Json,
                )?;
                let generated_file = crate_data
                    .translated
                    .files
                    .iter()
                    .find(|file| match &file.name {
                        FileName::Local(path) => {
                            path.file_name() == Some(OsStr::new("generated.rs"))
                        }
                        _ => false,
                    })
                    .with_context(|| {
                        let paths = crate_data
                            .translated
                            .files
                            .iter()
                            .map(|file| file.name.to_string())
                            .join(", ");
                        format!("could not find generated.rs in translated files: {paths}")
                    })?;
                let FileName::Local(path) = &generated_file.name else {
                    unreachable!();
                };
                ensure!(
                    !path.is_absolute(),
                    "expected generated.rs to be recorded as a relative path, got {}",
                    path.display()
                );
                ensure!(
                    path.starts_with("target"),
                    "expected generated.rs to be recorded relative to the crate directory, got {}",
                    path.display()
                );
                Ok(())
            })();
            result.map_err(|err| err.into())
        })
    };
    let tests = vec![
        mktest("build-script", root.join("build-script"), &[], &[], Success),
        mktest(
            "dependencies",
            root.join("dependencies"),
            &[],
            &["--features=test_feature".to_owned()],
            Success,
        ),
        mktest(
            "error-dependencies",
            root.join("error-dependencies"),
            &[],
            &[],
            Failure,
        ),
        mktest("toml", root.join("toml"), &[], &[], Success),
        {
            let dir = root.join("toml");
            Trial::test("toml-config-from-manifest", move || {
                toml_config_from_manifest(&dir).map_err(|err| err.into())
            })
        },
        mktest("unsafe_", root.join("unsafe_"), &[], &[], Success),
        mktest(
            "workspace",
            root.join("workspace"),
            &[
                "--extract-opaque-bodies".to_owned(),
                // Keep the panic functions called by built-in checks opaque.
                "--opaque=core::panicking".to_owned(),
            ],
            &["--package=crate2".to_owned()],
            Success,
        ),
        {
            let dir = root.join("workspace");
            Trial::test("workspace-caching", move || {
                workspace_caching(&dir).map_err(|err| err.into())
            })
        },
        mktest(
            "issue-396-lib-bin",
            root.join("issue-396-lib-bin"),
            &[],
            &[],
            Success,
        ),
        mktest(
            "issue-412-dup-deps",
            root.join("issue-412-dup-deps"),
            &["--include=mydup".to_owned()],
            &[],
            Success,
        ),
        mktest(
            "merge-crates",
            root.join("merge-crates"),
            &[
                "--preset=aeneas".to_owned(),
                "--merge-crates".to_owned(),
                "--include=crate_a".to_owned(),
            ],
            &["--workspace".to_owned()],
            Success,
        ),
        mktest(
            "merge-crates-start-from",
            root.join("merge-crates-start-from"),
            &[
                "--preset=aeneas".to_owned(),
                "--merge-crates".to_owned(),
                "--start-from=crate_b::entry".to_owned(),
                "--start-from={impl crate_a::Describe for crate_b::Thing}".to_owned(),
            ],
            &["--workspace".to_owned()],
            Success,
        ),
        mktest(
            "merge-crates-multi-targets",
            root.join("merge-crates-multi-targets"),
            &[
                "--merge-crates".to_owned(),
                "--targets=x86_64-unknown-linux-gnu,i686-unknown-linux-gnu".to_owned(),
            ],
            &["--workspace".to_owned()],
            Success,
        ),
        mktest(
            "multi-targets",
            root.join("multi-targets"),
            &[
                "--targets=i686-unknown-linux-gnu,x86_64-apple-darwin,riscv64gc-unknown-none-elf"
                    .to_owned(),
            ],
            &[],
            Success,
        ),
        {
            let dir = root.join("unsafe_");
            Trial::test("dest-file-with-manifest-path", move || {
                dest_file_with_manifest_path(&dir).map_err(|err| err.into())
            })
        },
        issue_1298,
        mktest(
            "test-attributes",
            root.join("test-attributes"),
            &[],
            &["--tests".to_owned()],
            Success,
        ),
        mktest(
            "test-mode",
            root.join("test-mode"),
            &[
                "--test".to_owned(),
                "--start-from-attribute=test".to_owned(),
            ],
            &["--lib".to_owned()],
            Success,
        ),
        mktest("cdylib-dep", root.join("cdylib-dep"), &[], &[], Success),
    ];

    let args = libtest_mimic::Arguments::from_args();
    libtest_mimic::run(&args, tests).exit()
}
