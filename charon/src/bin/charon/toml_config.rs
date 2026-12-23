//! Processing of the contents of `[package.metadata.charon]` in `Cargo.toml`.
use charon_lib::{options::CliOpts, utils::arg_value};
use serde::Deserialize;
use std::process::Command;

/// The struct used to define the options available under `[package.metadata.charon]` in
/// `Cargo.toml`. These all mirror the corresponding cli option.
#[derive(Debug, Deserialize)]
pub struct TomlConfig {
    #[serde(default)]
    pub extract_opaque_bodies: bool,
    #[serde(default)]
    pub start_from: Vec<String>,
    #[serde(default)]
    pub start_from_if_exists: Vec<String>,
    #[serde(default)]
    pub start_from_attribute: Vec<String>,
    #[serde(default)]
    pub start_from_pub: bool,
    #[serde(default)]
    pub start_from_global_ctors: bool,
    #[serde(default)]
    pub start_from_entry_point: bool,
    #[serde(default)]
    pub hide_marker_traits: bool,
    #[serde(default)]
    pub include: Vec<String>,
    #[serde(default)]
    pub opaque: Vec<String>,
    #[serde(default)]
    pub exclude: Vec<String>,
    #[serde(default)]
    pub rustc: RustcTomlConfig,
}

#[derive(Debug, Default, Deserialize)]
pub struct RustcTomlConfig {
    #[serde(default)]
    pub flags: Vec<String>,
}

impl TomlConfig {
    /// Applies the options specified in the toml file to the cli options. In case of conflict, cli
    /// options take precedence.
    pub(crate) fn apply(self, mut config: CliOpts) -> CliOpts {
        config.extract_opaque_bodies |= self.extract_opaque_bodies;
        config.start_from.extend(self.start_from);
        config
            .start_from_if_exists
            .extend(self.start_from_if_exists);
        config
            .start_from_attribute
            .extend(self.start_from_attribute);
        config.start_from_pub |= self.start_from_pub;
        config.start_from_global_ctors |= self.start_from_global_ctors;
        config.start_from_entry_point |= self.start_from_entry_point;
        config.hide_marker_traits |= self.hide_marker_traits;
        config.include.extend(self.include);
        config.opaque.extend(self.opaque);
        config.exclude.extend(self.exclude);
        config.rustc_args.extend(self.rustc.flags);
        config
    }
}

/// Read `[package.metadata.charon]`, if present, from the `Cargo.toml` that `cargo` would use with
/// these arguments, using `cargo` to run cargo.
pub(crate) fn read_toml(mut cargo: Command, cargo_args: &[String]) -> Option<TomlConfig> {
    trace!("Reading options from `[package.metadata.charon]` in `Cargo.toml`");
    cargo.args(["locate-project", "--message-format=plain"]);
    if let Some(manifest_path) = arg_value(cargo_args, "--manifest-path") {
        cargo.args(["--manifest-path", manifest_path]);
    }
    let output = cargo.output().ok()?;
    if !output.status.success() {
        // If there's no usable manifest, the actual build will report it. This also happens for
        // `-Zscript` files, which build fine but have no `Cargo.toml` to read.
        return None;
    }
    let manifest_path = String::from_utf8(output.stdout).ok()?;
    let contents = std::fs::read_to_string(manifest_path.trim_end_matches(['\r', '\n'])).ok()?;
    let full: toml::Value = toml::from_str(&contents).ok()?;
    let charon_meta = full.get("package")?.get("metadata")?.get("charon")?.clone();
    Some(charon_meta.try_into().unwrap())
}
