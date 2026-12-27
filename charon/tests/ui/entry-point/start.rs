//@ charon-args=--start-from-entry-point=lang_start
//@ rustc-args=--crate-type=bin -Zon-broken-pipe=kill
use std::process::ExitCode;

fn main() -> ExitCode {
    ExitCode::SUCCESS
}
