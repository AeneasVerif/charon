//@ revisions=poly,mono
//@ charon-args=--lift-associated-types=*
//@[mono] charon-args=--monomorphize

pub fn main_my(_args: &mut dyn Iterator<Item = String>) -> Result<(), Box<dyn core::error::Error>> {
    Ok(())
}

fn main() -> Result<(), Box<dyn core::error::Error>> {
    main_my(&mut std::env::args())
}

pub fn generic<T>(iter: &mut std::iter::Once<T>) -> &mut dyn Iterator<Item = T> {
    iter
}
