//@ aux-crate=skip-unit-constructors-aux.rs
//@ charon-args=--start-from=skip_unit_constructors_aux --include=skip_unit_constructors_aux --consts=initializers
// Make sure we don't translate the constructor constants of unit variants when exploring module children.
extern crate skip_unit_constructors_aux;
