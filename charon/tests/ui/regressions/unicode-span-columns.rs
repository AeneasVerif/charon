//@ known-failure
// Multi-byte UTF-8, wide (double-width) characters, and tabs before a diagnostic span:
// `Loc::col` must store a Unicode scalar value offset (`CharPos`) and `Loc::to_byte` must
// index by code points rather than raw bytes or display width.
fn foo() { let _ = "ééééé"; let _ = async {}; }
fn bar() {	let _ = "🦀🦀🦀🦀"; let _ = async {}; }
