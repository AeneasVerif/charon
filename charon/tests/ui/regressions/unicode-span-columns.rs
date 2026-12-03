//@ known-failure
// Multi-byte UTF-8 characters before a diagnostic span used to cause `Loc::to_byte` to treat
// character columns as raw byte offsets, shifting the rendered span (or landing mid-character).
fn foo() { let _ = "ééééé"; let _ = async {}; }
