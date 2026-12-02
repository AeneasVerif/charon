use crate::ast::*;
use derive_generic_visitor::{Drive, DriveMut, DriveTwo};
use enum_as_inner::EnumAsInner;
use serde::{Deserialize, Serialize};

/// `#[inline]` built-in attribute.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub enum InlineAttr {
    /// `#[inline]`
    Hint,
    /// `#[inline(never)]`
    Never,
    /// `#[inline(always)]`
    Always,
}

/// Attributes (`#[...]`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[derive(EnumAsInner)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("Attr"))]
pub enum Attribute {
    /// Do not translate the body of this item.
    /// Written `#[charon::opaque]`
    Opaque,
    /// Do not translate this item at all.
    /// Written `#[charon::exclude]`
    Exclude,
    /// Provide a new name that consumers of the llbc can use.
    /// Written `#[charon::rename("new_name")]`
    Rename(String),
    /// For enums only: rename the variants by pre-pending their names with the given prefix.
    /// Written `#[charon::variants_prefix("prefix_")]`.
    VariantsPrefix(String),
    /// Same as `VariantsPrefix`, but appends to the name instead of pre-pending.
    VariantsSuffix(String),
    /// The structure is treated as a transparent wrapper around its sole field.
    /// Written `#[charon::transparent]`.
    Transparent,
    /// An item annotated with `#[charon::contract(kind = "...", parent)]` or
    /// `#[charon::contract(kind = "...", for = "...")]`. This makes it a contract for the target
    /// item.
    IsContract {
        kind: String,
        target: MaybeAssocItemId,
    },
    /// An item that has a contract that applies to it. The referenced item is the function that
    /// specifies the contract.
    HasContract { kind: String, contract: FunDeclId },
    /// A doc-comment such as `/// ...`.
    DocComment(String),
    /// A built-in attribute, as set by rustc. We only translate a subset of all attributes.
    ///
    /// Note that `#[test]` gets desugared by rustc. To find functions with `#[test]`, look
    /// instead for `RustcTestEntrypointMarker`.
    Builtin(from_rustc::AttributeKind),
    /// None of the above.
    Unknown(RawAttribute),
}

/// A general attribute.
#[derive(Debug, Clone, PartialEq, Eq)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub struct RawAttribute {
    pub path: String,
    /// The arguments passed to the attribute, if any. We don't distinguish different delimiters or
    /// the `path = lit` case.
    pub args: Option<String>,
}

/// Information about the attributes and visibility of an item, field or variant..
#[derive(Debug, Default, Clone)]
#[derive(Serialize, Deserialize, Drive, DriveMut, DriveTwo)]
pub struct AttrInfo {
    /// Attributes (`#[...]`).
    pub attributes: Vec<Attribute>,
    /// Inline hints (on functions only).
    pub inline: Option<InlineAttr>,
    /// The name computed from `charon::rename` and `charon::variants_prefix` attributes, if any.
    /// This provides a custom name that can be used by consumers of llbc. E.g. Aeneas uses this to
    /// rename definitions in the extracted code.
    pub rename: Option<String>,
    /// Whether this item is declared public. Impl blocks and closures don't have visibility
    /// modifiers; we arbitrarily set this to `false` for them.
    ///
    /// Note that this is different from being part of the crate's public API: to be part of the
    /// public API, an item has to also be reachable from public items in the crate root. For
    /// example:
    /// ```rust,ignore
    /// mod foo {
    ///     pub struct X;
    /// }
    /// mod bar {
    ///     pub fn something(_x: super::foo::X) {}
    /// }
    /// pub use bar::something; // exposes `X`
    /// ```
    /// Without the `pub use ...`, neither `X` nor `something` would be part of the crate's public
    /// API (this is called "pub-in-priv" items). With or without the `pub use`, we set `public =
    /// true`; see `exported` for whether the item is part of the public API.
    pub public: bool,
    /// Whether this item can be named or used (for impls) from outside its crate. In the example
    /// above, `X` and `something` are exported iff the `pub use` is present.
    pub exported: bool,
}

impl Attribute {
    /// Whether this attribute is unsafe to apply (safety.unsafe-attribute), as listed in
    /// attributes.safety (<https://doc.rust-lang.org/reference/attributes.html>).
    pub fn is_unsafe_to_apply(&self) -> bool {
        use from_rustc::AttributeKind::*;
        matches!(
            self,
            Attribute::Builtin(
                ExportName { .. }
                    | LinkSection { .. }
                    | Naked(..)
                    | NoMangle(..)
                    | TargetFeature {
                        was_forced: true,
                        ..
                    }
            )
        )
    }
}

impl AttrInfo {
    pub fn dummy_private() -> Self {
        AttrInfo {
            public: false,
            exported: false,
            ..Default::default()
        }
    }

    pub fn dummy_public() -> Self {
        AttrInfo {
            public: true,
            exported: true,
            ..Default::default()
        }
    }
}
