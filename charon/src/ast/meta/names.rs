//! User-visible names of items.
use crate::ast::*;
use crate::pretty::Pretty;
use crate::pretty::formatter::IntoFormatter;
use derive_generic_visitor::{Drive, DriveMut, DriveTwo, OrdMismatch, Visit, VisitMut, VisitTwo};
use enum_as_inner::EnumAsInner;
use itertools::Itertools;
use serde::{Deserialize, Serialize};
use serde_state::{DeserializeState, SerializeState};
use smallvec::SmallVec;
use std::cmp::Ordering;
use std::ops::ControlFlow;
use ustr::Ustr;

generate_index_type!(Disambiguator);

// Some known names we may refer to.
/// We treat these ones specially in the `reconstruct_panic_calls` pass. See there for details.
pub static DEFAULT_MSG_PANIC_NAMES: &[&[&str]] = &[
    &["core", "panicking", "panic_default_msg"],
    &["core", "panicking", "unreachable_default_msg"],
    &["core", "panicking", "unimplemented_default_msg"],
    &["core", "panicking", "todo_default_msg"],
];
pub static BOX_ASSUME_INIT_INTO_VEC_UNSAFE: &str = "box_assume_init_into_vec_unsafe";
pub static BOX_NEW: &str = "alloc::boxed::Box::new";
pub static BOX_WRITE: &str = "alloc::boxed::Box::write";
pub static BOX_WRITE_PATTERN: &str = "alloc::boxed::_::write"; // `_` matches an impl block

/// See the comments for [Name]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("Pe"))]
pub enum PathElem {
    #[serde_state(stateless)]
    Ident(Ustr, Disambiguator),
    Impl(ImplElem),
    /// This item was obtained by instantiating its parent with the given args. The binder binds
    /// the parameters of the new items. If the binder binds nothing then this is a
    /// monomorphization.
    Instantiated(Box<Binder<GenericArgs>>),
    /// This item is only available on the given target. Only appears in multi-target mode.
    #[serde_state(stateless)]
    Target(TargetTriple),
    /// A path element that doesn't come from the source code: either a builtin type such as
    /// tuples, or an item that has no name of its own such as a closure or a vtable.
    #[serde_state(stateless)]
    Builtin(BuiltinPathElem, Disambiguator),
}

/// Used for builtin items, rather than hardcoding these as strings.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(EnumAsInner)]
#[derive(Serialize, Deserialize)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("Pe"))]
pub enum BuiltinPathElem {
    /// The tuple of the given arity.
    Tuple(usize),
    /// `str`, which is a struct containing a `[u8]` the standard library expects
    /// to be valid UTF-8.
    Str,
    /// A closure.
    Closure,
    /// A coroutine, i.e. a `#[coroutine]` closure, an `async` block or a `gen` block.
    Coroutine(CoroutineKind),
    /// A `use` declaration.
    Use,
    /// An anonymous constant.
    AnonConst,
    /// A constant that rustc promoted out of a body.
    PromotedConst,
    /// The function item we generate for a closure that is cast to a function pointer.
    ClosureAsFn,
    /// The method we add to the `Destruct` trait to hold the drop glue.
    DropGlue,
    /// The vtable struct of a trait, or the vtable global of a trait impl.
    VTable,
    /// The version of a method that is stored in a vtable.
    VTableMethod,
    /// The `drop_in_place` shim stored in a vtable.
    VTableDropShim,
    /// The fallback body of an intrinsic.
    IntrinsicFallback,
}

/// There are two kinds of `impl` blocks:
/// - impl blocks linked to a type ("inherent" impl blocks following Rust terminology):
///   ```text
///   impl<T> List<T> { ...}
///   ```
/// - trait impl blocks:
///   ```text
///   impl<T> PartialEq for List<T> { ...}
///   ```
/// We distinguish the two.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(EnumAsInner)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_prefix("ImplElem"))]
pub enum ImplElem {
    Ty(Box<Binder<Ty>>),
    Trait {
        impl_id: TraitImplId,
        impl_trait: TraitImplHeader,
        is_negative: bool,
    },
}

/// The implemented trait, bound by the impl generics.
/// Every item in a trait impl has it in its name, so we hash-cons it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[serde_state(state_implements = DedupSerializerState)]
pub struct TraitImplHeader(pub HashConsed<Binder<TraitDeclRef>>);

impl std::ops::Deref for TraitImplHeader {
    type Target = Binder<TraitDeclRef>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// An item name/path
///
/// A name really is a list of strings. However, we sometimes need to
/// introduce unique indices to disambiguate. This mostly happens because
/// of "impl" blocks:
///   ```text
///   impl<T> List<T> {
///     ...
///   }
///   ```
///
/// A type in Rust can have several "impl" blocks, and  those blocks can
/// contain items with similar names. For this reason, we need to disambiguate
/// them with unique indices. Rustc calls those "disambiguators". In rustc, this
/// gives names like this:
/// - `betree_main::betree::NodeIdCounter{impl#0}::new`
/// - note that impl blocks can be nested, and macros sometimes generate
///   weird names (which require disambiguation):
///   `betree_main::betree_utils::_#1::{impl#0}::deserialize::{impl#0}`
///
/// Finally, the paths used by rustc are a lot more precise and explicit than
/// those we expose in LLBC: for instance, every identifier belongs to a specific
/// namespace (value namespace, type namespace, etc.), and is coupled with a
/// disambiguator.
///
/// On our side, we want to stay high-level and simple: we use string identifiers
/// as much as possible, insert disambiguators only when necessary (for instance
/// when we find an "impl" block or when two loaded crates have the same name)
/// and check that the disambiguator is useless in the other situations (i.e.,
/// the disambiguator is always equal to 0).
///
/// Moreover, the items are uniquely disambiguated by their (integer) ids
/// (`TypeDeclId`, etc.), and when extracting the code we have to deal with
/// name clashes anyway. Still, we might want to be more precise in the future.
///
/// Also note that the first path element in the name is always the crate name.
#[derive(Default, Clone, PartialEq, Eq, Hash)]
#[derive(SerializeState, DeserializeState)]
#[serde_state(state_implements = DedupSerializerState)]
pub struct Name(Option<HashConsed<NameNode>>);

/// A non-empty name: the name of its parent, followed by one more path element.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[derive(SerializeState, DeserializeState)]
#[serde_state(state_implements = DedupSerializerState)]
pub struct NameNode {
    pub parent: Name,
    pub elem: PathElem,
}

impl PathElem {
    fn equals_ident(&self, id: &str) -> bool {
        match self {
            PathElem::Ident(s, d) => s == id && d.is_zero(),
            _ => false,
        }
    }

    pub fn as_monomorphized(&self) -> Option<&GenericArgs> {
        let binder = self.as_instantiated()?;
        binder.params.is_empty().then_some(&binder.skip_binder)
    }
    pub fn as_monomorphized_mut(&mut self) -> Option<&mut GenericArgs> {
        let binder = self.as_instantiated_mut()?;
        binder.params.is_empty().then_some(&mut binder.skip_binder)
    }
    pub fn is_monomorphized(&self) -> bool {
        self.as_monomorphized().is_some()
    }
}

impl Name {
    /// Convert a path like `["std", "alloc", "Box"]` to a name. Needed on occasion when crafting
    /// names that were not present in the original code.
    pub fn from_path(path: &[&str]) -> Name {
        path.iter()
            .map(|elem| PathElem::Ident(Ustr::from(elem), Disambiguator::ZERO))
            .collect()
    }

    /// The path elements of this name, starting with the crate name.
    /// This function allocates. If possible, prefer using [`elems_rev`]!
    pub fn elems(&self) -> impl DoubleEndedIterator<Item = &PathElem> + ExactSizeIterator {
        // Most names are short, so we avoid allocating!
        let elems: SmallVec<[&PathElem; 8]> = self.elems_rev().collect();
        elems.into_iter().rev()
    }

    /// The path elements of this name, starting with the last one.
    /// Unlike [`elems`], this doesn't allocate -- prefer it when possible.
    pub fn elems_rev(&self) -> impl Iterator<Item = &PathElem> {
        std::iter::successors(self.0.as_ref(), |node| node.parent.0.as_ref()).map(|node| &node.elem)
    }

    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        self.elems_rev().count()
    }

    /// If this item comes from monomorphization, return the arguments used.
    pub fn mono_args(&self) -> Option<&GenericArgs> {
        self.last()?.as_monomorphized()
    }

    pub fn first(&self) -> Option<&PathElem> {
        let node = self.0.as_ref()?;
        node.parent.first().or(Some(&node.elem))
    }

    pub fn last(&self) -> Option<&PathElem> {
        Some(&self.0.as_ref()?.elem)
    }

    /// The name without its last path element.
    pub fn parent(&self) -> Option<&Name> {
        Some(&self.0.as_ref()?.parent)
    }

    pub fn push(&mut self, elem: PathElem) {
        let parent = std::mem::take(self);
        *self = Name(Some(HashConsed::new(NameNode { parent, elem })));
    }

    pub fn pop(&mut self) -> Option<PathElem> {
        let node = self.0.take()?;
        *self = node.parent.clone();
        Some(node.elem.clone())
    }

    /// Modify the last path element of this name, if any.
    pub fn with_last_mut<R>(&mut self, f: impl FnOnce(&mut PathElem) -> R) -> Option<R> {
        Some(f(&mut self.0.as_mut()?.as_mut().elem))
    }

    /// Modify each path element of this name.
    pub fn map_elems(&mut self, f: &mut impl FnMut(&mut PathElem)) {
        // Doing it this way avoids re-interning :D
        // This is desirable as visitors use this.
        if let Some(node) = &mut self.0 {
            let mut node = node.as_mut();
            // Iterate through the parent first so that if mutating A::B to A'::B',
            // we don't also intern A::B'.
            node.parent.map_elems(f);
            f(&mut node.elem);
        }
    }

    /// Strip the trailing `PathElem::Target` from a name, if any.
    pub fn strip_target_suffix(&self) -> Option<(Name, TargetTriple)> {
        Some((self.parent()?.clone(), self.last()?.as_target()?.clone()))
    }

    /// Returns this name with the `PathElem::Instantiated` part removed, if it has one.
    pub fn uninstantiated(&self) -> &Name {
        match self.last() {
            Some(PathElem::Instantiated(_)) => self.parent().unwrap(),
            _ => self,
        }
    }

    /// Compare the name to a constant array.
    /// This ignores disambiguators.
    ///
    /// `equal`: if `true`, check that the name is equal to the ref. If `false`:
    /// only check if the ref is a prefix of the name.
    pub fn compare_with_ref_name(&self, equal: bool, ref_name: &[&str]) -> bool {
        let name: Vec<&PathElem> = self.elems().filter(|e| e.is_ident()).collect();

        if name.len() < ref_name.len() || (equal && name.len() != ref_name.len()) {
            return false;
        }

        for i in 0..ref_name.len() {
            if !name[i].equals_ident(ref_name[i]) {
                return false;
            }
        }
        true
    }

    /// Compare the name to a constant array.
    /// This ignores disambiguators.
    pub fn equals_ref_name(&self, ref_name: &[&str]) -> bool {
        self.compare_with_ref_name(true, ref_name)
    }

    /// Created an instantiated version of this name by putting a `PathElem::Instantiated` last. If
    /// the item was already instantiated, this merges the two instantiations.
    pub fn instantiate(mut self, binder: Binder<GenericArgs>) -> Self {
        let binder = if let Some(PathElem::Instantiated(old_binder)) = self.last() {
            // The params of the new binder are what we want but its args are wrong: apply them to
            // the old binder to get the correct args.
            let args = (**old_binder).clone().apply(&binder.skip_binder);
            self.pop();
            Binder {
                skip_binder: args,
                ..binder
            }
        } else {
            binder
        };
        self.push(PathElem::Instantiated(Box::new(binder)));
        self
    }

    /// Whether this names one of the items Rust builds into the language (tuples, `str`, arrays,
    /// slices) or an item we generate for one, such as its drop glue. They belong to no crate, so
    /// their name starts either with the builtin itself or with the `impl` block we generated for them.
    pub fn is_builtin(&self) -> bool {
        matches!(
            self.first(),
            Some(PathElem::Builtin(..) | PathElem::Impl(_))
        )
    }

    /// Compare two names lexicographically, comparing each pairwise element.
    /// This ordering is invariant over ID ordering.
    pub fn cmp_stable(&self, other: &Self, krate: &TranslatedCrate) -> Ordering {
        use PathElem::*;
        let fmt = &krate.into_fmt();
        let cmp_elems = |(x, y): (&PathElem, &PathElem)| match (x, y) {
            // List here all path elements that mention IDs
            (Impl(ImplElem::Ty(_)), Impl(ImplElem::Ty(_)))
            | (Impl(ImplElem::Trait { .. }), Impl(ImplElem::Trait { .. }))
            | (Instantiated(_), Instantiated(_))
                if x != y =>
            {
                // FIXME: Could we do something nicer here? We could extend the `drive_two` macro
                // to allow custom handling of variant mismatches (rn it just `Default`s)
                x.with_ctx(fmt)
                    .to_string()
                    .cmp(&y.with_ctx(fmt).to_string())
            }
            _ => x.cmp(y),
        };
        self.elems()
            .zip(other.elems())
            .map(cmp_elems)
            .find(|ord| ord.is_ne())
            .unwrap_or_else(|| self.len().cmp(&other.len()))
    }

    /// Get the last identifier of the name, if any. This is useful for error messages and such.
    /// Returns `None` if the name is empty or if the last element has no identifier to give.
    pub fn short_str(&self) -> Option<&str> {
        match self.last()? {
            PathElem::Builtin(builtin, _) => Some(builtin.ident()),
            PathElem::Ident(str, _) => Some(str),
            _ => None,
        }
    }

    /// `Name` is a complex datastructure; to inspect it we serialize it a little bit.
    /// This must only be used for debug printing; it is not reliable or exact.
    pub fn debug_repr(&self, crate_data: &TranslatedCrate) -> String {
        // Small helper
        let trait_name = |trait_id: TraitDeclId| {
            let (name, _) = crate_data
                .trait_decls
                .get(trait_id)?
                .item_meta
                .name
                .last()?
                .as_ident()?;
            Some(name.to_string())
        };

        self.elems()
            .map(|path_elem| match path_elem {
                PathElem::Ident(i, _) => i.to_string(),
                PathElem::Impl(elem) => match elem {
                    ImplElem::Trait {
                        impl_id,
                        impl_trait,
                        is_negative,
                    } => match trait_name(impl_trait.skip_binder.id) {
                        None => format!("<trait impl#{impl_id}>"),
                        Some(name) => {
                            let negative = if *is_negative { "!" } else { "" };
                            format!("<impl {negative}{name} for ??>")
                        }
                    },
                    ImplElem::Ty(..) => "<inherent impl>".to_string(),
                },
                PathElem::Instantiated(..) => "<mono>".to_string(),
                PathElem::Target(target) => target.clone(),
                PathElem::Builtin(builtin, _) => format!("<{}>", builtin.ident()),
            })
            .join("::")
    }
}

impl FromIterator<PathElem> for Name {
    fn from_iter<I: IntoIterator<Item = PathElem>>(elems: I) -> Self {
        let mut name = Name::default();
        for elem in elems {
            name.push(elem);
        }
        name
    }
}

// Visitors see a name as the list of its path elements, like a `Vec<PathElem>`.
impl<'s, V: Visit<'s, PathElem>> Drive<'s, V> for Name {
    fn drive_inner(&'s self, v: &mut V) -> ControlFlow<V::Break> {
        for elem in self.elems_rev() {
            v.visit(elem)?;
        }
        ControlFlow::Continue(())
    }
}
impl<'s, V: for<'a> VisitMut<'a, PathElem>> DriveMut<'s, V> for Name {
    fn drive_inner_mut(&'s mut self, v: &mut V) -> ControlFlow<V::Break> {
        let mut res = ControlFlow::Continue(());
        self.map_elems(&mut |elem| {
            if res.is_continue() {
                res = v.visit(elem);
            }
        });
        res
    }
}
impl<'s, V: VisitTwo<'s, PathElem, Break: OrdMismatch>> DriveTwo<'s, V> for Name {
    fn drive_two_inner(&'s self, other: &'s Self, v: &mut V) -> ControlFlow<V::Break> {
        derive_generic_visitor::drive_iter_two(self.elems(), other.elems(), v)
    }
}

impl std::fmt::Debug for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.elems()).finish()
    }
}

impl BuiltinPathElem {
    /// If this builtin name is also how Rust refers to the item, in which case we don't
    /// need to put braces around the name, as it is part of the actual path of the item.
    pub fn is_rust_name(self) -> bool {
        matches!(
            self,
            BuiltinPathElem::Str | BuiltinPathElem::Tuple(_) | BuiltinPathElem::DropGlue
        )
    }

    /// The identifier we use to refer to this element.
    pub fn ident(self) -> &'static str {
        match self {
            BuiltinPathElem::Tuple(0) => "unit",
            BuiltinPathElem::Tuple(_) => "tuple",
            BuiltinPathElem::Str => "str",
            BuiltinPathElem::Closure => "closure",
            BuiltinPathElem::Coroutine(CoroutineKind::Coroutine) => "coroutine",
            BuiltinPathElem::Coroutine(CoroutineKind::Async) => "async",
            BuiltinPathElem::Coroutine(CoroutineKind::Gen) => "gen",
            BuiltinPathElem::Coroutine(CoroutineKind::AsyncGen) => "async_gen",
            BuiltinPathElem::Use => "use",
            BuiltinPathElem::AnonConst => "const",
            BuiltinPathElem::PromotedConst => "promoted_const",
            BuiltinPathElem::ClosureAsFn => "as_fn",
            BuiltinPathElem::DropGlue => "drop_glue",
            BuiltinPathElem::VTable => "vtable",
            BuiltinPathElem::VTableMethod => "vtable_method",
            BuiltinPathElem::VTableDropShim => "vtable_drop_shim",
            BuiltinPathElem::IntrinsicFallback => "fallback",
        }
    }
}
