//! Evaluate constants with rustc and read their values back into structured [`Const`]s.
//!
//! The entry point is [`ConstReader::read`], which evaluates a [`ConstSource`] and reads the
//! result either as a structured value or as raw bytes (see [`ReadMode`]).
#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_attr_ir;
extern crate rustc_const_eval;
extern crate rustc_data_structures;
extern crate rustc_hir;
extern crate rustc_middle;
extern crate rustc_span;

mod eval;
mod memory;
mod pointer;
mod valtree;

pub use eval::promoted_body;

use rustc_abi::{ExternAbi, FieldIdx, Size, VariantIdx};
use rustc_hash::FxHashMap;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{self, interpret};
use rustc_middle::ty::{self, Ty, TyCtxt};

/// The options that affect how constants are read.
#[derive(Debug, Clone, Copy, Default)]
pub struct Config {
    /// Whether to refer to anonymous allocations (e.g. the bytes of `b"foo"`) as globals, or to
    /// inline their contents at each use.
    pub anon_allocs_as_globals: bool,
}

/// What we decided about anonymous allocations.
#[derive(Default, Clone)]
pub struct ReaderState<'tcx>(std::rc::Rc<std::cell::RefCell<Allocs<'tcx>>>);

#[derive(Default)]
struct Allocs<'tcx> {
    /// The global we emit for the anonymous allocations of each key: the allocation it stands
    /// for, and the type at which we view it.
    globals: FxHashMap<AllocKey, (interpret::AllocId, Ty<'tcx>)>,
    /// Cache of the key of each allocation, to avoid rehashing possibly large contents.
    keys: FxHashMap<interpret::AllocId, AllocKey>,
}

/// What identifies the global of an anonymous allocation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum AllocKey {
    /// A unique allocation whose identity is itself.
    Unique(interpret::AllocId),
    /// Immutable anon consts are identified by their content. This lets us deduplicate anon consts
    /// that have the same contents, which is sound given they have no guarantee of address identity.
    Deduplicatable(rustc_data_structures::fingerprint::Fingerprint),
}

/// Evaluates and reads constants in a given typing environment.
#[derive(Clone)]
pub struct ConstReader<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub typing_env: ty::TypingEnv<'tcx>,
    pub config: Config,
    pub state: ReaderState<'tcx>,
}

impl<'tcx> ConstReader<'tcx> {
    pub fn new(
        tcx: TyCtxt<'tcx>,
        typing_env: ty::TypingEnv<'tcx>,
        config: Config,
        state: ReaderState<'tcx>,
    ) -> Self {
        ConstReader {
            tcx,
            typing_env,
            config,
            state,
        }
    }
}

/// A constant that we can ask rustc to evaluate.
#[derive(Debug, Clone, Copy)]
pub enum ConstSource<'tcx> {
    /// A `const` item or associated const.
    Item {
        def_id: DefId,
        args: ty::GenericArgs<'tcx>,
    },
    /// A promoted constant in the body of `def_id`.
    Promoted {
        def_id: DefId,
        args: ty::GenericArgs<'tcx>,
        promoted: mir::Promoted,
    },
    /// The contents of a global, viewed at type [`ConstReader::global_ty`].
    Global(GlobalRef),
    /// A type-system constant, e.g. an array length or an inline `const {}` block.
    TyConst(ty::AliasConst<'tcx>),
    /// An already-evaluated type-system constant.
    ValTree(ty::Value<'tcx>),
    /// An already-evaluated constant, e.g. found in MIR.
    Value(mir::ConstValue, Ty<'tcx>),
}

/// How to read back an evaluated constant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReadMode {
    /// As a structured value (literals, ADTs, references...).
    Structured,
    /// As raw bytes ([`ConstKind::Memory`]).
    Bytes,
}

/// Why [`ConstReader::read`] failed.
#[derive(Debug)]
pub enum ReadError<'tcx> {
    /// Rustc can't evaluate the constant, e.g. because it is generic, its evaluation failed, or
    /// it is an extern static.
    NotEvaluable,
    /// The const-eval interpreter can't load the evaluated value, e.g. because its type is too
    /// generic to have a layout.
    NotLoadable,
    /// The interpreter failed while reading back the evaluated value.
    Read(interpret::InterpErrorInfo<'tcx>),
}

impl<'tcx> From<interpret::InterpErrorInfo<'tcx>> for ReadError<'tcx> {
    fn from(err: interpret::InterpErrorInfo<'tcx>) -> Self {
        ReadError::Read(err)
    }
}

/// A constant of type `ty`, read back from its evaluated representation.
#[derive(Debug, Clone)]
pub struct Const<'tcx> {
    pub ty: Ty<'tcx>,
    pub kind: ConstKind<'tcx>,
}

/// The value of a constant. A pattern-typed value read from memory keeps its pattern type, and its
/// kind is that of the base type; when read from a valtree it is read at the base type.
#[derive(Debug, Clone)]
pub enum ConstKind<'tcx> {
    /// A boolean, character, integer or float.
    Scalar(ty::ScalarInt),
    /// A pointer without provenance, i.e. a plain address.
    PtrNoProvenance(u128),
    /// A string slice.
    Str(String),
    /// A `str` constant that isn't valid UTF-8.
    ByteStr(Vec<u8>),
    /// A struct, enum, tuple, closure, array or slice. `variant` is set for structs and enums.
    Aggregate {
        variant: Option<VariantIdx>,
        fields: Vec<Const<'tcx>>,
    },
    /// An array of `count >= 2` copies of `value`.
    Repeat { value: Box<Const<'tcx>>, count: u64 },
    /// A function item. This is a ZST, unlike `FnPtr`.
    FnDef {
        def: DefId,
        args: ty::GenericArgs<'tcx>,
    },
    /// A function pointer.
    FnPtr(FnTarget<'tcx>),
    /// The `TypeId` of this type.
    TypeId(Ty<'tcx>),
    /// A valid reference or raw pointer; `ty` tells which.
    Ptr {
        target: PtrTarget<'tcx>,
        /// For a wide pointer, how to recover it from a thin pointer to the target.
        unsize: Option<Unsize<'tcx>>,
    },
    /// A cast of the thin pointer `ptr` to the pointer type `ty`. With `unsize`, this is an
    /// unsizing cast.
    PtrCast {
        ptr: Box<Const<'tcx>>,
        unsize: Option<Unsize<'tcx>>,
    },
    /// The raw bytes of the value. Used for values that have no structured representation (e.g.
    /// unions).
    Memory(Vec<Byte<'tcx>>),
    /// A valid constant that we can't represent.
    Unsupported(&'static str),
}

impl<'tcx> ConstKind<'tcx> {
    /// A `str` constant with the given bytes.
    fn str(bytes: Vec<u8>) -> Self {
        match String::from_utf8(bytes) {
            Ok(str) => ConstKind::Str(str),
            Err(err) => ConstKind::ByteStr(err.into_bytes()),
        }
    }

    /// The value of the function item type `ty`.
    fn fn_def(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Self {
        let ty::FnDef(def, args) = *ty.kind() else {
            unreachable!("expected a function item type, got {ty:?}")
        };
        ConstKind::FnDef {
            def,
            // Note: loss of precision, we erase the bound vars.
            args: rustc_trait_elaboration::erase_free_regions(tcx, args.skip_binder()),
        }
    }
}

/// What a pointer points to.
#[derive(Debug, Clone)]
pub enum PtrTarget<'tcx> {
    /// A place inside a global (anything with provenance): `projections` applied to the allocation
    /// of `target`, whose type is `ty`. Allocations without contents have type `()`.
    Global {
        target: AllocTarget<'tcx>,
        ty: Ty<'tcx>,
        projections: ProjectionPath<'tcx>,
    },
    /// The value behind the pointer, when we don't refer to its global by name.
    Inline(Box<Const<'tcx>>),
}

/// Projections from a global to a place inside it.
pub type ProjectionPath<'tcx> = Vec<(Projection<'tcx>, Ty<'tcx>)>;

/// A projection applied to a pointer.
#[derive(Debug, Clone)]
pub enum Projection<'tcx> {
    /// A field of a struct, tuple or closure, or of the given variant of an enum.
    Field(Option<VariantIdx>, FieldIdx),
    /// An element of an array.
    Index(u64),
    /// The subarray `array[from..to]`.
    Subslice { from: u64, to: u64 },
    /// The place located `count * size_of::<ty>()` bytes after the current place, or `count`
    /// bytes if `ty` is `None`, at the type given with the projection. If `in_bounds` is `false`,
    /// this may point outside of the allocation.
    Offset {
        count: i64,
        ty: Option<Ty<'tcx>>,
        in_bounds: bool,
    },
}

/// The unsizing that turns a thin pointer to the target of a pointer into the actual wide pointer:
/// the unsized tail `to` of the pointee was unsized from the sized type `from`.
#[derive(Debug, Clone, Copy)]
pub struct Unsize<'tcx> {
    pub from: Ty<'tcx>,
    pub to: Ty<'tcx>,
}

/// A byte of an evaluated constant, in the MiniRust sense.
#[derive(Debug, Clone, Copy)]
pub enum Byte<'tcx> {
    /// An uninitialized byte (e.g. padding, or the bytes of a union not covered by the active
    /// field).
    Uninit,
    /// A concrete byte value.
    Value(u8),
    /// A byte of a pointer at the given offset into the given allocation. The `u8` is the index of
    /// this byte within the pointer.
    Ptr(AllocTarget<'tcx>, Size, u8),
}

/// A global allocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GlobalRef {
    /// A static item.
    Static(DefId),
    /// An allocation without a corresponding static item: a referenced constant, a `str` literal,
    /// or a promoted static (e.g. the `[1, 2]` in `static S: &[u8] = &[1, 2]`).
    Alloc(interpret::AllocId),
}

/// The function a function pointer points to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FnTarget<'tcx> {
    /// The function of an instance.
    Instance(ty::Instance<'tcx>),
    /// A stateless closure, with the given def id and generic arguments, coerced to a function
    /// pointer. The function is then a shim that has no `DefId`.
    ClosureAsFn(DefId, ty::GenericArgs<'tcx>),
}

impl<'tcx> FnTarget<'tcx> {
    /// The target of a pointer to `instance`. `ptr_ty` is the type of the pointer, if known.
    fn new(instance: ty::Instance<'tcx>, ptr_ty: Option<Ty<'tcx>>) -> Self {
        match instance.def {
            // FIXME: in raw memory we don't know the type of the pointer, so we assume
            // we are going to the FnOnce shim
            ty::InstanceKind::Shim(ty::ShimKind::ClosureOnce { .. }) => {
                let ty::Closure(def_id, args) = *instance.args.type_at(0).kind() else {
                    unreachable!("ClosureOnce shim on non-closure")
                };
                let is_call_once = ptr_ty.is_some_and(
                    |ty| matches!(ty.kind(), ty::FnPtr(_, hdr) if hdr.abi() == ExternAbi::RustCall),
                );
                // Only non-capturing closures can be coerced to function pointers.
                if args.as_closure().upvar_tys().is_empty() && !is_call_once {
                    FnTarget::ClosureAsFn(def_id, args)
                } else {
                    FnTarget::Instance(instance)
                }
            }
            _ => FnTarget::Instance(instance),
        }
    }

    /// The type of function pointers to this function.
    pub fn fn_ptr_ty(self, tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>) -> Ty<'tcx> {
        let sig = match self {
            FnTarget::Instance(instance) => instance.ty(tcx, typing_env).fn_sig(tcx),
            FnTarget::ClosureAsFn(_, args) => {
                tcx.signature_unclosure(args.as_closure().sig(), rustc_hir::Safety::Safe)
            }
        };
        Ty::new_fn_ptr(tcx, sig)
    }
}

/// What an allocation stands for, from the point of view of pointers into it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AllocTarget<'tcx> {
    /// A function.
    Fn(FnTarget<'tcx>),
    /// A global.
    Global(GlobalRef),
    /// A vtable. It's UB to read a vtable's data, so these are only reachable as provenance.
    VTable(Ty<'tcx>, &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>),
    /// The allocation backing a `TypeId`.
    TypeId(Ty<'tcx>),
}
