use crate::ast::*;
use derive_generic_visitor::{Drive, DriveMut, DriveTwo};
use serde_state::DeserializeState;
use serde_state::SerializeState;

/// A function definition
#[derive(Debug, Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct FunDecl {
    pub def_id: FunDeclId,
    /// The meta data associated with the declaration.
    pub item_meta: ItemMeta,
    pub generics: GenericParams,
    /// The signature contains the inputs/output types and ABI details.
    pub signature: Box<FunSig>,
    /// The function kind: "regular" function, trait method declaration, etc.
    pub src: FunSource,
    /// The function body.
    pub body: Body,
}

/// A function signature.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
pub struct FunSig {
    /// Is the function unsafe or not
    pub is_unsafe: bool,
    /// The calling convention of this function.
    #[serde_state(stateless)]
    pub abi: from_rustc::ExternAbi,
    /// Whether this is a C-variadic function (its last parameter is `...`).
    pub is_variadic: bool,
    pub inputs: Vec<Ty>,
    pub output: Ty,
}

/// Where a given function came from.
#[derive(Debug, Clone)]
#[derive(SerializeState, DeserializeState, Drive, DriveMut, DriveTwo)]
#[cfg_attr(feature = "charon_on_charon", charon::variants_suffix("Fun"))]
pub enum FunSource {
    /// A normal function.
    Normal,
    /// A synthetic function representing an ADT constructor.
    AdtConstructor,
    /// A method in an inherent implementation.
    InherentImpl {
        /// The self type of the impl block.
        self_ty: Ty,
    },
    /// A default method in a trait declaration.
    TraitDefault {
        /// The trait declaration this item belongs to.
        trait_ref: TraitDeclRef,
        /// The method this corresponds to.
        // TODO: also include method generics so we can recover a full `FnPtr::TraitMethod`
        item_id: TraitMethodId,
    },
    /// A method in a trait implementation.
    TraitImpl {
        /// The trait implementation the method belongs to.
        impl_ref: TraitImplRef,
        /// The trait declaration that the impl block implements.
        trait_ref: TraitDeclRef,
        /// The method this corresponds to.
        // TODO: also include method generics so we can recover a full `FnPtr::TraitMethod`
        item_id: TraitMethodId,
        /// True if the trait decl had a default implementation for this method and this item is a
        /// copy of the default item.
        reuses_default: bool,
    },
    /// Wraps a concrete implementation of a method into a function that takes `dyn Trait` as its
    /// `Self` type. This shim casts the receiver to the known concrete type and calls the real
    /// method.
    VTableShim,
    /// Wraps a virtual call or a `#[track_caller]` function so it can be called through a
    /// function pointer. For `#[track_caller]`, the shim passes the definition's location.
    ReifyShim,
    /// The initializer for a global.
    GlobalInitializer(GlobalDeclRef),
    /// A target-specific variant behind a `TargetDispatch` façade. The dispatcher is the function
    /// with the `Body::TargetDispatch` body that dispatches to this function.
    TargetDependent { dispatcher: FunDeclRef },
}

impl FunDecl {
    /// Replace the generic parameters of this function with the ones given by the binder.
    pub fn substitute_params(self, subst: Binder<GenericArgs>) -> Self {
        let FunDecl {
            def_id,
            item_meta,
            generics: _,
            signature,
            src,
            body,
        } = self;
        let signature = signature.substitute(&subst.skip_binder);
        let src = src.substitute(&subst.skip_binder);
        let body = body.substitute(&subst.skip_binder);
        FunDecl {
            def_id,
            item_meta,
            generics: subst.params,
            signature,
            src,
            body,
        }
    }

    /// Whether this function is unsafe to call, because it is declared `unsafe` (safety.unsafe-call),
    /// or because it is a safe `#[target_feature]` function (safety.unsafe-target-feature-call). This
    /// may be overriden at the call site, if we can statically discharge the unsafety (see [`CallSafety`]).
    pub fn is_unsafe_to_call(&self, _krate: &TranslatedCrate) -> bool {
        self.signature.is_unsafe
    }

    /// Whether this function is unsafe to declare.
    pub fn is_unsafe_to_declare(&self, _krate: &TranslatedCrate) -> bool {
        // The initializer of a global is part of the global's declaration.
        !matches!(self.src, FunSource::GlobalInitializer(_))
            && self.item_meta.is_unsafe_to_declare()
    }

    /// The function pointer signature of this item, binding its late-bound regions.
    pub fn as_fn_ptr(&self) -> RegionBinder<FunSig> {
        struct RebindLateRegions<'a> {
            late_regions: &'a IndexVec<RegionId, Option<RegionId>>,
        }

        impl VarsVisitor for RebindLateRegions<'_> {
            fn visit_region_var(&mut self, var: RegionDbVar) -> Option<Region> {
                let DeBruijnVar::Bound(depth, id) = var else {
                    return None;
                };
                if depth == DeBruijnId::one() {
                    self.late_regions[id].map(|id| Region::Var(DeBruijnVar::new_at_zero(id)))
                } else {
                    None
                }
            }
        }

        let mut regions = IndexVec::new();
        let late_regions = self.generics.regions.map_ref(|param| {
            if param.late_bound {
                Some(regions.push_with(|index| RegionParam {
                    index,
                    ..param.clone()
                }))
            } else {
                None
            }
        });
        let mut signature = self.signature.as_ref().clone().move_under_binder();
        signature.visit_vars(&mut RebindLateRegions {
            late_regions: &late_regions,
        });
        RegionBinder {
            regions,
            // Late-bound regions are guaranteed to not be involved in any non-implied outlives
            // relations.
            outlives: Vec::new(),
            skip_binder: signature,
        }
    }
}

impl from_rustc::ExternAbi {
    pub fn rust() -> Self {
        Self::Rust
    }

    pub fn is_rust(&self) -> bool {
        matches!(self, Self::Rust)
    }

    pub fn rust_name(&self) -> &str {
        macro_rules! unwind {
            ($name:literal, $unwind:expr) => {
                if $unwind {
                    concat!($name, "-unwind")
                } else {
                    $name
                }
            };
        }
        match *self {
            Self::Rust => "Rust",
            Self::C { unwind } => unwind!("C", unwind),
            Self::System { unwind } => unwind!("system", unwind),
            Self::RustCall => "rust-call",
            Self::RustCold => "rust-cold",
            Self::RustInvalid => "rust-invalid",
            Self::RustPreserveNone => "rust-preserve-none",
            Self::RustTail => "tail",
            Self::LlvmIntrinsic => "llvm-intrinsic",
            Self::Custom => "custom",
            Self::EfiApi => "efiapi",
            Self::Swift => "Swift",
            Self::Aapcs { unwind } => unwind!("aapcs", unwind),
            Self::CmseNonSecureCall => "cmse-nonsecure-call",
            Self::CmseNonSecureEntry => "cmse-nonsecure-entry",
            Self::GpuKernel => "gpu-kernel",
            Self::PtxKernel => "ptx-kernel",
            Self::AvrInterrupt => "avr-interrupt",
            Self::AvrNonBlockingInterrupt => "avr-non-blocking-interrupt",
            Self::Msp430Interrupt => "msp430-interrupt",
            Self::RiscvInterruptM => "riscv-interrupt-m",
            Self::RiscvInterruptS => "riscv-interrupt-s",
            Self::X86Interrupt => "x86-interrupt",
            Self::Cdecl { unwind } => unwind!("cdecl", unwind),
            Self::Stdcall { unwind } => unwind!("stdcall", unwind),
            Self::Fastcall { unwind } => unwind!("fastcall", unwind),
            Self::Thiscall { unwind } => unwind!("thiscall", unwind),
            Self::Vectorcall { unwind } => unwind!("vectorcall", unwind),
            Self::SysV64 { unwind } => unwind!("sysv64", unwind),
            Self::Win64 { unwind } => unwind!("win64", unwind),
        }
    }
}
