//! Read the MIR of local items even once rustc steals it.
//!
//! Rustc steals the MIR of a local item once a later pass needs it, and panics if another thread
//! is reading that same MIR. To not have to worry about this, we override the queries that get
//! bodies and store copies. This allows peacefully reading any MIR phase, without fear of stealing.
//!
//! This crate has three components. [`override_providers`] sets up the query overrides, that for now
//! have no effect. Then, once [`start_snatching`] is called and until the returned guard is dropped,
//! any attempt at stealing the selected MIR level will first clone the body into the bodysnatcher's cache.
//! Finally, [`read_body`]/[`read_promoted`] can be used during that time to get the selected body,
//! guaranteed to always be available (if [`start_snatching`] got called before any stealing happened).
//! Once the `start_snatching` guard is dropped, the body cache is discarded and the queries return
//! to their normal stealing behavior.
//!
//! Note that for now this only allows caching one MIR level at a time. [`read_body`] uses the level
//! that [`start_snatching`] was configured with.
#![feature(rustc_private)]

extern crate rustc_data_structures;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_interface;
extern crate rustc_middle;

use rustc_data_structures::steal::Steal;
use rustc_hash::FxHashMap;
use rustc_hir::def_id::LocalDefId;
use rustc_interface::DEFAULT_QUERY_PROVIDERS;
use rustc_middle::mir::{Body, Promoted};
use rustc_middle::ty::{InstanceKind, TyCtxt};
use rustc_middle::util::Providers;
use std::mem::DropGuard;
use std::sync::RwLock;

/// A level of MIR.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirLevel {
    Built,
    Promoted,
    Elaborated,
    Optimized,
}

/// What identifies a body.
type BodyId = (LocalDefId, Option<Promoted>);

/// The copies of the MIR rustc stole while we read it.
/// The `'static` stands for the `'tcx` of the `TyCtxt` held by the guard of `start_snatching`.
struct Stolen {
    /// The level of the bodies we read.
    level: MirLevel,
    /// The bodies at `level` (and their promoted constants).
    /// Note promoted constants are only cached at level `MirLevel::Promoted`, since
    /// as don't exist as `Built`/`Optimized`, and never get stolen as `Elaborated`.
    bodies: FxHashMap<BodyId, Body<'static>>,
}

impl Stolen {
    fn insert<'tcx>(&mut self, id: BodyId, body: &Body<'tcx>) {
        // SAFETY: see `Stolen`.
        let body = unsafe { std::mem::transmute::<Body<'tcx>, Body<'static>>(body.clone()) };
        self.bodies.insert(id, body);
    }
}

/// We use this lock to avoid concurrently reading a body that we are in the process of
/// stealing. This lock is never held while running queries!
static STOLEN: RwLock<Option<Stolen>> = RwLock::new(None);

/// Start reading the MIR of local items at `level`, until the returned guard is dropped. The guard
/// holds `tcx` so that it can't outlive it, which would leave copies pointing into its freed arenas
/// (don't leak it!).
pub fn start_snatching<'tcx>(
    tcx: TyCtxt<'tcx>,
    level: MirLevel,
) -> DropGuard<TyCtxt<'tcx>, impl FnOnce(TyCtxt<'tcx>)> {
    *STOLEN.write().unwrap() = Some(Stolen {
        level,
        bodies: Default::default(),
    });
    DropGuard::new(tcx, |_| {
        // Tolerate poisoned locks, as we may be unwinding.
        *STOLEN.write().unwrap_or_else(|e| e.into_inner()) = None;
    })
}

/// Compute the bodies at the level configured in [`start_snatching`], in parallel.
/// This is purely an optimisation.
pub fn prefetch_bodies(tcx: TyCtxt<'_>) {
    let Some(level) = STOLEN.read().unwrap().as_ref().map(|stolen| stolen.level) else {
        return;
    };
    tcx.par_hir_body_owners(|def| {
        if !tcx.is_intrinsic_that_must_be_overridden(def) {
            stealable_mir(tcx, def, level);
        }
    });
}

/// The body of `def` at `level`, if rustc steals bodies at that level.
fn stealable_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    level: MirLevel,
) -> Option<&'tcx Steal<Body<'tcx>>> {
    match level {
        MirLevel::Built => Some(tcx.mir_built(def)),
        MirLevel::Promoted => Some(tcx.mir_promoted(def).0),
        MirLevel::Elaborated => Some(tcx.mir_drops_elaborated_and_const_checked(def)),
        MirLevel::Optimized => None,
    }
}

/// The body of an item, at the level configured in [`start_snatching`].
pub fn read_body<'tcx>(tcx: TyCtxt<'tcx>, def: LocalDefId) -> Option<Body<'tcx>> {
    let level = STOLEN.read().unwrap().as_ref()?.level;
    match level {
        // Rustc doesn't steal optimized MIR, so we just return the body.
        MirLevel::Optimized => (!tcx.is_trivial_const(def)).then(|| {
            tcx.instance_mir(InstanceKind::Item(def.to_def_id()))
                .clone()
        }),
        // Otherwise, read the body using the cache.
        _ => read_stealable(def, None, stealable_mir(tcx, def, level)?, |body| body),
    }
}

/// The body of a promoted, at the level configured in [`start_snatching`].
pub fn read_promoted<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    promoted: Promoted,
) -> Option<Body<'tcx>> {
    let level = STOLEN.read().unwrap().as_ref()?.level;
    match level {
        // Rustc doesn't steal the elaborated MIR of promoteds. Additionally, they have no optimized MIR.
        MirLevel::Elaborated | MirLevel::Optimized => Some(tcx.promoted_mir(def)[promoted].clone()),
        // Otherwise, read the body using the cache.
        MirLevel::Built | MirLevel::Promoted => {
            read_stealable(def, Some(promoted), tcx.mir_promoted(def).1, |promoteds| {
                &promoteds[promoted]
            })
        }
    }
}

/// Our copy of the body `key` if rustc stole it, else the body that `project` finds in `steal`.
fn read_stealable<'tcx, T>(
    id: LocalDefId,
    promoted: Option<Promoted>,
    steal: &Steal<T>,
    project: impl FnOnce(&T) -> &Body<'tcx>,
) -> Option<Body<'tcx>> {
    // Hold the lock throughout, so that rustc can't steal the body in between.
    let stolen = STOLEN.read().unwrap();
    if let Some(copy) = stolen.as_ref()?.bodies.get(&(id, promoted)) {
        // SAFETY: see `Stolen`.
        return Some(unsafe { std::mem::transmute::<Body<'static>, Body<'tcx>>(copy.clone()) });
    }
    (!steal.is_stolen()).then(|| project(&steal.borrow()).clone())
}

/// Called by the providers that steal the body of `def` at `level`, before they steal it.
fn copy_body(tcx: TyCtxt<'_>, def: LocalDefId, level: MirLevel) {
    // Run the query before taking the lock, as it may steal bodies.
    if let Some(steal) = stealable_mir(tcx, def, level)
        && let Some(stolen) = &mut *STOLEN.write().unwrap()
        && stolen.level == level
        && !steal.is_stolen()
    {
        stolen.insert((def, None), &steal.borrow());
    }
}

/// Called by the providers that steal the promoted constants of `def`, before they steal them.
fn copy_promoteds(tcx: TyCtxt<'_>, def: LocalDefId) {
    // Run the query before taking the lock, as it may steal bodies.
    let steal = tcx.mir_promoted(def).1;
    if let Some(stolen) = &mut *STOLEN.write().unwrap()
        && matches!(stolen.level, MirLevel::Built | MirLevel::Promoted)
        && !steal.is_stolen()
    {
        for (promoted, body) in steal.borrow().iter_enumerated() {
            stolen.insert((def, Some(promoted)), body);
        }
    }
}

/// Override the MIR queries of this provider, so that we keep copies to evade stealing.
pub fn override_providers(providers: &mut Providers) {
    // For each MIR-producing query, preface it with a copy of the MIR phase preceding it.
    // Cheatsheet:
    // • Built:      mir_built
    // ↳ Promoted:   mir_promoted
    // ↳ Elaborated: mir_drops_elaborated_and_const_checked
    // ↳ Optimised:  optimized_mir (fns), mir_for_ctfe (consts/statics)
    macro_rules! copy_before {
        (|$tcx:ident, $def:ident| $query:ident -> $copy:ident($($level:ident)?)
            $(if $cond:expr)?) => {
            providers.queries.$query = |$tcx, $def| {
                if true $(&& $cond)? {
                    $copy($tcx, $def $(, MirLevel::$level)?);
                }
                (DEFAULT_QUERY_PROVIDERS.queries.$query)($tcx, $def)
            };
        };
    }
    copy_before!(|tcx, def| mir_promoted -> copy_body(Built));
    copy_before!(|tcx, def| mir_drops_elaborated_and_const_checked -> copy_body(Promoted));
    // Only the bodies of consts and statics get stolen by this, those of const fns are cloned.
    use rustc_hir::ConstContext::*;
    copy_before!(|tcx, def| mir_for_ctfe -> copy_body(Elaborated)
        if matches!(tcx.hir_body_const_context(def), Some(Const { .. } | Static(_))));
    copy_before!(|tcx, def| optimized_mir -> copy_body(Elaborated)
        if !tcx.is_constructor(def.to_def_id()));
    // Promoted constants go from promoted to their final MIR, elaborated.
    copy_before!(|tcx, def| promoted_mir -> copy_promoteds()
        if !tcx.is_constructor(def.to_def_id()));
}
