//! Reading values out of const-eval memory.
use crate::*;
use interpret::GlobalAlloc;
use rustc_abi::{FieldIdx, Size};
use rustc_attr_ir::LangItem;
use rustc_const_eval::const_eval::CompileTimeInterpCx;
use rustc_const_eval::interpret::{
    FnVal, ImmTy, Immediate, InterpResult, MPlaceTy, OpTy, Projectable, interp_ok,
};
use rustc_hir::def::DefKind;

impl<'tcx> ConstReader<'tcx> {
    /// Classify the given allocation.
    pub(crate) fn alloc_target(
        &self,
        alloc_id: interpret::AllocId,
        ty: Option<Ty<'tcx>>,
    ) -> AllocTarget<'tcx> {
        let tcx = self.tcx;
        match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Function { instance } => AllocTarget::Fn(FnTarget::new(instance, None)),
            GlobalAlloc::Static(def_id)
                if let DefKind::Static { nested: false, .. } = tcx.def_kind(def_id) =>
            {
                AllocTarget::Global(GlobalRef::Static(def_id))
            }
            GlobalAlloc::Static(_) | GlobalAlloc::Memory(_) => {
                AllocTarget::Global(GlobalRef::Alloc(self.state.register(tcx, alloc_id, ty).0))
            }
            GlobalAlloc::VTable(ty, preds) => AllocTarget::VTable(ty, preds),
            GlobalAlloc::TypeId { ty } => AllocTarget::TypeId(ty),
        }
    }

    /// The memory of an anonymous allocation (anon consts and nested statics).
    pub(crate) fn anon_alloc_memory(
        tcx: TyCtxt<'tcx>,
        alloc_id: interpret::AllocId,
    ) -> Option<interpret::ConstAllocation<'tcx>> {
        match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Memory(alloc) => Some(alloc),
            GlobalAlloc::Static(def_id)
                if let DefKind::Static { nested: true, .. } = tcx.def_kind(def_id) =>
            {
                tcx.eval_static_initializer(def_id).ok()
            }
            _ => None,
        }
    }

    /// Read the raw bytes of an evaluated operand, keeping track of uninitialized bytes and pointer
    /// provenance.
    pub(crate) fn read_raw_bytes(
        &self,
        ecx: &CompileTimeInterpCx<'tcx>,
        op: &OpTy<'tcx>,
    ) -> InterpResult<'tcx, Vec<Byte<'tcx>>> {
        op.as_mplace_or_imm().either(
            |mplace| self.read_mplace_bytes(ecx, &mplace),
            |imm| interp_ok(self.read_imm_bytes(&imm)),
        )
    }

    /// The bytes of an immediate, which is made of at most two scalars.
    fn read_imm_bytes(&self, imm: &ImmTy<'tcx>) -> Vec<Byte<'tcx>> {
        let mut bytes = vec![Byte::Uninit; imm.layout.size.bytes_usize()];
        let mut write = |offset: Size, scalar: interpret::Scalar| {
            match scalar {
                interpret::Scalar::Int(int) => {
                    let mut scalar = vec![0; int.size().bytes_usize()];
                    let endian = self.tcx.data_layout.endian;
                    interpret::write_target_uint(endian, &mut scalar, int.to_bits(int.size()))
                        .unwrap();
                    for (i, b) in scalar.into_iter().enumerate() {
                        bytes[offset.bytes_usize() + i] = Byte::Value(b);
                    }
                }
                interpret::Scalar::Ptr(ptr, size) => {
                    let (prov, ptr_offset) = ptr.into_raw_parts();
                    let target = self.alloc_target(prov.alloc_id(), None);
                    for i in 0..size.get() {
                        bytes[offset.bytes_usize() + i as usize] =
                            self.ptr_byte(target, ptr_offset, i);
                    }
                }
            };
        };
        match **imm {
            Immediate::Uninit => {}
            Immediate::Scalar(a) => write(Size::ZERO, a),
            Immediate::ScalarPair(a, b) => {
                let rustc_abi::BackendRepr::ScalarPair { b_offset, .. } = imm.layout.backend_repr
                else {
                    unreachable!()
                };
                write(Size::ZERO, a);
                write(b_offset, b);
            }
        }
        bytes
    }

    /// The bytes of a value in memory.
    fn read_mplace_bytes(
        &self,
        ecx: &CompileTimeInterpCx<'tcx>,
        mplace: &MPlaceTy<'tcx>,
    ) -> InterpResult<'tcx, Vec<Byte<'tcx>>> {
        let size = mplace.layout.size;
        if size.bytes() == 0 {
            return interp_ok(vec![]);
        }
        let (alloc_id, offset, _) = ecx.ptr_get_alloc_id(mplace.ptr(), size.bytes() as i64)?;
        let alloc = ecx.get_alloc_raw(alloc_id)?;
        let range = interpret::alloc_range(offset, size);
        let raw_bytes = alloc.get_bytes_unchecked(range);
        let mut bytes: Vec<Byte<'tcx>> = (0..size.bytes())
            .map(
                |i| match alloc.init_mask().get(offset + Size::from_bytes(i)) {
                    true => Byte::Value(raw_bytes[i as usize]),
                    false => Byte::Uninit,
                },
            )
            .collect();

        // A pointer may straddle the boundaries of `range`.
        let ptr_size = self.tcx.data_layout.pointer_size();
        for (prov_range, prov) in alloc.provenance().get_range(range, ecx) {
            let target = self.alloc_target(prov.alloc_id(), None);
            // This is either a whole pointer, or a single byte of one whose index and pointer
            // bytes are stored with its provenance.
            let (first_idx, ptr_bytes) = if prov_range.size == ptr_size {
                (0, alloc.get_bytes_unchecked(prov_range))
            } else {
                let frag = alloc.provenance().get_byte(prov_range.start, ecx).unwrap();
                (frag.idx, &frag.bytes[..ptr_size.bytes_usize()])
            };
            let ptr_offset =
                interpret::read_target_uint(self.tcx.data_layout.endian, ptr_bytes).unwrap();
            let ptr_offset = Size::from_bytes(ptr_offset);
            for i in 0..prov_range.size.bytes() {
                let pos = prov_range.start + Size::from_bytes(i);
                if range.start <= pos && pos < range.end() {
                    bytes[(pos - range.start).bytes_usize()] =
                        self.ptr_byte(target, ptr_offset, first_idx + i as u8);
                }
            }
        }
        interp_ok(bytes)
    }

    /// If the array `op` is made of two or more copies of one value, the number of copies. This
    /// compares raw bytes, so that large arrays aren't read element by element; arrays with
    /// uninitialized bytes or pointers are conservatively not repeats.
    fn repeat_count(
        &self,
        ecx: &CompileTimeInterpCx<'tcx>,
        op: &OpTy<'tcx>,
    ) -> InterpResult<'tcx, Option<u64>> {
        let Some(mplace) = op.as_mplace_or_imm().left() else {
            return interp_ok(None);
        };
        let count = mplace.len(ecx)?;
        if count < 2 {
            return interp_ok(None);
        }
        let size = mplace.layout.size;
        // Zero-sized values are all equal.
        if size.bytes() == 0 {
            return interp_ok(Some(count));
        }
        let (alloc_id, offset, _) = ecx.ptr_get_alloc_id(mplace.ptr(), size.bytes() as i64)?;
        let alloc = ecx.get_alloc_raw(alloc_id)?;
        let range = interpret::alloc_range(offset, size);
        if alloc.init_mask().is_range_initialized(range).is_err()
            || !alloc.provenance().range_empty(range, ecx)
        {
            return interp_ok(None);
        }
        // The elements are all equal iff the bytes are equal to themselves shifted by one element.
        let elem_size = (size.bytes() / count) as usize;
        let bytes = alloc.get_bytes_unchecked(range);
        let is_repeat = bytes[elem_size..] == bytes[..bytes.len() - elem_size];
        interp_ok(is_repeat.then_some(count))
    }

    /// The sized type that `tail`, the unsized tail of `place`, was unsized from. This is found in
    /// the metadata of the place.
    pub(crate) fn sized_tail(
        &self,
        ecx: &CompileTimeInterpCx<'tcx>,
        place: &MPlaceTy<'tcx>,
        tail: Ty<'tcx>,
    ) -> InterpResult<'tcx, Ty<'tcx>> {
        let tcx = self.tcx;
        let meta = place.meta().unwrap_meta();
        interp_ok(match tail.kind() {
            ty::Slice(_) | ty::Str => {
                let len = meta.to_target_usize(ecx)?;
                Ty::new_array(tcx, tail.sequence_element_type(tcx), len)
            }
            ty::Dynamic(preds, ..) => ecx.get_ptr_vtable_ty(meta.to_pointer(ecx), Some(preds))?,
            _ => unreachable!("unexpected unsized tail type {tail:?}"),
        })
    }

    /// The type whose `TypeId` `op` is.
    fn read_type_id(
        &self,
        ecx: &CompileTimeInterpCx<'tcx>,
        op: &OpTy<'tcx>,
    ) -> InterpResult<'tcx, Option<Ty<'tcx>>> {
        let bytes = self.read_raw_bytes(ecx, op)?;
        if let Some(&Byte::Ptr(AllocTarget::TypeId(ty), ..)) = bytes.first()
            && bytes.iter().enumerate().all(|(k, &byte)| {
                matches!(byte, Byte::Ptr(AllocTarget::TypeId(byte_ty), offset, i)
                    if byte_ty == ty && offset == Size::ZERO && i as usize == k)
            })
        {
            return interp_ok(Some(ty));
        }
        interp_ok(None)
    }

    /// The byte at index `i` of a pointer at `offset` into `target`.
    ///
    /// Use this, rather than building a [`Byte::Ptr`] manually, as this does some tricks to
    /// avoid leaking the hash of `TypeId` targets (which are encoded in the pointer's offset).
    fn ptr_byte(&self, target: AllocTarget<'tcx>, offset: Size, i: u8) -> Byte<'tcx> {
        if let AllocTarget::TypeId(ty) = target {
            let ptr_size = self.tcx.data_layout.pointer_size();
            let hash = self.type_id_hash(ty);
            // if nothing matches, we assume chunk 0 and leak the (relative) offset :(
            let chunk = hash.iter().position(|&h| h == offset.bytes()).unwrap_or(0);
            let offset = ptr_size.truncate(offset.bytes().wrapping_sub(hash[chunk]).into());
            let i = chunk as u8 * ptr_size.bytes() as u8 + i;
            return Byte::Ptr(target, Size::from_bytes(offset), i);
        }
        Byte::Ptr(target, offset, i)
    }

    /// The values of the pointers that make up the `TypeId` of `ty`.
    fn type_id_hash(&self, ty: Ty<'tcx>) -> Vec<u64> {
        let dl = &self.tcx.data_layout;
        let hash = self.tcx.type_id_hash(ty).as_u128();
        let hash = match dl.endian {
            rustc_abi::Endian::Little => hash.to_le_bytes(),
            rustc_abi::Endian::Big => hash.to_be_bytes(),
        };
        hash.chunks(dl.pointer_size().bytes_usize())
            .map(|chunk| interpret::read_target_uint(dl.endian, chunk).unwrap() as u64)
            .collect()
    }

    /// Read an evaluated operand back as a structured constant.
    pub(crate) fn read_op(
        &self,
        ecx: &CompileTimeInterpCx<'tcx>,
        op: OpTy<'tcx>,
    ) -> InterpResult<'tcx, Const<'tcx>> {
        // Code inspired from `try_destructure_mir_constant_for_user_output` and
        // `const_eval::eval_queries::op_to_const`.
        let ty = op.layout.ty;
        // Helper for struct-likes.
        let read_fields = |of: OpTy<'tcx>, field_count| {
            (0..field_count)
                .map(move |i| {
                    let field_op = ecx.project_field(&of, FieldIdx::from_usize(i))?;
                    self.read_op(ecx, field_op)
                })
                .collect::<InterpResult<Vec<_>>>()
        };
        let kind = match ty.kind() {
            ty::Char | ty::Bool | ty::Uint(_) | ty::Int(_) | ty::Float(_) => {
                ConstKind::Scalar(ecx.read_scalar(&op)?.to_scalar_int()?)
            }
            ty::Adt(adt_def, ..) if adt_def.is_union() => {
                ConstKind::Memory(self.read_raw_bytes(ecx, &op)?)
            }
            ty::Adt(adt_def, ..)
                if self.tcx.is_lang_item(adt_def.did(), LangItem::TypeId)
                    && let Some(ty) = self.read_type_id(ecx, &op)? =>
            {
                ConstKind::TypeId(ty)
            }
            ty::Adt(adt_def, ..) => {
                let variant = ecx.read_discriminant(&op)?;
                let op = if adt_def.is_enum() {
                    ecx.project_downcast(&op, variant)?
                } else {
                    op
                };
                let field_count = adt_def.variants()[variant].fields.len();
                ConstKind::Aggregate {
                    variant: Some(variant),
                    fields: read_fields(op, field_count)?,
                }
            }
            // A closure is essentially an adt with funky generics and some builtin impls.
            ty::Closure(_, args) => ConstKind::Aggregate {
                variant: None,
                fields: read_fields(op, args.as_closure().upvar_tys().len())?,
            },
            ty::Tuple(args) => ConstKind::Aggregate {
                variant: None,
                fields: read_fields(op, args.len())?,
            },
            ty::Array(..) if let Some(count) = self.repeat_count(ecx, &op)? => {
                let value = self.read_op(ecx, ecx.project_index(&op, 0)?)?;
                ConstKind::Repeat {
                    value: Box::new(value),
                    count,
                }
            }
            ty::Array(..) | ty::Slice(..) => {
                let mut elems = ecx.project_array_fields(&op)?;
                let mut fields = vec![];
                while let Some((_, elem)) = elems.next(ecx)? {
                    fields.push(self.read_op(ecx, elem)?);
                }
                ConstKind::Aggregate {
                    variant: None,
                    fields,
                }
            }
            ty::Str => {
                let place = op.assert_mem_place();
                let len = Size::from_bytes(place.len(ecx)?);
                let bytes = ecx.read_bytes_ptr_strip_provenance(place.ptr(), len)?;
                ConstKind::str(bytes.to_vec())
            }
            ty::FnDef(..) => ConstKind::fn_def(self.tcx, ty),
            ty::FnPtr(..) => {
                let fn_ptr = ecx.read_pointer(&op)?;
                let FnVal::Instance(instance) = ecx.get_ptr_fn(fn_ptr)?;
                ConstKind::FnPtr(FnTarget::new(instance, Some(ty)))
            }
            ty::RawPtr(..) | ty::Ref(..) => return self.read_pointer(ecx, &op),
            ty::Pat(..) => {
                let op = ecx.project_field(&op, FieldIdx::from_u16(0))?;
                self.read_op(ecx, op)?.kind
            }
            ty::Dynamic(..) => {
                let place = op.assert_mem_place();
                let concrete_ty = self.sized_tail(ecx, &place, ty)?;
                let place = place.offset(Size::ZERO, ecx.layout_of(concrete_ty)?, ecx)?;
                return self.read_op(ecx, place.into());
            }
            ty::Foreign(..)
            | ty::UnsafeBinder(..)
            | ty::View(..)
            | ty::CoroutineClosure(..)
            | ty::Coroutine(..)
            | ty::CoroutineWitness(..) => ConstKind::Unsupported("Unhandled constant type"),
            // E.g. a trivial const read with generic arguments.
            ty::Alias(..) | ty::Param(..) => ConstKind::Unsupported("constant of generic type"),
            ty::Bound(..) | ty::Placeholder(..) | ty::Infer(..) | ty::Never | ty::Error(..) => {
                unreachable!("evaluated constant of invalid type {ty:?}")
            }
        };
        interp_ok(Const { ty, kind })
    }
}
