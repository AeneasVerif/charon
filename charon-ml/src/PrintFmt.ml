(** Pretty-printing for types *)

open Values
open Meta
open Types
open Expressions
open GAst
open TypesUtils
open GAstUtils
open PrintUtils

type fmt_env = PrintUtils.fmt_env

let pp_string = Format.pp_print_string

let pp_to_string (pp : Format.formatter -> unit) : string =
  let buf = Buffer.create 4096 in
  let fmt = Format.formatter_of_buffer buf in
  pp fmt;
  Format.pp_print_flush fmt ();
  Buffer.contents buf

let pp_sep_list (sep : string) (pp : Format.formatter -> 'a -> unit)
    (fmt : Format.formatter) (xs : 'a list) : unit =
  let rec loop = function
    | [] -> ()
    | [ x ] -> pp fmt x
    | x :: xs ->
        pp fmt x;
        pp_string fmt sep;
        loop xs
  in
  loop xs

let pp_integer_type (fmt : Format.formatter) = function
  | Signed Isize -> pp_string fmt "isize"
  | Signed I8 -> pp_string fmt "i8"
  | Signed I16 -> pp_string fmt "i16"
  | Signed I32 -> pp_string fmt "i32"
  | Signed I64 -> pp_string fmt "i64"
  | Signed I128 -> pp_string fmt "i128"
  | Unsigned Usize -> pp_string fmt "usize"
  | Unsigned U8 -> pp_string fmt "u8"
  | Unsigned U16 -> pp_string fmt "u16"
  | Unsigned U32 -> pp_string fmt "u32"
  | Unsigned U64 -> pp_string fmt "u64"
  | Unsigned U128 -> pp_string fmt "u128"

let pp_float_type (fmt : Format.formatter) = function
  | F16 -> pp_string fmt "f16"
  | F32 -> pp_string fmt "f32"
  | F64 -> pp_string fmt "f64"
  | F128 -> pp_string fmt "f128"

let pp_scalar_type (fmt : Format.formatter) (ty : scalar_type) : unit =
  match ty with
  | TInteger ity -> pp_integer_type fmt ity
  | TFloat fty -> pp_float_type fmt fty
  | TBool -> pp_string fmt "bool"
  | TChar -> pp_string fmt "char"

let pp_big_int (fmt : Format.formatter) (bi : big_int) : unit =
  pp_string fmt (Z.to_string bi)

let pp_integer_value (fmt : Format.formatter) (v : integer_value) : unit =
  Format.fprintf fmt "%a%a" pp_big_int (Scalars.get_val v) pp_integer_type
    (Scalars.get_ty v)

let pp_float_value (fmt : Format.formatter) (fv : float_value) : unit =
  Format.fprintf fmt "%s%a" fv.float_value pp_float_type fv.float_ty

let escape_string (s : string) : string =
  let buf = Buffer.create (String.length s) in
  String.iter
    (function
      | '\\' -> Buffer.add_string buf "\\\\"
      | '\n' -> Buffer.add_string buf "\\n"
      | c -> Buffer.add_char buf c)
    s;
  Buffer.contents buf

let uchar_to_utf8 (c : Uchar.t) : string =
  let i = Uchar.to_int c in
  let byte n = Char.chr (n land 0xff) in
  let cont n = byte (0x80 lor (n land 0x3f)) in
  if i <= 0x7f then String.make 1 (byte i)
  else if i <= 0x7ff then
    String.init 2 (function
      | 0 -> byte (0xc0 lor ((i lsr 6) land 0x1f))
      | _ -> cont i)
  else if i <= 0xffff then
    String.init 3 (function
      | 0 -> byte (0xe0 lor ((i lsr 12) land 0x0f))
      | 1 -> cont (i lsr 6)
      | _ -> cont i)
  else
    String.init 4 (function
      | 0 -> byte (0xf0 lor ((i lsr 18) land 0x07))
      | 1 -> cont (i lsr 12)
      | 2 -> cont (i lsr 6)
      | _ -> cont i)

(* Chars that Rust's `char::escape_debug` escapes. Rust decides based on
   unicode tables (control, private use, whitespace, grapheme extender,
   default-ignorable, format, unassigned); we approximate them with the most
   common ranges. *)
let escaped_char_ranges =
  [
    (0x00, 0x1f) (* control *);
    (0x7f, 0xa0) (* control, no-break space *);
    (0xad, 0xad) (* soft hyphen *);
    (0x300, 0x36f) (* combining diacritical marks *);
    (0x1680, 0x1680) (* ogham space mark *);
    (0x2000, 0x200f) (* spaces, zero-width chars, direction marks *);
    (0x2028, 0x202f) (* line/paragraph separators, bidi controls, space *);
    (0x205f, 0x206f) (* space, invisible operators, bidi controls *);
    (0x20d0, 0x20ff) (* combining marks for symbols *);
    (0x3000, 0x3000) (* ideographic space *);
    (0xe000, 0xf8ff) (* private use *);
    (0xfdd0, 0xfdef) (* noncharacters *);
    (0xfe00, 0xfe0f) (* variation selectors *);
    (0xfe20, 0xfe2f) (* combining half marks *);
    (0xfeff, 0xfeff) (* byte order mark *);
    (0xfff0, 0xfffb) (* unassigned, interlinear annotation controls *);
    (0xfffe, 0xffff) (* noncharacters *);
    (0x1fffe, 0x1ffff) (* noncharacters *);
    (0x2fffe, 0x2ffff) (* noncharacters *);
    (0x3fffe, 0x3ffff) (* noncharacters *);
    (0x40000, 0x10ffff) (* unassigned, tags, variation selectors, private use *);
  ]

(* Mirror Rust's `char::escape_debug` *)
let escape_char_debug (c : Uchar.t) : string =
  let i = Uchar.to_int c in
  match i with
  | 0x00 -> "\\0"
  | 0x09 -> "\\t"
  | 0x0a -> "\\n"
  | 0x0d -> "\\r"
  | 0x5c -> "\\\\"
  | 0x27 -> "\\'"
  | 0x22 -> "\\\""
  | _ when i >= 0x20 && i <= 0x7e -> uchar_to_utf8 c
  | _ when List.exists (fun (lo, hi) -> lo <= i && i <= hi) escaped_char_ranges
    -> Printf.sprintf "\\u{%x}" i
  | _ -> uchar_to_utf8 c

let pp_g_region_group (pp_rid : Format.formatter -> 'rid -> unit)
    (pp_id : Format.formatter -> 'id -> unit) (fmt : Format.formatter)
    (gr : ('rid, 'id) g_region_group) : unit =
  let { id; regions; parents } = gr in
  Format.fprintf fmt "{ id: %a; regions: [%a]; parents: [%a] }" pp_id id
    (pp_sep_list ", " pp_rid) regions (pp_sep_list ", " pp_id) parents

let pp_region_var_group (fmt : Format.formatter) (gr : region_var_group) : unit
    =
  pp_g_region_group
    (fun fmt rid -> pp_string fmt (RegionId.to_string rid))
    (fun fmt id -> pp_string fmt (RegionGroupId.to_string id))
    fmt gr

let pp_region_var_groups (fmt : Format.formatter) (gl : region_var_groups) :
    unit =
  pp_sep_list "\n" pp_region_var_group fmt gl

(** The name of the pointer method that corresponds to an offset projection. *)
let offset_method (in_bounds : bool) : string =
  if in_bounds then "offset" else "wrapping_offset"

let pp_ref_kind (fmt : Format.formatter) (rk : ref_kind) : unit =
  match rk with
  | RMut -> pp_string fmt "Mut"
  | RShared -> pp_string fmt "Shared"

let de_bruijn_var_to_pretty_string show_varid var : string =
  match var with
  | Bound (dbid, varid) -> show_de_bruijn_id dbid ^ "_" ^ show_varid varid
  | Free varid -> "Free(" ^ show_varid varid ^ ")"

let region_db_var_to_pretty_string (var : region_db_var) : string =
  "'" ^ de_bruijn_var_to_pretty_string RegionId.to_string var

let type_db_var_to_pretty_string (var : type_db_var) : string =
  "@Type" ^ de_bruijn_var_to_pretty_string TypeVarId.to_string var

let type_var_id_to_pretty_string (id : type_var_id) : string =
  "@Type" ^ TypeVarId.to_string id

let type_param_to_string (tv : type_param) : string = tv.name

let const_generic_var_id_to_pretty_string (id : const_generic_var_id) : string =
  "@ConstGeneric" ^ ConstGenericVarId.to_string id

let const_generic_db_var_to_pretty_string (var : const_generic_db_var) : string
    =
  "@ConstGeneric"
  ^ de_bruijn_var_to_pretty_string ConstGenericVarId.to_string var

let const_generic_param_to_string (ty_to_string : ty -> string)
    (v : const_generic_param) : string =
  "const " ^ v.name ^ " : " ^ ty_to_string v.ty

let trait_clause_id_to_pretty_string (id : trait_clause_id) : string =
  "TraitClause" ^ TraitClauseId.to_string id

let trait_clause_id_format_as_implied (id : trait_clause_id) : string =
  "ImpliedClause" ^ TraitClauseId.to_string id

let trait_db_var_to_pretty_string (var : trait_db_var) : string =
  "TraitClause" ^ de_bruijn_var_to_pretty_string TraitClauseId.to_string var

let type_decl_id_to_pretty_string (id : type_decl_id) : string =
  "TypeDecl@" ^ TypeDeclId.to_string id

let fun_decl_id_to_pretty_string (id : FunDeclId.id) : string =
  "FunDecl@" ^ FunDeclId.to_string id

let global_decl_id_to_pretty_string (id : GlobalDeclId.id) : string =
  "GlobalDecl@" ^ GlobalDeclId.to_string id

let trait_decl_id_to_pretty_string (id : trait_decl_id) : string =
  "TraitDecl@" ^ TraitDeclId.to_string id

let trait_impl_id_to_pretty_string (id : trait_impl_id) : string =
  "TraitImpl@" ^ TraitImplId.to_string id

let variant_id_to_pretty_string (id : variant_id) : string =
  "Variant@" ^ VariantId.to_string id

let field_id_to_pretty_string (id : field_id) : string =
  "Field@" ^ FieldId.to_string id

let tab_incr = "    "

type 'id de_bruijn_var_location = { dbid : int; varid : 'id }

let binding_level_suffix (level : int) : string =
  if level <= 0 then "" else "_" ^ string_of_int level

let current_binding_level_suffix (env : fmt_env) : string =
  binding_level_suffix (List.length env.generics - 1)

let de_bruijn_var_location (env : fmt_env) (var : 'id de_bruijn_var) :
    'id de_bruijn_var_location option =
  if List.length env.generics = 0 then None
  else
    let dbid, varid =
      match var with
      | Bound (dbid, varid) -> (dbid, varid)
      | Free varid -> (List.length env.generics - 1, varid)
    in
    Some { dbid; varid }

let de_bruijn_var_binding_level_suffix (env : fmt_env) (var : 'id de_bruijn_var)
    : string =
  match de_bruijn_var_location env var with
  | None -> ""
  | Some { dbid; _ } ->
      binding_level_suffix (List.length env.generics - 1 - dbid)

let generic_params_at_dbid (env : fmt_env) (dbid : int) : generic_params option
    =
  match List.nth_opt env.generics dbid with
  | Some generics -> Some generics
  | None ->
      let index = List.length env.generics - dbid in
      if dbid > 0 && index >= 0 then List.nth_opt env.generics index else None

let find_short_name (env : fmt_env) (id : item_id) : name option =
  match AnyDeclIdHashMap.find_opt id env.crate.short_names with
  | Some name -> Some name
  | None -> AnyDeclIdHashMap.find_opt id env.crate.item_names

let has_short_name (env : fmt_env) (id : item_id) : name option =
  AnyDeclIdHashMap.find_opt id env.crate.short_names

let item_id_to_pretty_string (id : item_id) : string =
  match id with
  | IdType id -> type_decl_id_to_pretty_string id
  | IdFun id -> fun_decl_id_to_pretty_string id
  | IdGlobal id -> global_decl_id_to_pretty_string id
  | IdTraitDecl id -> trait_decl_id_to_pretty_string id
  | IdTraitImpl id -> trait_impl_id_to_pretty_string id

let lookup_var_in_env (env : fmt_env)
    (find_in : generic_params -> 'id -> 'b option) (var : 'id de_bruijn_var) :
    'b option =
  match de_bruijn_var_location env var with
  | None -> None
  | Some { dbid; varid } -> (
      match generic_params_at_dbid env dbid with
      | None -> None
      | Some generics -> (
          match find_in generics varid with
          | None -> None
          | Some r -> Some r))

let region_param_to_string_at_depth (binder_depth : int) (rv : region_param) :
    string =
  let mutability =
    match rv.mutability with
    | LtMutable -> "mut "
    | LtShared | LtUnknown -> ""
  in
  match rv.name with
  | Some name -> mutability ^ name
  | None ->
      let depth = binding_level_suffix (binder_depth - 1) in
      mutability ^ "'_" ^ RegionId.to_string rv.index ^ depth

let region_param_to_string (env : fmt_env) (rv : region_param) : string =
  region_param_to_string_at_depth (List.length env.generics) rv

let lookup_region_param (env : fmt_env) (var : region_db_var) :
    region_param option =
  (* Note that the regions are not necessarily ordered following their indices *)
  let find (generics : generic_params) varid =
    List.find_opt (fun (v : region_param) -> v.index = varid) generics.regions
  in
  lookup_var_in_env env find var

let anonymous_region_param_to_string (env : fmt_env) (var : region_db_var)
    (r : region_param) : string =
  "'_" ^ RegionId.to_string r.index ^ de_bruijn_var_binding_level_suffix env var

let trait_clause_id_to_string_with_suffix (level_suffix : string)
    (id : trait_clause_id) : string =
  trait_clause_id_to_pretty_string id ^ level_suffix

let trait_clause_id_to_string_for_env (env : fmt_env) (id : trait_clause_id) :
    string =
  trait_clause_id_to_string_with_suffix (current_binding_level_suffix env) id

let trait_clause_var_to_string (env : fmt_env) (var : trait_db_var) : string =
  trait_clause_id_to_string_with_suffix
    (de_bruijn_var_binding_level_suffix env var)
    (match var with
    | Bound (_, varid) | Free varid -> varid)

let region_db_var_to_string (env : fmt_env) (var : region_db_var) : string =
  match lookup_region_param env var with
  | None -> region_db_var_to_pretty_string var
  | Some r -> begin
      match r.name with
      | Some name -> name
      | None -> anonymous_region_param_to_string env var r
    end

let type_db_var_to_string (env : fmt_env) (var : type_db_var) : string =
  let find (generics : generic_params) varid =
    List.find_opt (fun (v : type_param) -> v.index = varid) generics.types
  in
  match lookup_var_in_env env find var with
  | None -> type_db_var_to_pretty_string var
  | Some r -> type_param_to_string r

let const_generic_db_var_to_string (env : fmt_env) (var : const_generic_db_var)
    : string =
  let find (generics : generic_params) varid =
    List.find_opt
      (fun (v : const_generic_param) -> v.index = varid)
      generics.const_generics
  in
  match lookup_var_in_env env find var with
  | None -> const_generic_db_var_to_pretty_string var
  | Some r -> r.name

let trait_db_var_to_string (env : fmt_env) (var : trait_db_var) : string =
  match de_bruijn_var_location env var with
  | None -> trait_db_var_to_pretty_string var
  | Some _ -> trait_clause_var_to_string env var

let rec region_to_string_with ty_to_string (env : fmt_env) (r : region) : string
    =
  match r with
  | RLlo ty -> "'llo<" ^ ty_to_string env ty ^ ">"
  | RIntersection (a, b) ->
      "("
      ^ region_to_string_with ty_to_string env a
      ^ " ∩ "
      ^ region_to_string_with ty_to_string env b
      ^ ")"
  | RStatic -> "'static"
  | RErased -> "'_"
  | RBody id -> "'" ^ RegionId.to_string id
  | RVar var -> region_db_var_to_string env var

let outlives_to_string_with ty_to_string env (longer, shorter) =
  let longer =
    match longer with
    | RLlo ty -> ty_to_string env ty
    | region -> region_to_string_with ty_to_string env region
  in
  longer ^ ": " ^ region_to_string_with ty_to_string env shorter

let rec region_binder_params_to_string :
    'a. (fmt_env -> ty -> string) -> fmt_env -> 'a region_binder -> string =
 fun ty_to_string env rb ->
  let regions = List.map (region_param_to_string env) rb.binder_regions in
  let predicates =
    List.map
      (region_binder_to_string ty_to_string
         (outlives_to_string_with ty_to_string)
         env)
      rb.outlives
  in
  String.concat ", " regions
  ^
  if predicates = [] then ""
  else
    (if regions = [] then "" else " ")
    ^ "where "
    ^ String.concat ", " predicates

and region_binder_to_string :
    'a.
    (fmt_env -> ty -> string) ->
    (fmt_env -> 'a -> string) ->
    fmt_env ->
    'a region_binder ->
    string =
 fun ty_to_string value_to_string env rb ->
  let env = fmt_env_push_regions env rb.binder_regions in
  let params = region_binder_params_to_string ty_to_string env rb in
  (if params = "" then "" else "for<" ^ params ^ "> ")
  ^ value_to_string env rb.binder_value

let pp_region_binder ty_to_string
    (pp_value : fmt_env -> Format.formatter -> 'c -> unit) (env : fmt_env)
    (fmt : Format.formatter) (rb : 'c region_binder) : unit =
  let env = fmt_env_push_regions env rb.binder_regions in
  let params = region_binder_params_to_string ty_to_string env rb in
  if params <> "" then Format.fprintf fmt "for<%s> " params;
  pp_value env fmt rb.binder_value

let abi_name (abi : rustc_extern_abi) : string =
  let name, unwind =
    match abi with
    | RustcExternAbiC unwind -> ("C", unwind)
    | RustcExternAbiSystem unwind -> ("system", unwind)
    | RustcExternAbiRust -> ("Rust", false)
    | RustcExternAbiRustCall -> ("rust-call", false)
    | RustcExternAbiRustCold -> ("rust-cold", false)
    | RustcExternAbiRustInvalid -> ("rust-invalid", false)
    | RustcExternAbiRustPreserveNone -> ("rust-preserve-none", false)
    | RustcExternAbiRustTail -> ("tail", false)
    | RustcExternAbiLlvmIntrinsic -> ("llvm-intrinsic", false)
    | RustcExternAbiCustom -> ("custom", false)
    | RustcExternAbiEfiApi -> ("efiapi", false)
    | RustcExternAbiSwift -> ("Swift", false)
    | RustcExternAbiAapcs unwind -> ("aapcs", unwind)
    | RustcExternAbiCmseNonSecureCall -> ("cmse-nonsecure-call", false)
    | RustcExternAbiCmseNonSecureEntry -> ("cmse-nonsecure-entry", false)
    | RustcExternAbiGpuKernel -> ("gpu-kernel", false)
    | RustcExternAbiPtxKernel -> ("ptx-kernel", false)
    | RustcExternAbiAvrInterrupt -> ("avr-interrupt", false)
    | RustcExternAbiAvrNonBlockingInterrupt ->
        ("avr-non-blocking-interrupt", false)
    | RustcExternAbiMsp430Interrupt -> ("msp430-interrupt", false)
    | RustcExternAbiRiscvInterruptM -> ("riscv-interrupt-m", false)
    | RustcExternAbiRiscvInterruptS -> ("riscv-interrupt-s", false)
    | RustcExternAbiX86Interrupt -> ("x86-interrupt", false)
    | RustcExternAbiCdecl unwind -> ("cdecl", unwind)
    | RustcExternAbiStdcall unwind -> ("stdcall", unwind)
    | RustcExternAbiFastcall unwind -> ("fastcall", unwind)
    | RustcExternAbiThiscall unwind -> ("thiscall", unwind)
    | RustcExternAbiVectorcall unwind -> ("vectorcall", unwind)
    | RustcExternAbiSysV64 unwind -> ("sysv64", unwind)
    | RustcExternAbiWin64 unwind -> ("win64", unwind)
  in
  if unwind then name ^ "-unwind" else name

let abi_prefix (abi : rustc_extern_abi) : string =
  match abi with
  | RustcExternAbiRust -> ""
  | _ -> "extern \"" ^ abi_name abi ^ "\" "

let adt_field_to_string (env : fmt_env) (def_id : TypeDeclId.id)
    (opt_variant_id : VariantId.id option) (field_id : FieldId.id) :
    string option =
  match
    Option.bind
      (TypeDeclId.Map.find_opt def_id env.crate.type_decls)
      Result.to_option
  with
  | None -> None
  | Some { kind = Opaque; _ } -> None
  | Some def ->
      let fields = type_decl_get_fields def opt_variant_id in
      let field = FieldId.nth fields field_id in
      Some field.field_name

let rec pp_type_decl_id env fmt def_id =
  match find_short_name env (IdType def_id) with
  | Some name -> pp_name env fmt name
  | None -> pp_string fmt (type_decl_id_to_pretty_string def_id)

and pp_type_decl_ref (env : fmt_env) (fmt : Format.formatter)
    (tref : type_decl_ref) : unit =
  Format.fprintf fmt "%a%a" (pp_type_decl_id env) tref.id (pp_generic_args env)
    tref.generics

and pp_fun_decl_id (env : fmt_env) (fmt : Format.formatter) (id : FunDeclId.id)
    : unit =
  match find_short_name env (IdFun id) with
  | Some name -> pp_name env fmt name
  | None -> pp_string fmt (fun_decl_id_to_pretty_string id)

and pp_fun_decl_ref (env : fmt_env) (fmt : Format.formatter) (fn : fun_decl_ref)
    : unit =
  Format.fprintf fmt "%a%a" (pp_fun_decl_id env) fn.id
    (pp_generic_args_for_fn env)
    fn.generics

and pp_global_decl_id env fmt def_id =
  match find_short_name env (IdGlobal def_id) with
  | Some name -> pp_name env fmt name
  | None -> pp_string fmt (global_decl_id_to_pretty_string def_id)

and pp_global_decl_ref (env : fmt_env) (fmt : Format.formatter)
    (gr : global_decl_ref) : unit =
  Format.fprintf fmt "%a%a" (pp_global_decl_id env) gr.id (pp_generic_args env)
    gr.generics

and pp_trait_decl_id env fmt id =
  match find_short_name env (IdTraitDecl id) with
  | Some name -> pp_name env fmt name
  | None -> pp_string fmt (trait_decl_id_to_pretty_string id)

and pp_trait_impl_id env fmt id =
  match find_short_name env (IdTraitImpl id) with
  | Some name -> pp_name env fmt name
  | None -> pp_string fmt (trait_impl_id_to_pretty_string id)

and pp_trait_impl_ref (env : fmt_env) (fmt : Format.formatter)
    (iref : trait_impl_ref) : unit =
  Format.fprintf fmt "%a%a" (pp_trait_impl_id env) iref.id (pp_generic_args env)
    iref.generics

and pp_provenance (env : fmt_env) (fmt : Format.formatter)
    (pv : global_provenance) : unit =
  match pv with
  | ProvGlobal gref -> Format.fprintf fmt "&%a" (pp_global_decl_ref env) gref
  | ProvFunction (fn_ptr, _) -> Format.fprintf fmt "&%a" (pp_fn_ptr env) fn_ptr
  | ProvTypeId ty -> Format.fprintf fmt "&TypeId(%a)" (pp_ty env) ty

and pp_byte (env : fmt_env) (fmt : Format.formatter) (cv : byte) : unit =
  match cv with
  | Uninit -> pp_string fmt "--"
  | Value b -> Format.fprintf fmt "0x%02x" b
  | Provenance { provenance = p; offset = ofs; index = i } ->
      let ofs = Scalars.get_val ofs in
      if Z.equal ofs Z.zero then
        Format.fprintf fmt "%a[%d]" (pp_provenance env) p i
      else Format.fprintf fmt "%a+%a[%d]" (pp_provenance env) p pp_big_int ofs i

and pp_unsizing_metadata (env : fmt_env) (fmt : Format.formatter)
    (meta : unsizing_metadata) : unit =
  match meta with
  | MetaLength len -> pp_constant_expr env fmt len
  | MetaVTable (_, vtable) -> pp_constant_expr env fmt vtable
  | MetaVTableUpcast fields ->
      Format.fprintf fmt " at [%a]"
        (pp_sep_list ", " (fun fmt id -> pp_string fmt (FieldId.to_string id)))
        fields
  | MetaUnsizeClause tref | MetaCoerceUnsizedClause tref ->
      pp_trait_ref env fmt tref

and pp_const_aggregate (env : fmt_env) (tref : type_decl_ref) opt_variant_id
    (fmt : Format.formatter) (fields : constant_expr list) : unit =
  if tref.builtin = Some TTuple then
    let trailing_comma = if List.length fields = 1 then "," else "" in
    Format.fprintf fmt "(%a%s)"
      (pp_sep_list ", " (pp_constant_expr env))
      fields trailing_comma
  else
    let def_id = tref.id in
    let fields =
      match adt_field_names env def_id opt_variant_id with
      | None ->
          fields
          |> List.mapi (fun i value ->
                 (FieldId.to_string (FieldId.of_int i), value))
      | Some field_names -> List.combine field_names fields
    in
    let pp_variant fmt =
      match opt_variant_id with
      | None -> pp_type_decl_id env fmt def_id
      | Some variant_id -> pp_adt_variant env def_id fmt variant_id
    in
    Format.fprintf fmt "%t { %a }" pp_variant
      (pp_sep_list ", " (fun fmt (field, value) ->
           Format.fprintf fmt "%s: %a" field (pp_constant_expr env) value))
      fields

and pp_constant_expr (env : fmt_env) (fmt : Format.formatter)
    (cv : constant_expr) : unit =
  match cv.kind with
  | CInteger v -> pp_integer_value fmt v
  | CFloat fv -> pp_float_value fmt fv
  | CBool b -> pp_string fmt (Bool.to_string b)
  | CChar c -> Format.fprintf fmt "'%s'" (escape_char_debug c)
  | CStr s -> Format.fprintf fmt "\"%s\"" (escape_string s)
  | CByteStr bs ->
      Format.fprintf fmt "[%a]"
        (pp_sep_list ", " (fun fmt b -> pp_string fmt (string_of_int b)))
        bs
  | CDiscriminant ({ id = type_id; _ }, variant_id) ->
      Format.fprintf fmt "discriminant_of(%a)"
        (pp_adt_variant env type_id)
        variant_id
  | CVar var -> pp_string fmt (const_generic_db_var_to_string env var)
  | CTraitConst (trait_ref, const_id) ->
      let name =
        GAstUtils.get_assoc_const_name env.crate trait_ref.trait_decl_ref.id
          const_id
      in
      Format.fprintf fmt "%a::%s" (pp_trait_ref env) trait_ref name
  | CVTableRef trait_ref ->
      Format.fprintf fmt "&vtable_of(%a)"
        (pp_region_binder ty_to_string pp_trait_ref env)
        trait_ref
  | CCall (fn_ptr, args) ->
      Format.fprintf fmt "%a(%a)" (pp_fn_ptr env) fn_ptr
        (pp_sep_list ", " (pp_constant_expr env))
        args
  | CFnDef fn_ptr -> pp_fn_ptr env fmt fn_ptr
  | CFnPtr fn_ptr -> Format.fprintf fmt "fnptr(%a)" (pp_fn_ptr env) fn_ptr
  | CCast (value, kind) ->
      Format.fprintf fmt "%a(%a)" (pp_cast_kind env) kind (pp_constant_expr env)
        value
  | CSizeOf ty -> Format.fprintf fmt "size_of::<%a>()" (pp_ty env) ty
  | CAlignOf ty -> Format.fprintf fmt "align_of::<%a>()" (pp_ty env) ty
  | COffsetOf (ty, opt_variant_id, field_id) ->
      let variant_name =
        match opt_variant_id with
        | Some variant_id -> (
            match
              Option.bind
                (TypeDeclId.Map.find_opt ty.id env.crate.type_decls)
                Result.to_option
            with
            | Some { kind = Enum variants; _ } ->
                (VariantId.nth variants variant_id).variant_name ^ "."
            | _ -> VariantId.to_string variant_id ^ ".")
        | None -> ""
      in
      let field_name =
        match adt_field_to_string env ty.id opt_variant_id field_id with
        | Some name -> name
        | None -> FieldId.to_string field_id
      in
      Format.fprintf fmt "offset_of(%a.%s%s)" (pp_type_decl_ref env) ty
        variant_name field_name
  | CTypeId ty -> Format.fprintf fmt "TypeId(%a)" (pp_ty env) ty
  | CRawMemory bytes ->
      Format.fprintf fmt "RawMemory(%a)" (pp_sep_list ", " (pp_byte env)) bytes
  | COpaque reason -> Format.fprintf fmt "Opaque(%s)" reason
  | CAdt (variant_id, fields) -> begin
      match cv.ty with
      | TAdt tref -> pp_const_aggregate env tref variant_id fmt fields
      | _ -> pp_string fmt "malformed constant"
    end
  | CArray fields ->
      Format.fprintf fmt "[%a]" (pp_sep_list ", " (pp_constant_expr env)) fields
  | CRepeat (value, count, _) ->
      Format.fprintf fmt "[%a; %a]" (pp_constant_expr env) value
        (pp_constant_expr env) count
  | CGlobal gref -> pp_global_decl_ref env fmt gref
  | CPtrNoProvenance n -> Format.fprintf fmt "no-provenance %s" (Z.to_string n)
  | CExternSymbol name -> Format.fprintf fmt "&raw const <extern:%s>" name
  | CRef (c, meta) ->
      Format.fprintf fmt "&%a" (pp_global_place env) c;
      Option.iter
        (fun meta ->
          Format.fprintf fmt " with_metadata(%a)" (pp_unsizing_metadata env)
            meta)
        meta
  | CPtr (ref_kind, c, meta) ->
      let ref_kind =
        match ref_kind with
        | RShared -> "&raw const"
        | RMut -> "&raw mut"
      in
      Format.fprintf fmt "%s %a" ref_kind (pp_global_place env) c;
      Option.iter
        (fun meta ->
          Format.fprintf fmt " with_metadata(%a)" (pp_unsizing_metadata env)
            meta)
        meta

and pp_cast_kind (env : fmt_env) (fmt : Format.formatter) (cast : cast_kind) :
    unit =
  match cast with
  | CastScalar tgt -> Format.fprintf fmt "cast<%a>" pp_scalar_type tgt
  | CastPtrExposeProvenance tgt ->
      Format.fprintf fmt "cast_expose<%a>" pp_integer_type tgt
  | CastPtrWithExposedProvenance tgt ->
      Format.fprintf fmt "cast_with_exposed<%a>" (pp_ty env) tgt
  | CastFnDefToFnPtr -> Format.pp_print_string fmt "fn_def_to_fn_ptr"
  | CastFnPtrToUnsafe -> Format.pp_print_string fmt "fn_ptr_to_unsafe"
  | CastSubtype tgt -> Format.fprintf fmt "subtype<%a>" (pp_ty env) tgt
  | CastRawPtr tgt -> Format.fprintf fmt "cast<%a>" (pp_ty env) tgt
  | CastTransmute tgt -> Format.fprintf fmt "transmute<%a>" (pp_ty env) tgt
  | CastBoxDerefTransmute tgt ->
      Format.fprintf fmt "box_deref_transmute<%a>" (pp_ty env) tgt
  | CastUnsize (tgt, meta, _) ->
      Format.fprintf fmt "unsize_cast<%a, %a>" (pp_ty env) tgt
        (pp_unsizing_metadata env) meta
  | CastConcretize (tgt, _) ->
      Format.fprintf fmt "concretize<%a>" (pp_ty env) tgt

and pp_match_pattern (env : fmt_env) (fmt : Format.formatter)
    (cv : constant_expr) : unit =
  match cv.kind with
  | CDiscriminant ({ id = type_id; _ }, variant_id) ->
      pp_adt_variant env type_id fmt variant_id
  | _ -> pp_constant_expr env fmt cv

and constant_expr_to_string env cv =
  pp_to_string (fun fmt -> pp_constant_expr env fmt cv)

and pp_global_place (env : fmt_env) (fmt : Format.formatter) (p : global_place)
    : unit =
  match p.global_place_kind with
  | GlobalPlaceGlobal (ProvGlobal gref) -> pp_global_decl_ref env fmt gref
  | GlobalPlaceGlobal (ProvFunction (fn_ptr, _)) -> pp_fn_ptr env fmt fn_ptr
  | GlobalPlaceGlobal (ProvTypeId ty) ->
      Format.fprintf fmt "TypeId(%a)" (pp_ty env) ty
  | GlobalPlaceValue c -> pp_constant_expr env fmt c
  | GlobalPlaceProjection (subplace, proj) -> (
      let sub = pp_to_string (fun fmt -> pp_global_place env fmt subplace) in
      match proj with
      | CProjField (variant_id, field_id) ->
          pp_field_projection env sub subplace.global_place_ty fmt variant_id
            field_id
      | CProjIndex i -> Format.fprintf fmt "%s[%a]" sub pp_integer_value i
      | CProjSubslice (from, to_) ->
          Format.fprintf fmt "%s[%a..%a]" sub pp_integer_value from
            pp_integer_value to_
      | CProjOffset (count, None, in_bounds, _) ->
          Format.fprintf fmt "%s.%s!(%a)" sub (offset_method in_bounds)
            pp_integer_value count
      | CProjOffset (count, Some ty, in_bounds, _) ->
          Format.fprintf fmt "%s.%s!(%a * size_of::<%a>())" sub
            (offset_method in_bounds) pp_integer_value count (pp_ty env) ty)

(** Formats the projection of field [fid] of [sub], which has type [sub_ty]. *)
and pp_field_projection (env : fmt_env) (sub : string) (sub_ty : ty)
    (fmt : Format.formatter) (opt_variant_id : variant_id option)
    (fid : field_id) : unit =
  (* The type of the sub-place tells us which declaration the field comes
     from. *)
  let adt = ty_as_opt_adt sub_ty in
  let field_name =
    match
      Option.bind adt (fun adt ->
          adt_field_to_string env adt.id opt_variant_id fid)
    with
    | Some field_name -> field_name
    | None -> FieldId.to_string fid
  in
  match (opt_variant_id, adt) with
  | None, _ -> Format.fprintf fmt "%s.%s" sub field_name
  | Some variant_id, Some adt ->
      Format.fprintf fmt "(%s as variant %a).%s" sub
        (pp_adt_variant env adt.id)
        variant_id field_name
  | Some variant_id, None ->
      Format.fprintf fmt "(%s as variant %s).%s" sub
        (variant_id_to_pretty_string variant_id)
        field_name

and pp_fn_ptr_kind (env : fmt_env) (fmt : Format.formatter) (r : fn_ptr_kind) :
    unit =
  match r with
  | TraitMethod (trait_ref, method_id) ->
      let method_name =
        GAstUtils.get_method_name env.crate trait_ref.trait_decl_ref.id
          method_id
      in
      Format.fprintf fmt "%a::%s" (pp_trait_ref env) trait_ref method_name
  | Fun fid -> pp_fun_decl_id env fmt fid

and pp_fn_ptr (env : fmt_env) (fmt : Format.formatter) (ptr : fn_ptr) : unit =
  Format.fprintf fmt "%a%a" (pp_fn_ptr_kind env) ptr.kind
    (pp_generic_args_for_fn env)
    ptr.generics

and pp_ty (env : fmt_env) (fmt : Format.formatter) (ty : ty) : unit =
  match ty with
  | TAdt ({ builtin = Some TTuple; _ } as tref) ->
      (* Print tuples as `(T1, T2, ...)` instead of `(_, _, ...)<T1, T2, ...>`. *)
      let fields =
        (Substitute.type_decl_ref_generics env.crate.type_decls tref).types
      in
      let trailing_comma = if List.length fields = 1 then "," else "" in
      Format.fprintf fmt "(%a%s)"
        (pp_sep_list ", " (pp_ty env))
        fields trailing_comma
  | TAdt { builtin = Some TStr; _ } -> pp_string fmt "str"
  | TAdt tref -> pp_type_decl_ref env fmt tref
  | TVar tv -> pp_string fmt (type_db_var_to_string env tv)
  | TNever -> pp_string fmt "!"
  | TScalar scalar_ty -> pp_scalar_type fmt scalar_ty
  | TPattern (ty, pat) ->
      Format.fprintf fmt "%a is %a" (pp_ty env) ty (pp_type_pattern env) pat
  | TTraitType (trait_ref, type_id, generics) ->
      let type_name =
        GAstUtils.get_assoc_type_name env.crate trait_ref.trait_decl_ref.id
          type_id
      in
      Format.fprintf fmt "%a::%s%a" (pp_trait_ref env) trait_ref type_name
        (pp_generic_args env) generics
  | TRef (r, rty, ref_kind) -> (
      match ref_kind with
      | RMut ->
          Format.fprintf fmt "&%s mut %a" (region_to_string env r) (pp_ty env)
            rty
      | RShared ->
          Format.fprintf fmt "&%s %a" (region_to_string env r) (pp_ty env) rty)
  | TRawPtr (rty, ref_kind) -> (
      match ref_kind with
      | RMut -> Format.fprintf fmt "*mut %a" (pp_ty env) rty
      | RShared -> Format.fprintf fmt "*const %a" (pp_ty env) rty)
  | TFnPtr binder ->
      let env = fmt_env_push_regions env binder.binder_regions in
      let { inputs; output; is_unsafe; abi; is_variadic } =
        binder.binder_value
      in
      let unsafe = if is_unsafe then "unsafe " else "" in
      let abi = abi_prefix abi in
      Format.fprintf fmt "%s%sfn" unsafe abi;
      let params = region_binder_params_to_string ty_to_string env binder in
      if params <> "" then Format.fprintf fmt "<%s>" params;
      if is_variadic && inputs = [] then Format.fprintf fmt "(...)"
      else if is_variadic then
        Format.fprintf fmt "(%a, ...)" (pp_sep_list ", " (pp_ty env)) inputs
      else Format.fprintf fmt "(%a)" (pp_sep_list ", " (pp_ty env)) inputs;
      if not (ty_is_unit output) then
        Format.fprintf fmt " -> %a" (pp_ty env) output
  | TFnDef f ->
      let env = fmt_env_push_regions env f.binder_regions in
      let params = region_binder_params_to_string ty_to_string env f in
      if params <> "" then Format.fprintf fmt "for<%s> " params;
      pp_fn_ptr env fmt f.binder_value
  | TDynTrait pred -> Format.fprintf fmt "(dyn %a)" (pp_dyn_predicate env) pred
  | TArray (ty, len, _) ->
      Format.fprintf fmt "[%a; %a]" (pp_ty env) ty (pp_constant_expr env) len
  | TSlice (ty, _) -> Format.fprintf fmt "[%a]" (pp_ty env) ty
  | TPtrMetadata ty -> Format.fprintf fmt "PtrMetadata<%a>" (pp_ty env) ty
  | TError msg -> Format.fprintf fmt "type_error(\"%s\")" msg

and pp_type_pattern (env : fmt_env) (fmt : Format.formatter)
    (pat : type_pattern) : unit =
  match pat with
  | Range (start, stop) ->
      Format.fprintf fmt "%a..=%a" (pp_constant_expr env) start
        (pp_constant_expr env) stop
  | OrPattern patterns ->
      Format.fprintf fmt "(%a)"
        (pp_sep_list " | " (pp_type_pattern env))
        patterns
  | NotNull -> pp_string fmt "!null"

and ty_to_string env ty = pp_to_string (fun fmt -> pp_ty env fmt ty)
and region_to_string env region = region_to_string_with ty_to_string env region

and pp_region_args env fmt (args : region_args) =
  if args.regions <> [] then
    Format.fprintf fmt "<%a>"
      (pp_sep_list ", " pp_string)
      (List.map (region_to_string env) args.regions)

and dyn_trait_type_constraint_to_string (env : fmt_env)
    (ttc : trait_type_constraint) : (trait_clause_id * string) option =
  let rec target_clause_and_path path (tref : trait_ref) =
    match tref.kind with
    | ParentClause (parent, clause_id, _) ->
        target_clause_and_path
          (trait_clause_id_format_as_implied clause_id :: path)
          parent
    | Clause (Bound (_, clause_id), _) | Clause (Free clause_id, _) ->
        Some (clause_id, List.rev path)
    | _ -> None
  in
  match target_clause_and_path [] ttc.trait_ref with
  | None -> None
  | Some (clause_id, path) ->
      let type_name =
        GAstUtils.get_assoc_type_name env.crate ttc.trait_ref.trait_decl_ref.id
          ttc.type_id
      in
      let path =
        match path with
        | [] -> ""
        | _ -> String.concat "::" path ^ "::"
      in
      let ty = ty_to_string env ttc.ty in
      Some (clause_id, path ^ type_name ^ " = " ^ ty)

and pp_dyn_trait_clause (env : fmt_env)
    (constraints : (trait_clause_id * string list) list) (clause : trait_param)
    (fmt : Format.formatter) : unit =
  let clause_constraints =
    match List.assoc_opt clause.clause_id constraints with
    | None -> []
    | Some constraints -> constraints
  in
  let pp_trait env fmt (tr : trait_decl_ref) =
    let generics =
      match tr.generics.types with
      | _self_ty :: types -> { tr.generics with types }
      | [] -> tr.generics
    in
    let params, _trait_refs = generic_args_to_strings env generics in
    let params = params @ clause_constraints in
    pp_trait_decl_id env fmt tr.id;
    if params <> [] then
      Format.fprintf fmt "<%a>" (pp_sep_list ", " pp_string) params
  in
  pp_region_binder ty_to_string pp_trait env fmt clause.trait

and dyn_trait_clause_to_string env constraints clause =
  pp_to_string (fun fmt -> pp_dyn_trait_clause env constraints clause fmt)

and dyn_outlives_to_string (env : fmt_env) (rb : outlives_pred region_binder) :
    string option =
  match rb.binder_value with
  | _, RErased -> None
  | _, region ->
      Some
        (region_binder_to_string ty_to_string
           (fun env (_, region) -> region_to_string env region)
           env rb)

and pp_dyn_predicate (env : fmt_env) (fmt : Format.formatter)
    (pred : dyn_predicate) : unit =
  let params = pred.binder.binder_params in
  let env = fmt_env_push_generics_and_preds env params in
  let constraints =
    List.fold_left
      (fun constraints rb ->
        let env = fmt_env_push_regions env rb.binder_regions in
        match dyn_trait_type_constraint_to_string env rb.binder_value with
        | None -> constraints
        | Some (clause_id, constraint_) -> (
            match List.assoc_opt clause_id constraints with
            | None -> (clause_id, [ constraint_ ]) :: constraints
            | Some old ->
                (clause_id, old @ [ constraint_ ])
                :: List.remove_assoc clause_id constraints))
      [] params.trait_type_constraints
  in
  let trait_clauses =
    List.map (dyn_trait_clause_to_string env constraints) params.trait_clauses
  in
  let outlives = List.filter_map (dyn_outlives_to_string env) params.outlives in
  (match params.types with
  | [] | [ _ ] -> ()
  | _ :: existentials ->
      Format.fprintf fmt "exists<%s> "
        (String.concat ", " (List.map type_param_to_string existentials)));
  pp_sep_list " + " pp_string fmt (trait_clauses @ outlives)

(** Return two lists:
    - one for the regions, types, const generics
    - one for the trait refs *)
and generic_args_to_strings (env : fmt_env) (generics : generic_args) :
    string list * string list =
  let { regions; types; const_generics; trait_refs } = generics in
  let regions = List.map (region_to_string env) regions in
  let types = List.map (ty_to_string env) types in
  let cgs = List.map (constant_expr_to_string env) const_generics in
  let params = List.flatten [ regions; types; cgs ] in
  let trait_refs = List.map (poly_trait_ref_to_string env) trait_refs in
  (params, trait_refs)

and pp_generic_args (env : fmt_env) (fmt : Format.formatter)
    (generics : generic_args) : unit =
  let params, trait_refs = generic_args_to_strings env generics in
  if params <> [] then
    Format.fprintf fmt "<%a>" (pp_sep_list ", " pp_string) params;
  if trait_refs <> [] then
    Format.fprintf fmt "[%a]" (pp_sep_list ", " pp_string) trait_refs

and pp_generic_args_for_fn (env : fmt_env) (fmt : Format.formatter)
    (generics : generic_args) : unit =
  pp_generic_args env fmt generics

and pp_trait_ref_kind (env : fmt_env) (implements : trait_decl_ref option)
    (fmt : Format.formatter) (kind : trait_ref_kind) : unit =
  match kind with
  | Self -> pp_string fmt "Self"
  | TraitImpl impl_ref -> pp_trait_impl_ref env fmt impl_ref
  | BuiltinOrAuto (_, _, types, _) ->
      let implements = Option.get implements in
      let types = AssocTypeId.Map.to_list types in
      Format.fprintf fmt "{built_in impl %a"
        (pp_trait_decl_ref_as_impl env)
        implements;
      if types <> [] then
        Format.fprintf fmt " where %a"
          (pp_sep_list ", "
             (fun fmt (type_id, (assoc_ty : trait_assoc_ty_impl)) ->
               let name =
                 GAstUtils.get_assoc_type_name env.crate implements.id type_id
               in
               Format.fprintf fmt "%s  = %a" name (pp_ty env) assoc_ty.value))
          types;
      pp_string fmt "}"
  | Clause (id, args) ->
      Format.fprintf fmt "%s%a"
        (trait_db_var_to_string env id)
        (pp_region_args env) args
  | ParentClause (tref, clause_id, args) ->
      Format.fprintf fmt "%a::%s%a" (pp_trait_ref env) tref
        (trait_clause_id_format_as_implied clause_id)
        (pp_region_args env) args
  | ItemClause (tref, type_id, generics, clause_id, clause_args) ->
      let type_name =
        GAstUtils.get_assoc_type_name env.crate tref.trait_decl_ref.id type_id
      in
      Format.fprintf fmt "%a::%s%a::%s%a" (pp_trait_ref env) tref type_name
        (pp_generic_args env) generics
        (trait_clause_id_format_as_implied clause_id)
        (pp_region_args env) clause_args
  | Dyn -> pp_trait_decl_ref env fmt (Option.get implements)
  | UnknownTrait msg -> Format.fprintf fmt "UNKNOWN(%s)" msg

and pp_trait_ref (env : fmt_env) (fmt : Format.formatter) (tr : trait_ref) :
    unit =
  pp_trait_ref_kind env (Some tr.trait_decl_ref) fmt tr.kind

and trait_ref_to_string env (tr : trait_ref) =
  pp_to_string (fun fmt -> pp_trait_ref env fmt tr)

and poly_trait_ref_to_string env (tr : poly_trait_ref) =
  pp_to_string (fun fmt ->
      pp_region_binder ty_to_string pp_trait_ref env fmt tr)

and pp_trait_decl_ref (env : fmt_env) (fmt : Format.formatter)
    (tr : trait_decl_ref) : unit =
  Format.fprintf fmt "%a%a" (pp_trait_decl_id env) tr.id (pp_generic_args env)
    tr.generics

and pp_trait_decl_ref_as_impl (env : fmt_env) (fmt : Format.formatter)
    (tr : trait_decl_ref) : unit =
  match tr.generics.types with
  | self_ty :: types ->
      let generics = { tr.generics with types } in
      Format.fprintf fmt "%a for %a" (pp_trait_decl_ref env)
        { tr with generics } (pp_ty env) self_ty
  | [] -> pp_trait_decl_ref env fmt tr

and pp_trait_decl_ref_as_pred (env : fmt_env) (fmt : Format.formatter)
    (tr : trait_decl_ref) : unit =
  match tr.generics.types with
  | self_ty :: types ->
      let generics = { tr.generics with types } in
      Format.fprintf fmt "%a: %a" (pp_ty env) self_ty (pp_trait_decl_ref env)
        { tr with generics }
  | [] -> pp_trait_decl_ref env fmt tr

and pp_poly_trait_decl_ref_as_pred (env : fmt_env) (fmt : Format.formatter)
    (tr : trait_decl_ref region_binder) : unit =
  pp_region_binder ty_to_string
    (fun env fmt tr ->
      Format.fprintf fmt "(%a)" (pp_trait_decl_ref_as_pred env) tr)
    env fmt tr

and pp_trait_proof (env : fmt_env) (fmt : Format.formatter)
    (clause_id : trait_clause_id) (trait_ : trait_decl_ref region_binder)
    (value : trait_ref option) : unit =
  Format.fprintf fmt "proof %s: %a"
    (trait_clause_id_format_as_implied clause_id)
    (pp_poly_trait_decl_ref_as_pred env)
    trait_;
  match value with
  | None -> ()
  | Some value -> Format.fprintf fmt " = %a" (pp_trait_ref env) value

and pp_poly_trait_proof (env : fmt_env) (fmt : Format.formatter)
    (clause_id : trait_clause_id) (trait_ref : poly_trait_ref) : unit =
  pp_region_binder ty_to_string
    (fun env fmt trait_ref ->
      Format.fprintf fmt "proof %s: (%a) = %a"
        (trait_clause_id_format_as_implied clause_id)
        (pp_trait_decl_ref_as_pred env)
        trait_ref.trait_decl_ref (pp_trait_ref env) trait_ref)
    env fmt trait_ref

and pp_impl_elem (env : fmt_env) (fmt : Format.formatter) (elem : impl_elem) :
    unit =
  match elem with
  | ImplElemTy bound_ty ->
      (* Locally replace the generics and the predicates *)
      let env = fmt_env_push_generics_and_preds env bound_ty.binder_params in
      pp_ty env fmt bound_ty.binder_value
  | ImplElemTrait (_, impl_trait, is_negative) ->
      (* Locally replace the generics and the predicates *)
      let env = fmt_env_push_generics_and_preds env impl_trait.binder_params in
      let negative = if is_negative then "!" else "" in
      Format.fprintf fmt "impl %s%a" negative
        (pp_trait_decl_ref_as_impl env)
        impl_trait.binder_value

and pp_path_elem (env : fmt_env) (fmt : Format.formatter) (e : path_elem) : unit
    =
  match e with
  | PeIdent (s, d) ->
      pp_string fmt s;
      if d <> Disambiguator.zero then
        Format.fprintf fmt "#%s" (Disambiguator.to_string d)
  | PeImpl (ImplElemTrait (impl_id, _, _) as impl) -> begin
      match trait_impl_short_name env impl_id with
      | Some short_name -> pp_string fmt short_name
      | None -> Format.fprintf fmt "{%a}" (pp_impl_elem env) impl
    end
  | PeImpl impl -> Format.fprintf fmt "{%a}" (pp_impl_elem env) impl
  | PeInstantiated binder ->
      let anon_params =
        {
          binder.binder_params with
          regions =
            List.map
              (fun (r : region_param) -> { r with name = Some "_" })
              binder.binder_params.regions;
          types =
            List.map
              (fun (t : type_param) -> { t with name = "_" })
              binder.binder_params.types;
          const_generics =
            List.map
              (fun (c : const_generic_param) -> { c with name = "_" })
              binder.binder_params.const_generics;
          outlives = [];
          trait_type_constraints = [];
        }
      in
      let env = fmt_env_push_generics_and_preds env anon_params in
      let explicits, _ = generic_args_to_strings env binder.binder_value in
      Format.fprintf fmt "<%a>" (pp_sep_list ", " pp_string) explicits
  | PeTarget target -> pp_string fmt target
  (* Written the same way as the types themselves, trailing comma included, so
     that a declaration and its uses don't look like different types. *)
  | PeBuiltin (PeTuple n, _) ->
      let trailing_comma = if n = 1 then "," else "" in
      Format.fprintf fmt "(%a%s)"
        (pp_sep_list ", " pp_string)
        (List.init n (fun _ -> "_"))
        trailing_comma
  | PeBuiltin (((PeStr | PeDropGlue) as b), _) ->
      pp_string fmt (builtin_path_elem_ident b)
  | PeBuiltin (b, d) ->
      let d =
        if d = Disambiguator.zero then "" else "#" ^ Disambiguator.to_string d
      in
      Format.fprintf fmt "{%s%s}" (builtin_path_elem_ident b) d
  | PeError error -> Format.fprintf fmt "{error(\"%s\")}" error.msg

and pp_name (env : fmt_env) (fmt : Format.formatter) (n : name) : unit =
  let env = { env with generics = [] } in
  pp_sep_list "::" (pp_path_elem env) fmt n

and name_to_string env n = pp_to_string (fun fmt -> pp_name env fmt n)

and pp_full_path_elem (env : fmt_env) (fmt : Format.formatter) (e : path_elem) :
    unit =
  match e with
  | PeImpl impl -> Format.fprintf fmt "{%a}" (pp_impl_elem env) impl
  | _ -> pp_path_elem env fmt e

and pp_full_name (env : fmt_env) (fmt : Format.formatter) (n : name) : unit =
  let env = { env with generics = [] } in
  pp_sep_list "::" (pp_full_path_elem env) fmt n

and full_name_to_string env n = pp_to_string (fun fmt -> pp_full_name env fmt n)

and trait_impl_short_name (env : fmt_env) (id : trait_impl_id) : string option =
  match has_short_name env (IdTraitImpl id) with
  | Some (PeIdent _ :: _ as name) -> Some (name_to_string env name)
  | _ -> None

and pp_raw_attribute (fmt : Format.formatter) (attr : raw_attribute) : unit =
  pp_string fmt attr.path;
  Option.iter (fun args -> Format.fprintf fmt "(%s)" args) attr.args

and pp_trait_param (env : fmt_env) (fmt : Format.formatter)
    (clause : trait_param) : unit =
  let clause_id = trait_clause_id_to_string_for_env env clause.clause_id in
  Format.fprintf fmt "%s: %a" clause_id
    (pp_poly_trait_decl_ref_as_pred env)
    clause.trait

and trait_param_to_string env clause =
  pp_to_string (fun fmt -> pp_trait_param env fmt clause)

and generic_params_to_strings (env : fmt_env) (generics : generic_params) :
    string list * string list =
  let ({ regions; types; const_generics; trait_clauses; _ } : generic_params) =
    generics
  in
  let regions = List.map (region_param_to_string env) regions in
  let types = List.map type_param_to_string types in
  let cgs =
    List.map (const_generic_param_to_string (ty_to_string env)) const_generics
  in
  let params = List.flatten [ regions; types; cgs ] in
  let trait_clauses = List.map (trait_param_to_string env) trait_clauses in
  (params, trait_clauses)

and pp_adt_variant (env : fmt_env) (def_id : TypeDeclId.id)
    (fmt : Format.formatter) (variant_id : VariantId.id) : unit =
  match
    Option.bind
      (TypeDeclId.Map.find_opt def_id env.crate.type_decls)
      Result.to_option
  with
  | None ->
      Format.fprintf fmt "%s::%s"
        (type_decl_id_to_pretty_string def_id)
        (variant_id_to_pretty_string variant_id)
  | Some def -> begin
      match def.kind with
      | Enum variants ->
          let variant = VariantId.nth variants variant_id in
          Format.fprintf fmt "%a::%s" (pp_type_decl_id env) def_id
            variant.variant_name
      | _ -> raise (Failure "Unreachable")
    end

and adt_field_names (env : fmt_env) (def_id : TypeDeclId.id)
    (opt_variant_id : VariantId.id option) : string list option =
  match
    Option.bind
      (TypeDeclId.Map.find_opt def_id env.crate.type_decls)
      Result.to_option
  with
  | None -> None
  | Some { kind = Opaque; _ } -> None
  | Some def ->
      let fields = type_decl_get_fields def opt_variant_id in
      Some (List.map (fun f -> f.field_name) fields)

let pp_field (env : fmt_env) (fmt : Format.formatter) (f : field) : unit =
  Format.fprintf fmt "%s: %s" f.field_name (ty_to_string env f.field_ty)

let pp_variant (env : fmt_env) (fmt : Format.formatter) (v : variant) : unit =
  if v.fields = [] then pp_string fmt v.variant_name
  else
    Format.fprintf fmt "%s { %a }" v.variant_name
      (pp_sep_list ", " (pp_field env))
      v.fields

let pp_trait_type_constraint (env : fmt_env) (fmt : Format.formatter)
    (ttc : trait_type_constraint) : unit =
  let { trait_ref; type_id; ty } = ttc in
  let type_name =
    GAstUtils.get_assoc_type_name env.crate trait_ref.trait_decl_ref.id type_id
  in
  Format.fprintf fmt "%s::%s = %s"
    (trait_ref_to_string env trait_ref)
    type_name (ty_to_string env ty)

let trait_type_constraint_to_string env ttc =
  pp_to_string (fun fmt -> pp_trait_type_constraint env fmt ttc)

let generic_clauses_to_strings (env : fmt_env) (generics : generic_params) :
    string list =
  let _, trait_clauses = generic_params_to_strings env generics in
  let outlives =
    List.mapi
      (fun i rb ->
        "Outlives" ^ string_of_int i ^ ": ("
        ^ region_binder_to_string ty_to_string
            (outlives_to_string_with ty_to_string)
            env rb
        ^ ")")
      generics.outlives
  in
  let trait_type_constraints =
    List.mapi
      (fun i rb ->
        "TypeConstraint" ^ string_of_int i ^ ": "
        ^ region_binder_to_string ty_to_string trait_type_constraint_to_string
            env rb)
      generics.trait_type_constraints
  in
  List.concat [ trait_clauses; outlives; trait_type_constraints ]

(** Helper to format "where" clauses *)
let pp_clauses (indent : string) (indent_incr : string) (fmt : Format.formatter)
    (clauses : string list) : unit =
  match clauses with
  | [] -> ()
  | clauses ->
      Format.fprintf fmt "\n%swhere\n" indent;
      pp_sep_list "\n"
        (fun fmt clause ->
          Format.fprintf fmt "%s%s," (indent ^ indent_incr) clause)
        fmt clauses

let clauses_to_string indent indent_incr clauses =
  pp_to_string (fun fmt -> pp_clauses indent indent_incr fmt clauses)

let pp_assoc_ty_clauses (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (clauses : string list) : unit =
  match clauses with
  | [] -> ()
  | clauses ->
      Format.fprintf fmt "\n%swhere" indent;
      List.iteri
        (fun i clause ->
          let sep = if i + 1 = List.length clauses then ";" else "," in
          Format.fprintf fmt "\n%s%s%s" (indent ^ indent_incr) clause sep)
        clauses

let assoc_ty_clauses_to_string indent indent_incr clauses =
  pp_to_string (fun fmt -> pp_assoc_ty_clauses indent indent_incr fmt clauses)

(** Helper to format "where" clauses *)
let predicates_and_trait_clauses_to_string (env : fmt_env) (indent : string)
    (indent_incr : string) (generics : generic_params) : string list * string =
  let params, _ = generic_params_to_strings env generics in
  let clauses = generic_clauses_to_strings env generics in
  (* Split between the inherited clauses and the local clauses *)
  let clauses = clauses_to_string indent indent_incr clauses in
  (params, clauses)

let pp_generic_params_single_line (env : fmt_env) (fmt : Format.formatter)
    (generics : generic_params) : unit =
  let params, _ = generic_params_to_strings env generics in
  let all = params @ generic_clauses_to_strings env generics in
  if all <> [] then Format.fprintf fmt "<%a>" (pp_sep_list ", " pp_string) all

let generic_params_to_string_single_line env generics =
  pp_to_string (fun fmt -> pp_generic_params_single_line env fmt generics)

(** Print a built-in attribute the way it is written in the source. *)
let pp_rustc_attribute_kind (fmt : Format.formatter)
    (kind : rustc_attribute_kind) : unit =
  match kind with
  | RustcAttributeKindAutomaticallyDerived ->
      pp_string fmt "automatically_derived"
  | RustcAttributeKindCold -> pp_string fmt "cold"
  | RustcAttributeKindDeprecated (deprecation, _, _) ->
      pp_string fmt "deprecated";
      let since =
        match deprecation.since with
        | RustcDeprecatedSinceRustcVersion v ->
            Some (Printf.sprintf "%d.%d.%d" v.major v.minor v.patch)
        | RustcDeprecatedSinceFuture -> Some "future"
        | RustcDeprecatedSinceNonStandard since -> Some since
        | RustcDeprecatedSinceUnspecified | RustcDeprecatedSinceErr -> None
      in
      let since = Option.map (fun since -> "since = \"" ^ since ^ "\"") since in
      let note =
        Option.map
          (fun (note : rustc_ident) -> "note = \"" ^ note.name ^ "\"")
          deprecation.note
      in
      let args = List.filter_map (fun x -> x) [ since; note ] in
      if args <> [] then Format.fprintf fmt "(%s)" (String.concat ", " args)
  | RustcAttributeKindExportName (name, _) ->
      Format.fprintf fmt "export_name = \"%s\"" name
  | RustcAttributeKindFundamental -> pp_string fmt "fundamental"
  | RustcAttributeKindIgnore (_, reason) ->
      pp_string fmt "ignore";
      Option.iter (fun reason -> Format.fprintf fmt " = \"%s\"" reason) reason
  | RustcAttributeKindInline (inline, _) -> (
      match inline with
      | RustcInlineAttrNone -> pp_string fmt "inline"
      | RustcInlineAttrHint -> pp_string fmt "inline(hint)"
      | RustcInlineAttrAlways -> pp_string fmt "inline(always)"
      | RustcInlineAttrNever -> pp_string fmt "inline(never)"
      | RustcInlineAttrForce _ -> pp_string fmt "rustc_force_inline")
  | RustcAttributeKindLinkSection name ->
      Format.fprintf fmt "link_section = \"%s\"" name
  | RustcAttributeKindLinkage (linkage, _) ->
      let linkage =
        match linkage with
        | RustcLinkageAvailableExternally -> "available_externally"
        | RustcLinkageExternalWeak -> "extern_weak"
        | RustcLinkageExternal -> "external"
        | RustcLinkageInternal -> "internal"
        | RustcLinkageLinkOnceAny -> "linkonce"
        | RustcLinkageLinkOnceODR -> "linkonce_odr"
        | RustcLinkageWeakAny -> "weak"
        | RustcLinkageWeakODR -> "weak_odr"
      in
      Format.fprintf fmt "linkage = \"%s\"" linkage
  | RustcAttributeKindMayDangle _ -> pp_string fmt "may_dangle"
  | RustcAttributeKindNaked _ -> pp_string fmt "naked"
  | RustcAttributeKindNoLink -> pp_string fmt "no_link"
  | RustcAttributeKindNoMangle _ -> pp_string fmt "no_mangle"
  | RustcAttributeKindNonExhaustive _ -> pp_string fmt "non_exhaustive"
  | RustcAttributeKindOptimize (optimize, _) -> (
      match optimize with
      | RustcOptimizeAttrDefault -> pp_string fmt "optimize(default)"
      | RustcOptimizeAttrDoNotOptimize -> pp_string fmt "optimize(none)"
      | RustcOptimizeAttrSpeed -> pp_string fmt "optimize(speed)"
      | RustcOptimizeAttrSize -> pp_string fmt "optimize(size)")
  | RustcAttributeKindRustcAlign (align, _) ->
      Format.fprintf fmt "rustc_align(%d)" align
  | RustcAttributeKindRustcAllocator -> pp_string fmt "rustc_allocator"
  | RustcAttributeKindRustcAllocatorZeroed ->
      pp_string fmt "rustc_allocator_zeroed"
  | RustcAttributeKindRustcAllocatorZeroedVariant name ->
      Format.fprintf fmt "rustc_allocator_zeroed_variant = \"%s\"" name
  | RustcAttributeKindRustcDeallocator -> pp_string fmt "rustc_deallocator"
  | RustcAttributeKindRustcIntrinsic llvm ->
      pp_string fmt "rustc_intrinsic";
      Option.iter (fun llvm -> Format.fprintf fmt "(llvm = \"%s\")" llvm) llvm
  | RustcAttributeKindRustcNoWritable -> pp_string fmt "rustc_no_writable"
  | RustcAttributeKindRustcNonnullOptimizationGuaranteed ->
      pp_string fmt "rustc_nonnull_optimization_guaranteed"
  | RustcAttributeKindRustcReallocator -> pp_string fmt "rustc_reallocator"
  | RustcAttributeKindRustcTestEntrypointMarker -> pp_string fmt "test"
  | RustcAttributeKindShouldPanic reason ->
      pp_string fmt "should_panic";
      Option.iter
        (fun reason -> Format.fprintf fmt "(expected = \"%s\")" reason)
        reason
  | RustcAttributeKindTargetFeature (features, _, was_forced) ->
      let features = List.map (fun (feature, _) -> feature) features in
      let key = if was_forced then "force" else "enable" in
      Format.fprintf fmt "target_feature(%s = \"%s\")" key
        (String.concat "," features)
  | RustcAttributeKindTrackCaller _ -> pp_string fmt "track_caller"

let pp_item_id (env : fmt_env) (fmt : Format.formatter) (id : item_id) : unit =
  match find_short_name env id with
  | Some name -> pp_name env fmt name
  | None -> pp_string fmt (item_id_to_pretty_string id)

let pp_maybe_assoc_item_id (env : fmt_env) (fmt : Format.formatter)
    (id : maybe_assoc_item_id) : unit =
  match id with
  | ItemFree id -> pp_item_id env fmt id
  | ItemAssoc (trait_id, item_id) ->
      Format.fprintf fmt "%a::%s" (pp_trait_decl_id env) trait_id
        (GAstUtils.get_assoc_item_name env.crate trait_id item_id)

let pp_attribute_unindented (env : fmt_env) (fmt : Format.formatter)
    (attr : attribute) : unit =
  match attr with
  | AttrOpaque -> pp_string fmt "#[charon::opaque]"
  | AttrExclude -> pp_string fmt "#[charon::exclude]"
  | AttrRename name -> Format.fprintf fmt "#[charon::rename(\"%s\")]" name
  | AttrVariantsPrefix prefix ->
      Format.fprintf fmt "#[charon::variants_prefix(\"%s\")]" prefix
  | AttrVariantsSuffix suffix ->
      Format.fprintf fmt "#[charon::variants_suffix(\"%s\")]" suffix
  | AttrTransparent -> pp_string fmt "#[charon::transparent]"
  | AttrIsContract (kind, id) ->
      let target =
        pp_to_string (fun fmt -> pp_maybe_assoc_item_id env fmt id)
      in
      Format.fprintf fmt "#[charon::contract(kind = %S, for = %S)]" kind target
  | AttrHasContract (kind, contract) ->
      Format.fprintf fmt "#[charon::has_contract(kind = %S, contract = %a)]"
        kind (pp_item_id env) (IdFun contract)
  | AttrDocComment comment ->
      let lines = String.split_on_char '\n' comment in
      pp_sep_list "\n" pp_string fmt (List.map (fun line -> "///" ^ line) lines)
  | AttrBuiltin kind -> Format.fprintf fmt "#[%a]" pp_rustc_attribute_kind kind
  | AttrUnknown attr -> Format.fprintf fmt "#[%a]" pp_raw_attribute attr

let pp_attribute (env : fmt_env) (indent : string) (fmt : Format.formatter)
    (attr : attribute) : unit =
  (* An attribute may span several lines: the caller indents the first line, we
     indent the subsequent ones ourselves. *)
  let attr = pp_to_string (fun fmt -> pp_attribute_unindented env fmt attr) in
  pp_sep_list ("\n" ^ indent) pp_string fmt (String.split_on_char '\n' attr)

let pp_item_intro (env : fmt_env) (indent : string) (keyword : string)
    (id : item_id) (fmt : Format.formatter) (meta : item_meta) : unit =
  let full_name = full_name_to_string env meta.name in
  let name, full_name_comment =
    match has_short_name env id with
    | Some short_name ->
        (name_to_string env short_name, "// Full name: " ^ full_name ^ "\n")
    | None ->
        let shortens =
          List.exists
            (function
              | PeImpl (ImplElemTrait (impl_id, _, _)) ->
                  Option.is_some (trait_impl_short_name env impl_id)
              | _ -> false)
            meta.name
        in
        if shortens then
          (name_to_string env meta.name, "// Full name: " ^ full_name ^ "\n")
        else (full_name, "")
  in
  let attributes =
    List.filter_map
      (fun attr ->
        (* Doc-comments are long and don't affect the semantics; skip them. *)
        match attr with
        | AttrDocComment _ -> None
        | _ ->
            Some
              (indent
              ^ pp_to_string (fun fmt -> pp_attribute env indent fmt attr)
              ^ "\n"))
      meta.attr_info.attributes
    |> String.concat ""
  in
  let lang_item =
    match meta.lang_item with
    | None -> ""
    | Some id ->
        let id = show_rustc_lang_item id in
        (* The derived printer includes the generated OCaml module and variant prefix. *)
        let prefix = "Generated_Types.RustcLangItem" in
        assert (String.starts_with ~prefix id);
        let id =
          String.sub id (String.length prefix)
            (String.length id - String.length prefix)
        in
        indent ^ "#[lang_item(" ^ id ^ ")]\n"
  in
  let diagnostic_item =
    match meta.diagnostic_item with
    | None -> ""
    | Some id -> indent ^ "#[diagnostic_item(\"" ^ id ^ "\")]\n"
  in
  let public = if meta.attr_info.public then "pub " else "" in
  let extern = if meta.is_extern then "extern " else "" in
  Format.fprintf fmt "%s%s%s%s%s%s%s%s %s" full_name_comment attributes
    lang_item diagnostic_item indent public extern keyword name

let item_intro_to_string env indent keyword id meta =
  pp_to_string (fun fmt -> pp_item_intro env indent keyword id fmt meta)

let pp_type_decl (env : fmt_env) (fmt : Format.formatter) (def : type_decl) :
    unit =
  let keyword =
    match def.kind with
    | Struct _ -> "struct"
    | Union _ -> "union"
    | Enum _ -> "enum"
    | Alias _ -> "type"
    | Opaque | TDeclError _ -> "opaque type"
  in
  let intro =
    item_intro_to_string env "" keyword (IdType def.def_id) def.item_meta
  in
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env "" tab_incr def.generics
  in
  let params =
    if params <> [] then "<" ^ String.concat ", " params ^ ">" else ""
  in
  let nl_or_space = if clauses = "" then " " else "\n" in
  match def.kind with
  | Struct fields ->
      Format.fprintf fmt "%s%s%s%s{" intro params clauses nl_or_space;
      if fields <> [] then (
        pp_string fmt "\n";
        List.iter
          (fun field -> Format.fprintf fmt "    %a,\n" (pp_field env) field)
          fields);
      pp_string fmt "}"
  | Enum variants ->
      Format.fprintf fmt "%s%s%s%s{\n" intro params clauses nl_or_space;
      List.iter
        (fun variant -> Format.fprintf fmt "    %a,\n" (pp_variant env) variant)
        variants;
      pp_string fmt "}"
  | Union fields ->
      Format.fprintf fmt "%s%s%s%s{\n" intro params clauses nl_or_space;
      List.iter
        (fun field -> Format.fprintf fmt "    %a,\n" (pp_field env) field)
        fields;
      pp_string fmt "}"
  | Alias ty ->
      Format.fprintf fmt "%s%s%s = %s" intro params clauses
        (ty_to_string env ty)
  | Opaque -> Format.fprintf fmt "%s%s%s" intro params clauses
  | TDeclError err ->
      Format.fprintf fmt "%s%s%s = ERROR(%s)" intro params clauses err

let local_id_to_pretty_string (id : local_id) : string =
  "_" ^ LocalId.to_string id

let local_to_string_with_id (v : local) : string =
  match v.name with
  | None -> "_" ^ LocalId.to_string v.index
  | Some name -> name ^ "_" ^ LocalId.to_string v.index

let local_to_string (v : local) : string = local_to_string_with_id v

let compute_local_names (locals : locals) : (local_id * string option) list =
  let name_counts = Hashtbl.create (List.length locals.locals * 2) in
  let add_count name =
    let count =
      match Hashtbl.find_opt name_counts name with
      | None -> 0
      | Some count -> count
    in
    Hashtbl.replace name_counts name (count + 1)
  in
  List.iter
    (fun (local : local) ->
      add_count (local_to_string_with_id local);
      match local.name with
      | None -> ()
      | Some name -> add_count name)
    locals.locals;
  List.map
    (fun (local : local) ->
      let name =
        match local.name with
        | Some name when name <> "" && Hashtbl.find name_counts name = 1 -> name
        | _ -> local_to_string_with_id local
      in
      (local.index, Some name))
    locals.locals

let fmt_env_set_locals (env : fmt_env) (locals : locals) : fmt_env =
  { env with locals = compute_local_names locals }

let local_id_to_string (env : fmt_env) (id : LocalId.id) : string =
  match List.find_opt (fun (i, _) -> i = id) env.locals with
  | None -> local_id_to_pretty_string id
  | Some (_, None) -> local_id_to_pretty_string id
  | Some (_, Some name) -> name

let rec pp_projection_elem (env : fmt_env) (subplace : place)
    (fmt : Format.formatter) (pe : projection_elem) : unit =
  let sub = place_to_string env subplace in
  match pe with
  | Deref -> Format.fprintf fmt "(*%s)" sub
  | ProjIndex (off, from_end) ->
      let idx_pre = if from_end then "-" else "" in
      Format.fprintf fmt "%s[%s%s]" sub idx_pre (operand_to_string env off)
  | Subslice (from, to_, from_end) ->
      let to_ =
        if from_end then "-" ^ operand_to_string env to_
        else operand_to_string env to_
      in
      Format.fprintf fmt "%s[%s..%s]" sub (operand_to_string env from) to_
  | Field (opt_variant_id, fid) ->
      pp_field_projection env sub subplace.ty fmt opt_variant_id fid
  | PtrMetadata -> Format.fprintf fmt "%s.metadata" sub
  | Offset (n, in_bounds, _, _) ->
      Format.fprintf fmt "%s.%s!(%s)" sub (offset_method in_bounds)
        (operand_to_string env n)

and pp_place (env : fmt_env) (fmt : Format.formatter) (p : place) : unit =
  match p.kind with
  | PlaceLocal var_id -> pp_string fmt (local_id_to_string env var_id)
  | PlaceProjection (subplace, pe) -> pp_projection_elem env subplace fmt pe
  | PlaceGlobal global_ref ->
      Format.fprintf fmt "%a%a" (pp_global_decl_id env) global_ref.id
        (pp_generic_args env) global_ref.generics

and place_to_string env p = pp_to_string (fun fmt -> pp_place env fmt p)

and pp_nullop (env : fmt_env) (fmt : Format.formatter) (op : nullop) : unit =
  match op with
  | UbChecks -> pp_string fmt "ub_checks"
  | ContractChecks -> pp_string fmt "contract_checks"
  | OverflowChecks -> pp_string fmt "overflow_checks"

and pp_unop (env : fmt_env) (fmt : Format.formatter) (unop : unop) : unit =
  match unop with
  | Not -> pp_string fmt "~"
  | Neg om -> Format.fprintf fmt "%a.-" pp_overflow_mode om
  | Cast cast_kind -> pp_cast_kind env fmt cast_kind
  | VTableLookup (vtable, field) ->
      Format.fprintf fmt "vtable_lookup<%s>"
        (vtable_field_to_string env vtable field)

(** The name of the field of the vtable struct that holds the entry. *)
and vtable_field_to_string (env : fmt_env) (vtable : type_decl_ref)
    (field : v_table_field) : string =
  let field_id =
    match
      Option.bind
        (TypeDeclId.Map.find_opt vtable.id env.crate.type_decls)
        Result.to_option
    with
    | Some { src = VTableType (_, field_map, _); _ } ->
        List.find_index (( = ) field) field_map
    | _ -> None
  in
  Option.fold field_id ~none:(show_v_table_field field) ~some:(fun field_id ->
      Option.value
        (adt_field_to_string env vtable.id None (FieldId.of_int field_id))
        ~default:(string_of_int field_id))

and pp_overflow_mode (fmt : Format.formatter) (mode : overflow_mode) : unit =
  match mode with
  | OWrap -> pp_string fmt "wrap"
  | OUB -> pp_string fmt "ub"
  | OPanic -> pp_string fmt "panic"

and pp_binop (fmt : Format.formatter) (binop : binop) : unit =
  match binop with
  | BitXor -> pp_string fmt "^"
  | BitAnd -> pp_string fmt "&"
  | BitOr -> pp_string fmt "|"
  | Eq -> pp_string fmt "=="
  | Lt -> pp_string fmt "<"
  | Le -> pp_string fmt "<="
  | Ne -> pp_string fmt "!="
  | Ge -> pp_string fmt ">="
  | Gt -> pp_string fmt ">"
  | Div om -> Format.fprintf fmt "%a./" pp_overflow_mode om
  | Rem om -> Format.fprintf fmt "%a.%%" pp_overflow_mode om
  | Add om -> Format.fprintf fmt "%a.+" pp_overflow_mode om
  | Sub om -> Format.fprintf fmt "%a.-" pp_overflow_mode om
  | Mul om -> Format.fprintf fmt "%a.*" pp_overflow_mode om
  | Shl om -> Format.fprintf fmt "%a.<<" pp_overflow_mode om
  | Shr om -> Format.fprintf fmt "%a.>>" pp_overflow_mode om
  | Cmp -> pp_string fmt "cmp"

and pp_operand (env : fmt_env) (fmt : Format.formatter) (op : operand) : unit =
  match op with
  | Read p -> Format.fprintf fmt "read %s" (place_to_string env p)
  | Copy (p, _) -> Format.fprintf fmt "copy %s" (place_to_string env p)
  | Move p -> Format.fprintf fmt "move %s" (place_to_string env p)
  | Constant cv ->
      Format.fprintf fmt "const %s" (constant_expr_to_string env cv)

and operand_to_string env op = pp_to_string (fun fmt -> pp_operand env fmt op)

and operand_ty (op : operand) : ty =
  match op with
  | Copy (p, _) | Read p | Move p -> p.ty
  | Constant cv -> cv.ty

and pp_aggregate (env : fmt_env) (agg : aggregate_kind) (fmt : Format.formatter)
    (fields : operand list) : unit =
  let fields = List.map (operand_to_string env) fields in
  match agg with
  | AggregatedAdt (tref, opt_variant_id, opt_field_id) ->
      if tref.builtin = Some TTuple then
        let trailing_comma = if List.length fields = 1 then "," else "" in
        Format.fprintf fmt "(%a%s)"
          (pp_sep_list ", " pp_string)
          fields trailing_comma
      else
        let def_id = tref.id in
        let pp_variant fmt =
          match opt_variant_id with
          | None -> pp_type_decl_id env fmt def_id
          | Some variant_id -> pp_adt_variant env def_id fmt variant_id
        in
        let fields =
          match adt_field_names env def_id opt_variant_id with
          | None ->
              fields
              |> List.mapi (fun i value ->
                     FieldId.to_string (FieldId.of_int i) ^ ": " ^ value)
          | Some field_names ->
              let field_names =
                match opt_field_id with
                | None -> field_names
                (* Only keep the selected field *)
                | Some field_id ->
                    [ List.nth field_names (FieldId.to_int field_id) ]
              in
              let fields = List.combine field_names fields in
              List.map (fun (field, value) -> field ^ ": " ^ value) fields
        in
        Format.fprintf fmt "%t { %a }" pp_variant
          (pp_sep_list ", " pp_string)
          fields
  | AggregatedArray (_ty, _cg, _) ->
      Format.fprintf fmt "[%a]" (pp_sep_list ", " pp_string) fields
  | AggregatedRawPtr (_, refk) ->
      let refk =
        match refk with
        | RShared -> "const"
        | RMut -> "mut "
      in
      Format.fprintf fmt "*%s (%a)" refk (pp_sep_list ", " pp_string) fields

and pp_rvalue (env : fmt_env) (fmt : Format.formatter) (rv : rvalue) : unit =
  match rv with
  | Use (op, NoRetag) -> Format.fprintf fmt "noretag %a" (pp_operand env) op
  | Use (op, YesRetag) -> pp_operand env fmt op
  | RvRef (p, bk, op) -> begin
      let p = place_to_string env p in
      let borrow_kind =
        match bk with
        | BShared -> "&"
        | BMut -> "&mut "
        | BTwoPhaseMut -> "&two-phase-mut "
        | BUniqueImmutable -> "&uniq "
        | BShallow -> "&shallow "
      in
      if ty_is_unit (operand_ty op) then Format.fprintf fmt "%s%s" borrow_kind p
      else
        Format.fprintf fmt "%s%s with_metadata(%s)" borrow_kind p
          (operand_to_string env op)
    end
  | RawPtr (p, pk, op) -> begin
      let p = place_to_string env p in
      let ptr_kind =
        match pk with
        | RShared -> "&raw const "
        | RMut -> "&raw mut "
      in
      if ty_is_unit (operand_ty op) then Format.fprintf fmt "%s%s" ptr_kind p
      else
        Format.fprintf fmt "%s%s with_metadata(%s)" ptr_kind p
          (operand_to_string env op)
    end
  | NullaryOp op -> pp_nullop env fmt op
  | UnaryOp (unop, op) ->
      Format.fprintf fmt "%a(%a)" (pp_unop env) unop (pp_operand env) op
  | BinaryOp (binop, op1, op2) ->
      Format.fprintf fmt "%a %a %a" (pp_operand env) op1 pp_binop binop
        (pp_operand env) op2
  | Discriminant p ->
      Format.fprintf fmt "@discriminant(%s)" (place_to_string env p)
  | Repeat (v, count, _, _) ->
      Format.fprintf fmt "[%s; %s]" (operand_to_string env v)
        (constant_expr_to_string env count)
  | Aggregate (akind, ops) -> pp_aggregate env akind fmt ops

let pp_fn_operand (env : fmt_env) (fmt : Format.formatter) (op : fn_operand) :
    unit =
  match op with
  | FnOpRegular func -> pp_fn_ptr env fmt func
  | FnOpDynamic (op, { regions }) ->
      Format.fprintf fmt "(%a)" (pp_operand env) op;
      if regions <> [] then
        Format.fprintf fmt "<%a>"
          (pp_sep_list ", " pp_string)
          (List.map (region_to_string env) regions)

let pp_call (env : fmt_env) (indent : string) (fmt : Format.formatter)
    (call : call) : unit =
  Format.fprintf fmt "%s%a(%a)" indent (pp_fn_operand env) call.func
    (pp_sep_list ", " (pp_operand env))
    call.args

let pp_assertion (env : fmt_env) (fmt : Format.formatter) (a : assertion) : unit
    =
  Format.fprintf fmt "assert(%s == %s)"
    (operand_to_string env a.cond)
    (Bool.to_string a.expected);
  Option.iter
    (fun (kind : builtin_assert_kind) ->
      let kind =
        match kind with
        | BoundsCheck _ -> "bounds_check"
        | Overflow _ -> "overflow"
        | OverflowNeg _ -> "overflow_neg"
        | DivisionByZero _ -> "division_by_zero"
        | RemainderByZero _ -> "remainder_by_zero"
        | MisalignedPointerDereference _ -> "misaligned_pointer_dereference"
        | NullPointerDereference -> "null_pointer_dereference"
        | NullReferenceCreated -> "null_reference_created"
        | InvalidEnumConstruction _ -> "invalid_enum_construction"
        | ResumedAfterReturn -> "resumed_after_return"
        | ResumedAfterPanic -> "resumed_after_panic"
        | ResumedAfterDrop -> "resumed_after_drop"
      in
      Format.fprintf fmt " (%s)" kind)
    a.check_kind

let pp_place_type_constraint (env : fmt_env) (fmt : Format.formatter)
    (constraint_ : place_type_constraint) : unit =
  let { place; ty; variance } = constraint_ in
  let relation =
    match variance with
    | Covariant -> ":<"
    | Invariant -> ":="
    | Contravariant -> ":>"
    | Bivariant | VaUnknown -> assert false
  in
  Format.fprintf fmt "%a %s %s" (pp_place env) place relation
    (ty_to_string env ty)

let pp_borrowck_statement (env : fmt_env) (fmt : Format.formatter)
    (statement : borrowck_statement) : unit =
  match statement with
  | FakeRead place -> Format.fprintf fmt "fake_read(%a)" (pp_place env) place
  | SetType constraint_ ->
      Format.fprintf fmt "set %a" (pp_place_type_constraint env) constraint_
  | SetOutlives pred ->
      Format.fprintf fmt "set %s"
        (outlives_to_string_with ty_to_string env pred)

let pp_abort_kind (env : fmt_env) (fmt : Format.formatter) (a : abort_kind) :
    unit =
  match a with
  | AbortPanic -> pp_string fmt "panic"
  | AbortUndefinedBehavior -> pp_string fmt "undefined_behavior"
  | AbortUnwindTerminate Abi -> pp_string fmt "unwind_terminate(abi)"
  | AbortUnwindTerminate InCleanup ->
      pp_string fmt "unwind_terminate(in_cleanup)"

(** Print what happens when an assert statement fails. A panic calls the
    assert's [call]. *)
let pp_assert_on_failure (env : fmt_env) (asrt : assertion)
    (fmt : Format.formatter) (on_failure : abort_kind) : unit =
  match on_failure with
  | AbortPanic -> Format.fprintf fmt "panic(%a)" (pp_call env "") asrt.call
  | _ -> pp_abort_kind env fmt on_failure

(** Small helper *)
let pp_fun_sig_with_name (env : fmt_env) (indent : string)
    (indent_incr : string) (attribute : string option) (name : string option)
    (args : local list option) (fmt : Format.formatter) (sg : bound_fun_sig) :
    unit =
  let { item_binder_params = generics; item_binder_value = sg; _ } = sg in
  let env = fmt_env_replace_generics_and_preds env generics in
  let ty_to_string = ty_to_string env in

  (* Unsafe keyword *)
  let unsafe = if sg.is_unsafe then "unsafe " else "" in
  let abi = abi_prefix sg.abi in

  (* Generics and predicates *)
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in

  (* Return type *)
  let ret_ty = sg.output in
  let ret_ty = if ty_is_unit ret_ty then "" else " -> " ^ ty_to_string ret_ty in

  (* Arguments *)
  let pp_args fmt =
    match args with
    | None ->
        pp_sep_list ", "
          (fun fmt ty -> pp_string fmt (ty_to_string ty))
          fmt sg.inputs
    | Some args ->
        let args = List.combine args sg.inputs in
        pp_sep_list ", "
          (fun fmt (var, rty) ->
            Format.fprintf fmt "%s : %s" (local_to_string var)
              (ty_to_string rty))
          fmt args
  in

  let attribute =
    match attribute with
    | None -> ""
    | Some attr -> attr ^ " "
  in
  let name =
    match name with
    | None -> ""
    | Some name -> " " ^ name
  in
  let variadic =
    if not sg.is_variadic then "" else if sg.inputs = [] then "..." else ", ..."
  in
  Format.fprintf fmt "%s%s%s%sfn%s%s(%t%s)%s%s" indent attribute unsafe abi name
    params pp_args variadic ret_ty clauses

let pp_fun_sig (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (sg : fun_sig item_binder) : unit =
  let { item_binder_params = generics; item_binder_value = sg; _ } = sg in
  let env = fmt_env_replace_generics_and_preds env generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in
  Format.fprintf fmt "%s%s%sfn%s(" indent
    (if sg.is_unsafe then "unsafe " else "")
    (abi_prefix sg.abi) params;
  pp_sep_list ", "
    (fun fmt ty -> pp_string fmt (ty_to_string env ty))
    fmt sg.inputs;
  if sg.is_variadic then
    pp_string fmt (if sg.inputs = [] then "..." else ", ...");
  pp_string fmt ")";
  if not (ty_is_unit sg.output) then
    Format.fprintf fmt " -> %s" (ty_to_string env sg.output);
  pp_string fmt clauses

let pp_locals (env : fmt_env) (indent : string) (fmt : Format.formatter)
    (locals : locals) : unit =
  let env = fmt_env_set_locals env locals in
  let pp_local_decl fmt var =
    let kind =
      if var.index = LocalId.zero then "return"
      else if LocalId.to_int var.index <= locals.arg_count then
        "arg #" ^ LocalId.to_string var.index
      else
        match var.name with
        | Some _ -> "local"
        | None -> "anonymous local"
    in
    let drop_flag_for =
      match var.drop_flag_for with
      | None -> ""
      | Some place -> "; drop flag for " ^ place_to_string env place
    in
    Format.fprintf fmt "%slet %s%s: %s; // %s%s" indent
      (if var.is_mutable then "mut " else "")
      (local_id_to_string env var.index)
      (ty_to_string env var.local_ty)
      kind drop_flag_for;
    List.iter
      (fun constraint_ ->
        Format.fprintf fmt "\n%s    where %a;" indent
          (pp_place_type_constraint env)
          constraint_)
      var.borrowck_constraints
  in
  pp_sep_list "\n" pp_local_decl fmt locals.locals

let pp_trait_decl (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (def : trait_decl) : unit =
  let restriction =
    match def.impl_restriction with
    | Unrestricted -> ""
    | Restricted name -> "impl(in " ^ name_to_string env name ^ ") "
  in
  let safety = if def.is_unsafe then "unsafe " else "" in
  let auto = if def.is_auto then "auto " else "" in
  let keyword = restriction ^ safety ^ auto ^ "trait" in
  let intro =
    item_intro_to_string env indent keyword (IdTraitDecl def.def_id)
      def.item_meta
  in
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr def.generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in
  let indent1 = indent ^ indent_incr in
  let consts : trait_assoc_const list = AssocConstId.Map.values def.consts in
  let types = AssocTypeId.Map.values def.types in
  let methods = TraitMethodId.Map.values def.methods in
  Format.fprintf fmt "%s%s%s" intro params clauses;
  if def.implied_clauses <> [] || consts <> [] || types <> [] || methods <> []
  then (
    pp_string fmt "\n{\n";
    List.iter
      (fun clause ->
        Format.fprintf fmt "%s%a\n" indent1
          (fun fmt clause ->
            pp_trait_proof env fmt clause.clause_id clause.trait None)
          clause)
      def.implied_clauses;
    List.iter
      (fun (c : trait_assoc_const) ->
        Format.fprintf fmt "%sconst %s : %s\n" indent1 c.name
          (ty_to_string env c.ty))
      consts;
    List.iter
      (fun (bound_ty : trait_assoc_ty binder) ->
        let env = fmt_env_push_generics_and_preds env bound_ty.binder_params in
        let params =
          let params, _ =
            generic_params_to_strings env bound_ty.binder_params
          in
          if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
        in
        Format.fprintf fmt "%stype %s%s" indent1 bound_ty.binder_value.name
          params;
        Option.iter
          (fun (default : trait_assoc_ty_impl) ->
            Format.fprintf fmt " = %s" (ty_to_string env default.value))
          bound_ty.binder_value.default;
        let clauses =
          generic_clauses_to_strings env bound_ty.binder_params
          @ List.map
              (fun c ->
                pp_to_string (fun fmt ->
                    pp_trait_proof env fmt c.clause_id c.trait None))
              bound_ty.binder_value.implied_clauses
        in
        Format.fprintf fmt "%s\n"
          (assoc_ty_clauses_to_string indent1 indent_incr clauses))
      types;
    List.iter
      (fun (m : trait_method binder) ->
        let env = fmt_env_push_generics_and_preds env m.binder_params in
        List.iter
          (function
            | AttrDocComment _ -> ()
            | attr ->
                Format.fprintf fmt "%s%a\n" indent1
                  (pp_attribute_unindented env)
                  attr)
          m.binder_value.item_meta.attr_info.attributes;
        let params = generic_params_to_string_single_line env m.binder_params in
        Format.fprintf fmt "%sfn %s%s" indent1 m.binder_value.name params;
        (match m.binder_value.default with
        | Some default ->
            Format.fprintf fmt " = %a" (pp_fun_decl_ref env) default
        | None -> Format.fprintf fmt ";");
        Format.fprintf fmt "\n")
      methods;
    (match def.vtable with
    | Some vtb_ref ->
        Format.fprintf fmt "%svtable: %a\n" indent1 (pp_type_decl_ref env)
          vtb_ref
    | None -> Format.fprintf fmt "%snon-dyn-compatible\n" indent1);
    pp_string fmt "}")

let pp_trait_impl (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (def : trait_impl) : unit =
  Format.fprintf fmt "%s// Full name: %s\n" indent
    (full_name_to_string env def.item_meta.name);
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr def.generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in
  let short_name =
    match trait_impl_short_name env def.def_id with
    | Some short_name -> " \"" ^ short_name ^ "\""
    | None -> ""
  in
  let indent1 = indent ^ indent_incr in
  let trait_id = def.impl_trait.id in
  let unsafe = if def.is_unsafe then "unsafe " else "" in
  let negative = if def.is_negative then "!" else "" in
  Format.fprintf fmt "%s%simpl%s%s %s%a%s" indent unsafe params short_name
    negative
    (pp_trait_decl_ref_as_impl env)
    def.impl_trait clauses;
  pp_string fmt (if clauses = "" then " {" else "\n{");
  pp_string fmt "\n";
  List.iteri
    (fun i trait_ref ->
      Format.fprintf fmt "%s%a\n" indent1
        (fun fmt (clause_id, trait_ref) ->
          pp_poly_trait_proof env fmt clause_id trait_ref)
        (TraitClauseId.of_int i, trait_ref))
    def.implied_trait_refs;
  AssocConstId.Map.to_list def.consts
  |> List.iter (fun (const_id, gref) ->
         let name =
           GAstUtils.get_assoc_const_name env.crate trait_id const_id
         in
         Format.fprintf fmt "%sconst %s = %a\n" indent1 name
           (pp_global_decl_ref env) gref);
  AssocTypeId.Map.to_list def.types
  |> List.iter (fun (type_id, (bound_ty : trait_assoc_ty_impl binder)) ->
         let name = GAstUtils.get_assoc_type_name env.crate trait_id type_id in
         let env = fmt_env_push_generics_and_preds env bound_ty.binder_params in
         let params =
           let params, _ =
             generic_params_to_strings env bound_ty.binder_params
           in
           if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
         in
         let clauses =
           generic_clauses_to_strings env bound_ty.binder_params
           @ List.mapi
               (fun i trait_ref ->
                 pp_to_string (fun fmt ->
                     pp_poly_trait_proof env fmt (TraitClauseId.of_int i)
                       trait_ref))
               bound_ty.binder_value.implied_trait_refs
         in
         Format.fprintf fmt "%stype %s%s = %s%s\n" indent1 name params
           (ty_to_string env bound_ty.binder_value.value)
           (assoc_ty_clauses_to_string indent1 indent_incr clauses));
  TraitMethodId.Map.to_list def.methods
  |> List.iter (fun (method_id, (f : fun_decl_ref binder)) ->
         let name = GAstUtils.get_method_name env.crate trait_id method_id in
         let env = fmt_env_push_generics_and_preds env f.binder_params in
         let params =
           generic_params_to_string_single_line env f.binder_params
         in
         Format.fprintf fmt "%sfn %s%s = %a\n" indent1 name params
           (pp_fun_decl_ref env) f.binder_value);
  (match def.vtable with
  | VTableInstance vtb_ref ->
      Format.fprintf fmt "%svtable: %a\n" indent1 (pp_global_decl_ref env)
        vtb_ref
  | Lazy -> Format.fprintf fmt "%svtable: lazy\n" indent1
  | UnknownVTable msg ->
      Format.fprintf fmt "%svtable: unknown // %s\n" indent1 msg
  | NotDynCompatible -> Format.fprintf fmt "%snon-dyn-compatible\n" indent1);
  pp_string fmt "}"

let pp_global_decl (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (def : global_decl) : unit =
  let keyword =
    match def.global_kind with
    | Static (is_mut, is_safe, is_thread_local) ->
        let unsafe_ = if is_safe then "" else "unsafe " in
        let name = if is_thread_local then "thread_local" else "static" in
        let mut_ = if is_mut then " mut" else "" in
        unsafe_ ^ name ^ mut_
    | NamedConst | AnonConst -> "const"
    | VTableGlobal -> "vtable"
  in
  let intro =
    item_intro_to_string env indent keyword (IdGlobal def.def_id) def.item_meta
  in
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr def.generics
  in
  let params =
    if params <> [] then "<" ^ String.concat ", " params ^ ">" else ""
  in
  let pp_metadata fmt (metadata : constant_expr) =
    if not (ty_is_unit metadata.ty) then
      Format.fprintf fmt " with_metadata(%a)" (pp_constant_expr env) metadata
  in
  Format.fprintf fmt "%s%s: %a%s%s= %a%a" intro params (pp_ty env) def.ty
    clauses
    (if clauses = "" then " " else "\n ")
    (pp_constant_expr env) def.value pp_metadata def.ptr_metadata

let pp_asm_register fmt (reg : asm_register) =
  match reg with
  | Explicit name -> Format.fprintf fmt "%S" name
  | Class name -> pp_string fmt name

let pp_asm_operand env fmt (operand : asm_operand) =
  match operand with
  | In (reg, value) ->
      Format.fprintf fmt "in(%a) %a" pp_asm_register reg (pp_operand env) value
  | Out (reg, late, place) -> (
      let op = if late then "lateout" else "out" in
      Format.fprintf fmt "%s(%a) " op pp_asm_register reg;
      match place with
      | Some place -> pp_place env fmt place
      | None -> pp_string fmt "_")
  | InOut (reg, late, value, place) -> (
      let op = if late then "inlateout" else "inout" in
      Format.fprintf fmt "%s(%a) %a => " op pp_asm_register reg (pp_operand env)
        value;
      match place with
      | Some place -> pp_place env fmt place
      | None -> pp_string fmt "_")
  | Const value -> Format.fprintf fmt "const %a" (pp_constant_expr env) value
  | SymFn value -> Format.fprintf fmt "sym %a" (pp_fn_ptr env) value
  | SymStatic value ->
      Format.fprintf fmt "sym %a" (pp_global_decl_ref env) value
  | Label branch ->
      Format.fprintf fmt "label(branch %d)" (BranchId.to_int branch)

let pp_print_inline_asm env fmt (asm : inline_asm) =
  let mac =
    match asm.kind with
    | Asm -> "asm"
    | NakedAsm -> "naked_asm"
  in
  let template = Buffer.create 64 in
  List.iter
    (function
      | AsmTemplateText text ->
          String.iter
            (fun c ->
              if c = '{' || c = '}' then Buffer.add_char template c;
              Buffer.add_char template c)
            text
      | AsmTemplatePlaceholder (operand_id, modifier, _) ->
          Buffer.add_char template '{';
          Buffer.add_string template
            (string_of_int (AsmOperandId.to_int operand_id));
          Option.iter
            (fun modifier ->
              Buffer.add_char template ':';
              Buffer.add_string template (uchar_to_utf8 modifier))
            modifier;
          Buffer.add_char template '}')
    asm.template;
  Format.fprintf fmt "%s!(%S" mac (Buffer.contents template);
  List.iter
    (fun operand -> Format.fprintf fmt ", %a" (pp_asm_operand env) operand)
    asm.operands;
  let options = asm.options in
  let flags =
    [
      (options.pure, "pure");
      (options.nomem, "nomem");
      (options.readonly, "readonly");
      (options.preserves_flags, "preserves_flags");
      (options.noreturn, "noreturn");
      (options.nostack, "nostack");
      (options.att_syntax, "att_syntax");
      (options.may_unwind, "may_unwind");
    ]
    |> List.filter_map (fun (enabled, name) ->
           if enabled then Some name else None)
  in
  if flags <> [] then
    Format.fprintf fmt ", options(%s)" (String.concat ", " flags);
  pp_string fmt ")"

module Llbc = struct
  (** Pretty-printing for LLBC AST (generic functions) *)

  let pp_print_call = pp_call
  let pp_print_place = pp_place
  let pp_print_fn_ptr = pp_fn_ptr
  let pp_print_rvalue = pp_rvalue
  let pp_print_assertion = pp_assertion
  let pp_print_borrowck_statement = pp_borrowck_statement
  let pp_print_abort_kind = pp_abort_kind

  open LlbcAst

  let rec pp_statement (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (st : statement) : unit =
    List.iter
      (fun line -> Format.fprintf fmt "%s// %s\n" indent line)
      st.comments_before;
    match st.kind with
    | Nop -> ()
    | kind -> pp_statement_kind env indent indent_incr fmt kind

  and pp_unwind_block (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (on_unwind : block) : unit =
    let block =
      pp_to_string (fun fmt -> pp_block env "" indent_incr fmt on_unwind)
    in
    let lines =
      match List.rev (String.split_on_char '\n' block) with
      | "" :: lines -> List.rev lines
      | lines -> List.rev lines
    in
    match lines with
    | [] -> ()
    | first :: rest ->
        Format.fprintf fmt "\n%s↳⚡ %s" indent first;
        let indent = indent ^ indent_incr in
        List.iter (fun line -> Format.fprintf fmt "\n%s%s" indent line) rest

  and pp_branch_block (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (label : string) (block : block) : unit =
    let indent1 = indent ^ indent_incr in
    Format.fprintf fmt "\n%s%s => {\n%a%s}" indent label
      (pp_block env indent1 indent_incr)
      block indent

  and pp_statement_kind (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (st : statement_kind) : unit =
    match st with
    | Assign (p, rv) ->
        Format.fprintf fmt "%s%a = %a" indent (pp_print_place env) p
          (pp_print_rvalue env) rv
    | Borrowck statement ->
        Format.fprintf fmt "%s%a" indent
          (pp_print_borrowck_statement env)
          statement
    | SetDiscriminant (p, variant_id) ->
        Format.fprintf fmt "%s@discriminant(%s) = %s" indent
          (place_to_string env p)
          (VariantId.to_string variant_id)
    | StorageLive var_id ->
        Format.fprintf fmt "%sstorage_live(%s)" indent
          (local_id_to_string env var_id)
    | StorageDead var_id ->
        Format.fprintf fmt "%sstorage_dead(%s)" indent
          (local_id_to_string env var_id)
    | PlaceMention place ->
        Format.fprintf fmt "%s_ = %s" indent (place_to_string env place)
    | Drop (p, fn_ptr, kind, on_unwind) ->
        let kind =
          match kind with
          | Precise -> "drop"
          | Conditional -> "conditional_drop"
        in
        Format.fprintf fmt "%s%s[%a] %s%a" indent kind (pp_print_fn_ptr env)
          fn_ptr (place_to_string env p)
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | DropEmptyBox (p, on_unwind) ->
        Format.fprintf fmt "%sdrop_empty_box %s%a" indent
          (place_to_string env p)
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | Assert (asrt, on_failure, on_unwind) ->
        Format.fprintf fmt "%s%a else %a%a" indent (pp_print_assertion env) asrt
          (pp_assert_on_failure env asrt)
          on_failure
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | InlineAsm (asm, fallthrough, labels, on_unwind) ->
        Format.fprintf fmt "%s%a" indent (pp_print_inline_asm env) asm;
        if fallthrough = None && labels = [] then
          pp_unwind_block env indent indent_incr fmt on_unwind
        else
          let indent1 = indent ^ indent_incr in
          Format.fprintf fmt " {";
          Option.iter
            (fun target ->
              pp_branch_block env indent1 indent_incr fmt "fallthrough" target)
            fallthrough;
          List.iteri
            (fun i target ->
              pp_branch_block env indent1 indent_incr fmt
                ("label " ^ string_of_int i)
                target)
            labels;
          Format.fprintf fmt "\n%s}" indent;
          pp_unwind_block env indent indent_incr fmt on_unwind
    | Call (call, dest, on_unwind) ->
        Format.fprintf fmt "%s%a = %a%a" indent (pp_place env) dest
          (pp_print_call env "") call
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | Panic (call, on_unwind) ->
        Format.fprintf fmt "%spanic(%a)%a" indent (pp_print_call env "") call
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | UndefinedBehavior ->
        Format.fprintf fmt "%s%a" indent (pp_print_abort_kind env)
          AbortUndefinedBehavior
    | UnwindTerminate (reason, _) ->
        Format.fprintf fmt "%s%a" indent (pp_print_abort_kind env)
          (AbortUnwindTerminate reason)
    | Return -> Format.fprintf fmt "%sreturn" indent
    | UnwindResume -> Format.fprintf fmt "%sunwind_continue" indent
    | Break i -> Format.fprintf fmt "%sbreak %d" indent i
    | Continue i -> Format.fprintf fmt "%scontinue %d" indent i
    | Nop -> Format.fprintf fmt "%snop" indent
    | Switch (data, branches) -> (
        let branch branch_id = List.nth branches (BranchId.to_int branch_id) in
        let pp_multiway keyword scrutinee pp_case =
          let indent1 = indent ^ indent_incr in
          let indent2 = indent1 ^ indent_incr in
          let cases_by_branch = switch_group_by_branch data in
          Format.fprintf fmt "%s%s %s {\n" indent keyword scrutinee;
          let first = ref true in
          List.iteri
            (fun i be ->
              let branch_id = BranchId.of_int i in
              let cases = BranchId.nth cases_by_branch branch_id in
              let cases =
                if cases = [] then "_"
                else
                  let cases =
                    pp_to_string (fun fmt ->
                        pp_sep_list " | " (pp_case env) fmt cases)
                  in
                  if data.fallback = Some branch_id then cases ^ " | _"
                  else cases
              in
              if !first then first := false else pp_string fmt "\n";
              Format.fprintf fmt "%s%s => {\n%a%s}," indent1 cases
                (pp_block env indent2 indent_incr)
                be indent1)
            branches;
          Format.fprintf fmt "\n%s}" indent
        in
        match (data.scrutinee, switch_as_if data) with
        | SwitchValue op, Some (then_branch, else_branch) ->
            let true_st = branch then_branch in
            let false_st = branch else_branch in
            let op = operand_to_string env op in
            let inner_indent = indent ^ indent_incr in
            Format.fprintf fmt "%sif %s {\n%a%s} else {\n%a%s}" indent op
              (pp_block env inner_indent indent_incr)
              true_st indent
              (pp_block env inner_indent indent_incr)
              false_st indent
        | SwitchValue op, None ->
            pp_multiway "switch" (operand_to_string env op) pp_constant_expr
        | SwitchDiscriminant place, None ->
            pp_multiway "match" (place_to_string env place) pp_match_pattern
        | SwitchDiscriminant _, Some _ -> assert false)
    | Loop loop_blk ->
        Format.fprintf fmt "%sloop {\n%a%s}" indent
          (pp_block env (indent ^ indent_incr) indent_incr)
          loop_blk indent

  and pp_block (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (b : block) : unit =
    List.iter
      (fun st ->
        pp_statement env indent indent_incr fmt st;
        match st.kind with
        | Nop -> ()
        | _ -> pp_string fmt "\n")
      b.statements
end

module Ullbc = struct
  let pp_print_call = pp_call
  let pp_print_place = pp_place
  let pp_print_rvalue = pp_rvalue
  let pp_print_assertion = pp_assertion
  let pp_print_borrowck_statement = pp_borrowck_statement
  let pp_print_abort_kind = pp_abort_kind

  open UllbcAst

  let rec pp_statement (env : fmt_env) (indent : string)
      (fmt : Format.formatter) (st : statement) : unit =
    List.iter
      (fun line -> Format.fprintf fmt "%s// %s\n" indent line)
      st.comments_before;
    pp_statement_kind env indent fmt st.kind

  and pp_statement_kind (env : fmt_env) (indent : string)
      (fmt : Format.formatter) (st : statement_kind) : unit =
    match st with
    | Assign (p, rv) ->
        Format.fprintf fmt "%s%a = %a" indent (pp_print_place env) p
          (pp_print_rvalue env) rv
    | Borrowck statement ->
        Format.fprintf fmt "%s%a" indent
          (pp_print_borrowck_statement env)
          statement
    | SetDiscriminant (p, variant_id) ->
        Format.fprintf fmt "%s@discriminant(%s) = %s" indent
          (place_to_string env p)
          (variant_id_to_pretty_string variant_id)
    | Assert (asrt, abort_kind) ->
        Format.fprintf fmt "%s%a else %a" indent (pp_print_assertion env) asrt
          (pp_assert_on_failure env asrt)
          abort_kind
    | StorageLive var_id ->
        Format.fprintf fmt "%sstorage_live(%s)" indent
          (local_id_to_string env var_id)
    | StorageDead var_id ->
        Format.fprintf fmt "%sstorage_dead(%s)" indent
          (local_id_to_string env var_id)
    | PlaceMention place ->
        Format.fprintf fmt "%s_ = %s" indent (place_to_string env place)
    | Nop -> Format.fprintf fmt "%snop" indent

  let pp_switch (env : fmt_env) (indent : string) (fmt : Format.formatter)
      (data : switch_data) (branches : block_id list) : unit =
    let branch branch_id = List.nth branches (BranchId.to_int branch_id) in
    match (data.scrutinee, switch_as_if data) with
    | SwitchValue op, Some (then_branch, else_branch) ->
        let true_block = branch then_branch in
        let false_block = branch else_branch in
        Format.fprintf fmt "%sif %s -> %s else -> %s" indent
          (operand_to_string env op)
          (block_id_to_string true_block)
          (block_id_to_string false_block)
    | ((SwitchValue _ | SwitchDiscriminant _) as scrutinee), None ->
        let keyword, scrutinee =
          match scrutinee with
          | SwitchValue op -> ("switch", operand_to_string env op)
          | SwitchDiscriminant place -> ("match", place_to_string env place)
        in
        let fallback =
          data.fallback
          |> Option.map (fun branch_id ->
                 "otherwise: " ^ block_id_to_string (branch branch_id))
          |> Option.to_list
        in
        let targets =
          List.map
            (fun (case, branch_id) ->
              pp_to_string (fun fmt -> pp_match_pattern env fmt case)
              ^ ": "
              ^ block_id_to_string (branch branch_id))
            data.branches
          @ fallback
        in
        Format.fprintf fmt "%s%s %s -> %s" indent keyword scrutinee
          (String.concat ", " targets)
    | SwitchDiscriminant _, Some _ -> assert false

  let rec pp_terminator (env : fmt_env) (indent : string)
      (fmt : Format.formatter) (st : terminator) : unit =
    List.iter
      (fun line -> Format.fprintf fmt "%s// %s\n" indent line)
      st.comments_before;
    pp_terminator_kind env indent fmt st.kind

  and pp_terminator_kind (env : fmt_env) (indent : string)
      (fmt : Format.formatter) (st : terminator_kind) : unit =
    match st with
    | Goto bid -> Format.fprintf fmt "%sgoto %s" indent (block_id_to_string bid)
    | Switch (data, branches) -> pp_switch env indent fmt data branches
    | Call (call, dest, tgt, unwind) ->
        Format.fprintf fmt "%s%a = %a -> %s (unwind: %s)" indent (pp_place env)
          dest (pp_print_call env "") call (block_id_to_string tgt)
          (block_id_to_string unwind)
    | Drop (kind, p, fn_ptr, tgt, unwind) ->
        let kind =
          match kind with
          | Precise -> "drop"
          | Conditional -> "conditional_drop"
        in
        Format.fprintf fmt "%s%s[%a] %s -> %s (unwind: %s)" indent kind
          (pp_fn_ptr env) fn_ptr (place_to_string env p)
          (block_id_to_string tgt)
          (block_id_to_string unwind)
    | DropEmptyBox (p, tgt, unwind) ->
        Format.fprintf fmt "%sdrop_empty_box %s -> %s (unwind: %s)" indent
          (place_to_string env p) (block_id_to_string tgt)
          (block_id_to_string unwind)
    | TAssert (asrt, tgt, unwind) ->
        Format.fprintf fmt "%sassert %a -> %s (unwind: %s)" indent
          (pp_print_assertion env) asrt (block_id_to_string tgt)
          (block_id_to_string unwind)
    | InlineAsm (asm, fallthrough, labels, on_unwind) ->
        let targets =
          Option.to_list
            (Option.map
               (fun target -> "fallthrough: " ^ block_id_to_string target)
               fallthrough)
          @ List.mapi
              (fun i target ->
                "label " ^ string_of_int i ^ ": " ^ block_id_to_string target)
              labels
        in
        let targets = targets @ [ "unwind: " ^ block_id_to_string on_unwind ] in
        Format.fprintf fmt "%s%a -> %s" indent (pp_print_inline_asm env) asm
          (String.concat ", " targets)
    | Panic (call, on_unwind) ->
        Format.fprintf fmt "%spanic(%a) -> (unwind: %s)" indent
          (pp_print_call env "") call
          (block_id_to_string on_unwind)
    | UndefinedBehavior ->
        Format.fprintf fmt "%s%a" indent (pp_print_abort_kind env)
          AbortUndefinedBehavior
    | UnwindTerminate (reason, _) ->
        Format.fprintf fmt "%s%a" indent (pp_print_abort_kind env)
          (AbortUnwindTerminate reason)
    | Return -> Format.fprintf fmt "%sreturn" indent
    | UnwindResume -> Format.fprintf fmt "%sunwind_continue" indent

  let pp_block (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (id : BlockId.id) (block : block) : unit =
    let indent1 = indent ^ indent_incr in
    let kind =
      match block.kind with
      | Regular -> ""
      | Cleanup -> " (cleanup)"
      | Terminate -> " (terminate)"
    in
    Format.fprintf fmt "%s%s%s: {\n" indent (block_id_to_string id) kind;
    List.iter
      (fun st -> Format.fprintf fmt "%a;\n" (pp_statement env indent1) st)
      block.statements;
    Format.fprintf fmt "%a;\n%s}"
      (pp_terminator env indent1)
      block.terminator indent

  let pp_blocks (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (blocks : block list) : unit =
    blocks
    |> BlockId.mapi (fun id block -> (id, block))
    |> pp_sep_list "\n\n"
         (fun fmt (id, block) -> pp_block env indent indent_incr fmt id block)
         fmt
end

let pp_llbc_block (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (body : LlbcAst.block) : unit =
  Llbc.pp_block env indent indent_incr fmt body

let pp_ullbc_block (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (id : UllbcAst.BlockId.id) (block : UllbcAst.block)
    : unit =
  Ullbc.pp_block env indent indent_incr fmt id block

let pp_ullbc_blocks (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (blocks : UllbcAst.block list) : unit =
  Ullbc.pp_blocks env indent indent_incr fmt blocks

let pp_fun_decl (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (def : fun_decl) : unit =
  let keyword =
    (if def.signature.is_unsafe then "unsafe " else "")
    ^ abi_prefix def.signature.abi
    ^ "fn"
  in
  let intro =
    item_intro_to_string env indent keyword (IdFun def.def_id) def.item_meta
  in
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr def.generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in
  let n_args = List.length def.signature.inputs in
  let args_of_locals (locals : locals) =
    let env = fmt_env_set_locals env locals in
    locals.locals |> List.tl
    |> Collections.List.prefix n_args
    |> List.map (fun var -> local_id_to_string env var.index)
  in
  let arg_names =
    match def.body with
    | StructuredBody { locals; _ } | UnstructuredBody { locals; _ } ->
        args_of_locals locals
    | IntrinsicBody (_, arg_names, _, _) ->
        arg_names
        |> Collections.List.mapi (fun i name ->
               let id = LocalId.of_int (i + 1) in
               match name with
               | Some name -> name ^ "_" ^ LocalId.to_string id
               | None -> "_" ^ LocalId.to_string id)
    | ErrorBody _
    | ExternBody _
    | MissingBody
    | OpaqueBody
    | TargetDispatchBody _ ->
        List.init n_args (fun i -> "_" ^ string_of_int (i + 1))
  in
  let args = List.combine def.signature.inputs arg_names in
  Format.fprintf fmt "%s%s(" intro params;
  pp_sep_list ", "
    (fun fmt (ty, name) ->
      Format.fprintf fmt "%s: %s" name (ty_to_string env ty))
    fmt args;
  if def.signature.is_variadic then
    if def.signature.inputs = [] then Format.fprintf fmt "..."
    else Format.fprintf fmt ", ...";
  pp_string fmt ")";
  if not (ty_is_unit def.signature.output) then
    Format.fprintf fmt " -> %s" (ty_to_string env def.signature.output);
  pp_string fmt clauses;
  match def.body with
  | StructuredBody { locals; body; _ } ->
      let env = fmt_env_set_locals env locals in
      let body_indent = indent ^ indent_incr in
      Format.fprintf fmt "\n%s{\n%a\n\n%a%s}" indent
        (pp_locals env body_indent)
        locals
        (pp_llbc_block env body_indent indent_incr)
        body indent
  | UnstructuredBody { locals; body; _ } ->
      let env = fmt_env_set_locals env locals in
      let body_indent = indent ^ indent_incr in
      Format.fprintf fmt "\n%s{\n%a\n\n%a\n%s}" indent
        (pp_locals env body_indent)
        locals
        (pp_ullbc_blocks env body_indent indent_incr)
        body indent
  | ExternBody (symbol, definition) -> (
      Format.fprintf fmt "\n%s= <extern:%s>" indent symbol;
      match definition with
      | StronglyLinked definition ->
          Format.fprintf fmt " linked(strong) to %a" (pp_fun_decl_ref env)
            definition
      | WeaklyLinked definitions ->
          Format.fprintf fmt " linked(weak) to %a"
            (Format.pp_print_list
               ~pp_sep:(fun fmt () -> Format.pp_print_string fmt ", ")
               (pp_fun_decl_ref env))
            definitions
      | AllocatorShim definition ->
          Format.fprintf fmt " linked(alloc) to %a" (pp_fun_decl_ref env)
            definition
      | Unlinked -> ())
  | IntrinsicBody (name, _, fallback, fallback_is_spec) -> (
      Format.fprintf fmt "\n%s= <intrinsic:%s>" indent name;
      match fallback with
      | Some fallback ->
          let spec = if fallback_is_spec then " (spec)" else "" in
          Format.fprintf fmt " with fallback%s %a" spec (pp_fun_decl_ref env)
            fallback
      | None -> ())
  | OpaqueBody -> Format.fprintf fmt "\n%s= <opaque>" indent
  | MissingBody -> Format.fprintf fmt "\n%s= <missing>" indent
  | ErrorBody error -> Format.fprintf fmt "\n%s= error(\"%s\")" indent error.msg
  | TargetDispatchBody targets ->
      let body_indent = indent ^ indent_incr in
      Format.fprintf fmt "\n%s= target_dispatch {\n" indent;
      List.iter
        (fun (target, fdecl) ->
          Format.fprintf fmt "%s%s => %a,\n" body_indent target
            (pp_fun_decl_ref env) fdecl)
        targets;
      Format.fprintf fmt "%s}" indent

let crate_to_fmt_env (crate : crate) : fmt_env =
  { crate; generics = []; locals = [] }

let pp_crate (fmt : Format.formatter) (m : crate) : unit =
  let env : fmt_env = crate_to_fmt_env m in
  let first = ref true in
  let emit (pp : Format.formatter -> unit) : unit =
    if !first then first := false else pp_string fmt "\n\n";
    pp fmt
  in
  let emit_string s = emit (fun fmt -> pp_string fmt s) in
  let format_item (id : item_id) : unit =
    match id with
    | IdType id -> (
        match
          Option.bind (TypeDeclId.Map.find_opt id m.type_decls) Result.to_option
        with
        | Some d -> emit (fun fmt -> pp_type_decl env fmt d)
        | None ->
            emit_string ("Missing decl: " ^ item_id_to_pretty_string (IdType id))
        )
    | IdGlobal id -> (
        match
          Option.bind
            (GlobalDeclId.Map.find_opt id m.global_decls)
            Result.to_option
        with
        | Some d -> emit (fun fmt -> pp_global_decl env "" tab_incr fmt d)
        | None ->
            emit_string
              ("Missing decl: " ^ item_id_to_pretty_string (IdGlobal id)))
    | IdTraitDecl id -> (
        match
          Option.bind
            (TraitDeclId.Map.find_opt id m.trait_decls)
            Result.to_option
        with
        | Some d -> emit (fun fmt -> pp_trait_decl env "" tab_incr fmt d)
        | None ->
            emit_string
              ("Missing decl: " ^ item_id_to_pretty_string (IdTraitDecl id)))
    | IdTraitImpl id -> (
        match
          Option.bind
            (TraitImplId.Map.find_opt id m.trait_impls)
            Result.to_option
        with
        | Some d -> emit (fun fmt -> pp_trait_impl env "" tab_incr fmt d)
        | None ->
            emit_string
              ("Missing decl: " ^ item_id_to_pretty_string (IdTraitImpl id)))
    | IdFun id -> (
        match
          Option.bind (FunDeclId.Map.find_opt id m.fun_decls) Result.to_option
        with
        | Some d -> emit (fun fmt -> pp_fun_decl env "" tab_incr fmt d)
        | None ->
            emit_string ("Missing decl: " ^ item_id_to_pretty_string (IdFun id))
        )
  in
  let ids_of_group = function
    | NonRecGroup id -> [ id ]
    | RecGroup ids -> ids
  in
  Option.iter
    (fun entry_point ->
      emit (fun fmt ->
          Format.fprintf fmt "// Entry point: %a" (pp_fun_decl_ref env)
            entry_point))
    m.entry_point;
  (match m.declarations with
  | None ->
      List.iter
        (fun d -> emit (fun fmt -> pp_type_decl env fmt d))
        (List.filter_map Result.to_option (TypeDeclId.Map.values m.type_decls));
      List.iter
        (fun d -> emit (fun fmt -> pp_global_decl env "" tab_incr fmt d))
        (List.filter_map Result.to_option
           (GlobalDeclId.Map.values m.global_decls));
      List.iter
        (fun d -> emit (fun fmt -> pp_trait_decl env "" tab_incr fmt d))
        (List.filter_map Result.to_option
           (TraitDeclId.Map.values m.trait_decls));
      List.iter
        (fun d -> emit (fun fmt -> pp_trait_impl env "" tab_incr fmt d))
        (List.filter_map Result.to_option
           (TraitImplId.Map.values m.trait_impls));
      List.iter
        (fun d -> emit (fun fmt -> pp_fun_decl env "" tab_incr fmt d))
        (List.filter_map Result.to_option (FunDeclId.Map.values m.fun_decls))
  | Some declarations ->
      declarations
      |> List.iter (function
           | TypeGroup g ->
               List.iter (fun id -> format_item (IdType id)) (ids_of_group g)
           | FunGroup g ->
               List.iter (fun id -> format_item (IdFun id)) (ids_of_group g)
           | GlobalGroup g ->
               List.iter (fun id -> format_item (IdGlobal id)) (ids_of_group g)
           | TraitDeclGroup g ->
               List.iter
                 (fun id -> format_item (IdTraitDecl id))
                 (ids_of_group g)
           | TraitImplGroup g ->
               List.iter
                 (fun id -> format_item (IdTraitImpl id))
                 (ids_of_group g)
           | MixedGroup g -> List.iter format_item (ids_of_group g)));
  if not !first then pp_string fmt "\n\n"
