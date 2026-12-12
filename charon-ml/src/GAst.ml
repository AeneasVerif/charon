(** Definitions shared between the ULLBC and the LLBC ASTs. *)
open Types

open Meta
open Expressions
include Generated_GAst
include Generated_FullAst

(* FIXME(#287): Avoid derives triggering deprecation warnings *)
[@@@alert "-deprecated"]

type var = local
[@@ocaml.deprecated "use [local] instead"] [@@deriving show, eq, ord]

(* Hand-written because they don't exist in rust *)
type type_declaration_group = TypeDeclId.id g_declaration_group
[@@deriving show]

type fun_declaration_group = FunDeclId.id g_declaration_group [@@deriving show]

type global_declaration_group = GlobalDeclId.id g_declaration_group
[@@deriving show]

type trait_declaration_group = TraitDeclId.id g_declaration_group
[@@deriving show]

type trait_impl_group = TraitImplId.id g_declaration_group [@@deriving show]
type mixed_declaration_group = item_id g_declaration_group [@@deriving show]

(* Hand-written because the rust equivalent isn't generic *)

(** A crate. The items that we registered but didn't translate are [Error]. *)
type crate = {
  name : string;
  preset : preset option;
  target_information : (string * target_info) list;
  runtime_checks : runtime_checks;
  assoc_item_names : assoc_item_names TraitDeclId.Map.t;
  short_names : name AnyDeclIdHashMap.t;
  declarations : declaration_group list option;
  type_decls : (type_decl, not_translated) result TypeDeclId.Map.t;
  fun_decls : (fun_decl, not_translated) result FunDeclId.Map.t;
  global_decls : (global_decl, not_translated) result GlobalDeclId.Map.t;
  trait_decls : (trait_decl, not_translated) result TraitDeclId.Map.t;
  trait_impls : (trait_impl, not_translated) result TraitImplId.Map.t;
  entry_point : fun_decl_ref option;
  global_ctors : (string * global_decl_id list) list;
}
[@@deriving show]
