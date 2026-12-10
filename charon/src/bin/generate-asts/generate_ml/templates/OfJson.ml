(** WARNING: this file is partially auto-generated. Do not edit `OfJson.ml`
    by hand. Edit `generate_ml/templates/OfJson.ml` instead, or improve the code
    generation tool so avoid the need for hand-writing things.

    `generate_ml/templates/OfJson.ml` contains the manual definitions and some `(*
    __REPLACEn__ *)` comments. These comments are replaced by auto-generated
    definitions by running `make generate-asts` in the crate root. The
    code-generation code is in `charon/src/bin/generate-asts`.
 *)

open Yojson.Basic
open OfJsonBasic
open Identifiers
open Generated_Meta
open Generated_Values
open Generated_Types
open Generated_Expressions
open Generated_GAst
open Generated_FullAst
open Scalars
open DeserializationCtx

(** The default logger *)
let log = Logging.llbc_of_json_logger

type of_json_ctx = DeserializationCtx.t

let empty_of_json_ctx = DeserializationCtx.empty ()

(** Values that come up often are deduplicated in the serialized output: the first
    occurrence of a value is serialized in full along with an id, and later
    occurrences only mention that id. *)
let dedup_val_of_json (tbl : 'a DedupTbl.t)
    (of_json : of_json_ctx -> json -> ('a, string) result) (ctx : of_json_ctx)
    (js : json) : ('a, string) result =
  combine_error_msgs js __FUNCTION__
    (match js with
    | `Assoc [ ("Untagged", json) ] -> of_json ctx json
    | `Assoc [ ("Value", `List [ `Int id; json ]) ] ->
        let* v = of_json ctx json in
        DedupTbl.replace tbl (DedupId.of_int id) v;
        Ok v
    | `Assoc [ ("Deduplicated", `Int id) ] -> begin
        match DedupTbl.find_opt tbl (DedupId.of_int id) with
        | Some v -> Ok v
        | None ->
            Error
              "Deduplication key not found; there is a serialization mismatch \
               between Rust and OCaml"
      end
    | _ -> Error "")

let path_buf_of_json = string_of_json

let big_int_of_json _ (js : json) : (big_int, string) result =
    combine_error_msgs js __FUNCTION__
      (match js with
      | `Int i -> Ok (Z.of_int i)
      | `String is -> Ok (Z.of_string is)
      | _ -> Error "")

let opt_indexed_map_of_json :
    'a0 'a1.
    (of_json_ctx -> json -> ('a0, string) result) ->
    (of_json_ctx -> json -> ('a1, string) result) ->
    of_json_ctx ->
    json ->
    ( 'a1 option list, string) result =
 fun arg0_of_json arg1_of_json ctx js ->
  list_of_json (option_of_json arg1_of_json) ctx js


(* __REPLACE0__ *)

(* We replace the `FileId` with the corresponding file. *)
and file_id_of_json (ctx : of_json_ctx) (js : json) : (file_id, string) result =
  combine_error_msgs js __FUNCTION__
    (let* file_id = FileId.id_of_json ctx js in
     let file = FileTbl.find ctx.id_to_file_map file_id in
     Ok file)

module Ullbc = struct
  open UllbcAst

  (* __REPLACE1__ *)
end

module Llbc = struct
  open LlbcAst

  (* __REPLACE2__ *)
end

(* __REPLACE3__ *)

(* Names are hash-consed one path element at a time; we turn them back into lists. *)
and name_of_json (ctx : of_json_ctx) (js : json) : (name, string) result =
  combine_error_msgs js __FUNCTION__
    (let name_node_of_json ctx js =
       match js with
       | `Assoc [ ("parent", parent); ("elem", elem) ] ->
           let* parent = name_of_json ctx parent in
           let* elem = path_elem_of_json ctx elem in
           Ok (parent @ [ elem ])
       | _ -> Error ""
     in
     let* name =
       option_of_json
         (dedup_val_of_json ctx.name_dedup_tbl name_node_of_json)
         ctx js
     in
     Ok (Option.value name ~default:[]))

(* We record the file in the table of files. *)
and file_of_json (ctx : of_json_ctx) (js : json) : (file, string) result =
  combine_error_msgs js __FUNCTION__
    (match js with
    | `Assoc
        [ ("id", id); ("name", name); ("crate_name", crate_name); ("contents", contents) ]
      ->
        let* id = FileId.id_of_json ctx id in
        let* name = file_name_of_json ctx name in
        let* crate_name = string_of_json ctx crate_name in
        let* contents = option_of_json string_of_json ctx contents in
        let file : file = { name; crate_name; contents } in
        FileTbl.add ctx.id_to_file_map id file;
        Ok file
    | _ -> Error "")
