(** WARNING: this file is partially auto-generated. Do not edit `OfPostcard.ml`
    by hand. Edit `generate_ml/templates/OfPostcard.ml` instead, or improve the code
    generation tool so avoid the need for hand-writing things.

    `generate_ml/templates/OfPostcard.ml` contains the manual definitions and some `(*
    __REPLACEn__ *)` comments. These comments are replaced by auto-generated
    definitions by running `make generate-asts` in the crate root. The
    code-generation code is in `charon/src/bin/generate-asts`.
 *)

open OfPostcardBasic
open Identifiers
open Generated_Meta
open Generated_Values
open Generated_Types
open Generated_Expressions
open Generated_GAst
open Generated_FullAst
open Scalars
open DeserializationCtx

type of_postcard_ctx = DeserializationCtx.t

let empty_of_postcard_ctx = DeserializationCtx.empty ()

(** Values that come up often are deduplicated in the serialized output: the first
    occurrence of a value is serialized in full along with an id, and later
    occurrences only mention that id. *)
let dedup_val_of_postcard (tbl : 'a DedupTbl.t)
    (of_postcard : of_postcard_ctx -> postcard_state -> ('a, string) result)
    (ctx : of_postcard_ctx) (st : postcard_state) : ('a, string) result =
  combine_error_msgs st __FUNCTION__
    (let* tag = int_of_postcard ctx st in
     match tag with
     | 0 ->
         let* id = DedupId.id_of_postcard ctx st in
         let* v = of_postcard ctx st in
         DedupTbl.replace tbl id v;
         Ok v
     | 1 ->
         let* id = DedupId.id_of_postcard ctx st in
         begin
           match DedupTbl.find_opt tbl id with
           | Some v -> Ok v
           | None ->
               Error
                 "Deduplication key not found; there is a serialization mismatch \
                  between Rust and OCaml"
         end
     | 2 -> of_postcard ctx st
     | _ -> Error "invalid deduplicated value representation")

let path_buf_of_postcard = string_of_postcard

let opt_indexed_map_of_postcard :
    'a0 'a1.
    (of_postcard_ctx -> postcard_state -> ('a0, string) result) ->
    (of_postcard_ctx -> postcard_state -> ('a1, string) result) ->
    of_postcard_ctx ->
    postcard_state ->
    ('a1 option list, string) result =
 fun arg0_of_postcard arg1_of_postcard ctx st ->
  list_of_postcard (option_of_postcard arg1_of_postcard) ctx st

(* __REPLACE0__ *)

(* We replace the `FileId` with the corresponding file. *)
and file_id_of_postcard (ctx : of_postcard_ctx) (st : postcard_state) :
    (file_id, string) result =
  combine_error_msgs st __FUNCTION__
    (let* file_id = FileId.id_of_postcard ctx st in
     try Ok (FileTbl.find ctx.id_to_file_map file_id)
     with Not_found ->
       let valid_keys =
         FileTbl.fold (fun key _ acc -> FileId.to_string key :: acc) ctx.id_to_file_map []
       in
       Error
         ("unknown file id: " ^ FileId.to_string file_id ^ ". valid ids are: "
        ^ String.concat ", " valid_keys))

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
and name_of_postcard (ctx : of_postcard_ctx) (st : postcard_state) :
    (name, string) result =
  combine_error_msgs st __FUNCTION__
    (let name_node_of_postcard ctx st =
       let* parent = name_of_postcard ctx st in
       let* elem = path_elem_of_postcard ctx st in
       Ok (parent @ [ elem ])
     in
     let* name =
       option_of_postcard
         (dedup_val_of_postcard ctx.name_dedup_tbl name_node_of_postcard)
         ctx st
     in
     Ok (Option.value name ~default:[]))

(* We record the file in the table of files. *)
and file_of_postcard (ctx : of_postcard_ctx) (st : postcard_state) :
    (file, string) result =
  combine_error_msgs st __FUNCTION__
    (let* id = FileId.id_of_postcard ctx st in
     let* name = file_name_of_postcard ctx st in
     let* crate_name = string_of_postcard ctx st in
     let* contents = option_of_postcard string_of_postcard ctx st in
     let file : file = { name; crate_name; contents } in
     FileTbl.add ctx.id_to_file_map id file;
     Ok file)
