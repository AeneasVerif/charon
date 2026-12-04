//! Generate OCaml decoders for the serialization formats of our types.
use super::GenerateCtx;
use super::util::*;
use crate::ir;
use charon_lib::ast::*;
use itertools::Itertools;

/// Types whose decoders are hand-written in the templates: we replace a `FileId` with the
/// corresponding file, record each `File` in the table of files, and turn the hash-consed linked
/// list of a `Name` back into a list.
const MANUAL_DECODERS: &[&str] = &["FileId", "File", "Name", "NameNode"];

/// A serialization format.
pub trait Wire {
    /// The name of the format, used in the names of decoders, e.g. `ty_of_json`.
    const NAME: &str;
    /// The name of the decoder input.
    const INPUT: &str;
    /// The type of the decoder input.
    const INPUT_TY: &str;

    fn scalar_decoder(ty: &ScalarTy) -> &'static str;

    /// The input to decode a field from, or `None` if the field can be skipped without decoding it.
    fn field_input(field: &ir::Field) -> Option<String>;

    /// Code that decodes a struct with these fields then evaluates `decode_fields`.
    fn decode_struct(fields: &[ir::Field], decode_fields: String) -> String;

    /// Code that decodes an enum, given the code that decodes the fields of each variant.
    fn decode_enum(variants: Vec<(&ir::Variant, String)>) -> String;
}

pub struct Json;
pub struct Postcard;

/// A JSON pattern that matches the given fields and binds each of them to a variable.
fn json_fields_pattern(fields: &[ir::Field]) -> String {
    if let [field] = fields
        && field.field.is_positional
    {
        make_ocaml_ident(&field.field.name)
    } else if fields.iter().all(|f| f.field.is_positional) {
        let pat = fields
            .iter()
            .map(|f| make_ocaml_ident(&f.field.name))
            .join("; ");
        format!("`List [ {pat} ]")
    } else {
        let pat = fields
            .iter()
            .map(|f| {
                let var = if f.field.is_opaque() {
                    "_".to_string()
                } else {
                    make_ocaml_ident(&f.field.name)
                };
                format!("(\"{}\", {var});", f.field.name)
            })
            .join(" ");
        format!("`Assoc [ {pat} ]")
    }
}

impl Wire for Json {
    const NAME: &str = "json";
    const INPUT: &str = "js";
    const INPUT_TY: &str = "json";

    fn scalar_decoder(ty: &ScalarTy) -> &'static str {
        match ty {
            ScalarTy::Bool => "bool_of_json",
            ScalarTy::Char => "char_of_json",
            ScalarTy::Integer(
                IntegerTy::Signed(IntTy::I128) | IntegerTy::Unsigned(UIntTy::U128),
            ) => "big_int_of_json",
            ScalarTy::Integer(_) => "int_of_json",
            ScalarTy::Float(_) => "float_of_json",
        }
    }

    fn field_input(field: &ir::Field) -> Option<String> {
        (!field.field.is_opaque()).then(|| make_ocaml_ident(&field.field.name))
    }

    fn decode_struct(fields: &[ir::Field], decode_fields: String) -> String {
        let pat = if fields.is_empty() {
            "`Null".to_string()
        } else {
            json_fields_pattern(fields)
        };
        format!("match js with | {pat} -> {decode_fields} | _ -> Error \"\"")
    }

    fn decode_enum(variants: Vec<(&ir::Variant, String)>) -> String {
        let branches = variants
            .into_iter()
            .map(|(ir::Variant { variant, fields }, decode_fields)| {
                let name = &variant.name;
                let pat = if fields.is_empty() {
                    format!("`String \"{name}\"")
                } else {
                    format!("`Assoc [ (\"{name}\", {}) ]", json_fields_pattern(fields))
                };
                format!("| {pat} -> {decode_fields}")
            })
            .join("\n");
        format!("match js with {branches} | _ -> Error \"\"")
    }
}

impl Wire for Postcard {
    const NAME: &str = "postcard";
    const INPUT: &str = "st";
    const INPUT_TY: &str = "postcard_state";

    fn scalar_decoder(ty: &ScalarTy) -> &'static str {
        match ty {
            ScalarTy::Bool => "bool_of_postcard",
            ScalarTy::Char => "char_of_postcard",
            ScalarTy::Integer(IntegerTy::Signed(int_ty)) => match int_ty {
                IntTy::Isize => "isize_of_postcard",
                IntTy::I8 => "i8_of_postcard",
                IntTy::I16 => "i16_of_postcard",
                IntTy::I32 => "i32_of_postcard",
                IntTy::I64 => "i64_of_postcard",
                IntTy::I128 => "big_int_of_postcard",
            },
            ScalarTy::Integer(IntegerTy::Unsigned(uint_ty)) => match uint_ty {
                UIntTy::Usize => "usize_of_postcard",
                UIntTy::U8 => "u8_of_postcard",
                UIntTy::U16 => "u16_of_postcard",
                UIntTy::U32 => "u32_of_postcard",
                UIntTy::U64 => "u64_of_postcard",
                UIntTy::U128 => "big_uint_of_postcard",
            },
            ScalarTy::Float(FloatTy::F32) => "f32_of_postcard",
            ScalarTy::Float(_) => "float_of_postcard",
        }
    }

    fn field_input(_field: &ir::Field) -> Option<String> {
        Some("st".to_string())
    }

    fn decode_struct(_fields: &[ir::Field], decode_fields: String) -> String {
        decode_fields
    }

    fn decode_enum(variants: Vec<(&ir::Variant, String)>) -> String {
        let branches = variants
            .into_iter()
            .map(|(v, decode_fields)| format!("| {} -> {decode_fields}", v.variant.id.index()))
            .join("\n");
        format!(
            "let* __tag = int_of_postcard ctx st in match __tag with {branches} | _ -> Error (\"unknown enum variant tag: \" ^ string_of_int __tag)"
        )
    }
}

impl<'a> GenerateCtx<'a> {
    /// The decoder for a type, as an OCaml expression.
    fn decoder<W: Wire>(&self, ty: &ir::Ty) -> String {
        let name = W::NAME;
        let app = |f: String, args: &[&ir::Ty]| {
            let args = args.iter().map(|ty| format!("({})", self.decoder::<W>(ty)));
            [f].into_iter().chain(args).join(" ")
        };
        match ty {
            ir::Ty::Scalar(ty) => W::scalar_decoder(ty).to_string(),
            ir::Ty::String => format!("string_of_{name}"),
            ir::Ty::Var(i) => format!("arg{i}_of_{name}"),
            ir::Ty::Tuple(tys) => {
                let f = match tys.len() {
                    2 => format!("pair_of_{name}"),
                    3 => format!("triple_of_{name}"),
                    len => format!("tuple_{len}_of_{name}"),
                };
                app(f, &tys.iter().collect_vec())
            }
            ir::Ty::List(ty) => app(format!("list_of_{name}"), &[ty]),
            ir::Ty::IndexMap(index, ty) => {
                let ir::Ty::Adt(index_id, _) = &**index else {
                    panic!("unexpected index type: {index:?}")
                };
                let index_name = self.crate_data.item_name(*index_id).short_str().unwrap();
                let input = W::INPUT;
                let list = app(format!("opt_indexed_map_of_{name}"), &[index, ty]);
                format!(
                    "(fun ctx {input} -> Result.map {index_name}.map_of_indexed_list ({list} ctx {input}))"
                )
            }
            ir::Ty::Result(ok, err) => app(format!("result_of_{name}"), &[ok, err]),
            ir::Ty::Pairs(key, value) => {
                let pair = app(format!("key_value_pair_of_{name}"), &[key, value]);
                format!("list_of_{name} ({pair})")
            }
            ir::Ty::Adt(id, args) => {
                let f = if let Some(tdecl) = self.crate_data.type_decls.get(*id) {
                    let (ident, module) = self.type_to_ocaml_ident_raw(tdecl);
                    match module {
                        Some((_, short)) if !self.current_ids.contains(id) => {
                            format!("{short}.{ident}")
                        }
                        _ => ident,
                    }
                } else {
                    format!("missing_type_{id}")
                };
                app(format!("{f}_of_{name}"), &args.iter().collect_vec())
            }
        }
    }

    /// Code that decodes the given fields, then builds a value with `construct`, which refers to
    /// the fields by their variables.
    fn decode_fields<W: Wire>(&self, fields: &[ir::Field], construct: String) -> String {
        let binds = fields
            .iter()
            .filter_map(|f| {
                let input = W::field_input(f)?;
                let var = if f.field.is_opaque() {
                    "_".to_string()
                } else {
                    field_var(f)
                };
                let decoder = self.decoder::<W>(&f.ty);
                Some(format!("let* {var} = {decoder} ctx {input} in"))
            })
            .join("\n");
        format!("{binds}\nOk ({construct})")
    }

    fn type_decl_to_decoder<W: Wire>(&self, decl: &ir::Decl) -> String {
        let tdecl = decl.tdecl;
        let return_ty = self.type_to_ocaml_ident(tdecl);
        let return_ty = if tdecl.generics.types.is_empty() {
            return_ty
        } else {
            format!("_ {return_ty}")
        };
        let input = W::INPUT;
        let decode = match &decl.kind {
            ir::DeclKind::Id => {
                let short_name = tdecl.item_meta.name.short_str().unwrap();
                format!("{short_name}.id_of_{} ctx {input}", W::NAME)
            }
            ir::DeclKind::Alias(ty) => format!("{} ctx {input}", self.decoder::<W>(ty)),
            ir::DeclKind::Struct(fields) => {
                let fields_with_vars = fields.iter().filter(|f| !f.field.is_opaque());
                let construct = if fields.is_empty() {
                    "()".to_string()
                } else if fields.iter().all(|f| f.field.is_positional) {
                    format!("({})", fields_with_vars.map(field_var).join(", "))
                } else {
                    format!(
                        "({{ {} }} : {return_ty})",
                        fields_with_vars.map(field_var).join("; ")
                    )
                };
                W::decode_struct(fields, self.decode_fields::<W>(fields, construct))
            }
            ir::DeclKind::Enum(variants) => {
                let variants = variants
                    .iter()
                    .filter(|v| !v.variant.is_opaque())
                    .map(|v| {
                        let rename = v.variant.renamed_name();
                        let construct = if v.fields.is_empty() {
                            rename.to_string()
                        } else {
                            format!("{rename} ({})", v.fields.iter().map(field_var).join(", "))
                        };
                        (v, self.decode_fields::<W>(&v.fields, construct))
                    })
                    .collect();
                W::decode_enum(variants)
            }
        };
        let decode = if decl.dedup {
            let decoder = match &decl.kind {
                ir::DeclKind::Alias(ty) => format!("({})", self.decoder::<W>(ty)),
                _ => format!("(fun ctx {input} -> {decode})"),
            };
            let (table, _) = self.type_to_ocaml_ident_raw(tdecl);
            format!(
                "dedup_val_of_{} ctx.{table}_dedup_tbl {decoder} ctx {input}",
                W::NAME
            )
        } else {
            decode
        };
        self.build_decoder::<W>(tdecl, &decode)
    }

    fn build_decoder<W: Wire>(&self, decl: &TypeDecl, body: &str) -> String {
        let name = W::NAME;
        let input = W::INPUT;
        let input_ty = W::INPUT_TY;
        let params = (0..decl.generics.types.len()).map(ir::Ty::Var).collect();
        let ty = ir::Ty::Adt(decl.def_id, params);
        let (ty_name, _) = self.type_to_ocaml_ident_raw(decl);
        let ty = self.type_to_ocaml_name(&ty);
        let signature = if decl.generics.types.is_empty() {
            format!(
                "{ty_name}_of_{name} (ctx : of_{name}_ctx) ({input} : {input_ty}) : ({ty}, string) result ="
            )
        } else {
            let types = &decl.generics.types;
            let gen_vars_space = (0..types.len()).map(|i| format!("'a{i}")).join(" ");

            let mut args = Vec::new();
            let mut ty_args = Vec::new();
            for i in 0..types.len() {
                args.push(format!("arg{i}_of_{name}"));
                ty_args.push(format!(
                    "(of_{name}_ctx -> {input_ty} -> ('a{i}, string) result)"
                ));
            }
            args.push("ctx".to_string());
            ty_args.push(format!("of_{name}_ctx"));
            args.push(input.to_string());
            ty_args.push(input_ty.to_string());

            let ty_args = ty_args.into_iter().join(" -> ");
            let args = args.into_iter().join(" ");
            let fun_ty = format!("{gen_vars_space}. {ty_args} -> ({ty}, string) result");
            format!("{ty_name}_of_{name} : {fun_ty} = fun {args} ->")
        };
        format!(
            r#"
        and {signature}
          combine_error_msgs {input} __FUNCTION__
            ({body})
        "#
        )
    }

    pub fn type_decls_to_decoders<W: Wire>(&mut self, tys: Vec<&TypeDecl>) -> String {
        let manual_decoders = self.names_to_type_id_set(MANUAL_DECODERS);
        let fns = tys
            .iter()
            .filter(|ty| !manual_decoders.contains(&ty.def_id))
            .map(|ty| self.type_decl_to_decoder::<W>(&self.ir.decls[&ty.def_id]))
            .format("\n");
        format!("let rec ___ = ()\n{fns}")
    }
}

/// The variable that holds the decoded value of a field.
fn field_var(field: &ir::Field) -> String {
    make_ocaml_ident(field.field.renamed_name())
}
