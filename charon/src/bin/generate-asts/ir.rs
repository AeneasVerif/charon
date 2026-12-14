//! A description of our AST types for the code generators, independent of the target language. It
//! hides the Rust implementation details that don't affect the serialized data: hash-consing, type
//! info caches and boxes are transparent, and newtypes are represented by their contents.
use charon_lib::ast::*;
use std::collections::HashMap;

/// Types that the IR represents by their contents or as one of the `Ty` constructors.
const HIDDEN_TYPES: &[&str] = &[
    "charon_lib::utils::hash_cons::HashConsed",
    "charon_lib::ast::type_level::type_info::WithCachedTypeInfo",
    "charon_lib::ids::index_vec::IndexVec",
    "charon_lib::ids::index_map::IndexMap",
    "charon_lib::ast::items::item_map::ItemMap",
];

/// Types that are deduplicated in the serialized output, apart from hash-consed ones (which we
/// detect automatically).
const DEDUPLICATED_TYPES: &[&str] = &["charon_lib::ast::meta::spans::Span"];

#[derive(Debug, Clone)]
pub enum Ty {
    /// The type parameter of the current declaration with this index.
    Var(usize),
    /// A type declaration, generated or provided by hand in the target language.
    Adt(TypeDeclId, Vec<Ty>),
    Scalar(ScalarTy),
    String,
    Tuple(Vec<Ty>),
    /// `Vec<T>`, `ThinVec<T>` or `IndexVec<I, T>`.
    List(Box<Ty>),
    /// `IndexMap<I, T>`.
    IndexMap(Box<Ty>, Box<Ty>),
    /// `indexmap::IndexMap<K, V>`, a list of key-value pairs.
    Pairs(Box<Ty>, Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
}

impl Ty {
    /// Replace the type variables with the given types.
    fn subst(self, args: &[Ty]) -> Ty {
        let subst = |ty: Box<Ty>| Box::new(ty.subst(args));
        match self {
            Ty::Var(i) => args[i].clone(),
            Ty::Adt(id, tys) => Ty::Adt(id, tys.into_iter().map(|ty| ty.subst(args)).collect()),
            Ty::Tuple(tys) => Ty::Tuple(tys.into_iter().map(|ty| ty.subst(args)).collect()),
            Ty::List(ty) => Ty::List(subst(ty)),
            Ty::IndexMap(index, ty) => Ty::IndexMap(subst(index), subst(ty)),
            Ty::Pairs(key, value) => Ty::Pairs(subst(key), subst(value)),
            Ty::Result(ok, err) => Ty::Result(subst(ok), subst(err)),
            Ty::Scalar(_) | Ty::String => self,
        }
    }
}

pub struct Field<'a> {
    pub field: &'a charon_lib::ast::Field,
    pub ty: Ty,
}

pub struct Variant<'a> {
    pub variant: &'a charon_lib::ast::Variant,
    pub fields: Vec<Field<'a>>,
}

pub enum DeclKind<'a> {
    /// A strongly-typed index.
    Id,
    /// A type represented as another type, e.g. type aliases and newtypes.
    Alias(Ty),
    Struct(Vec<Field<'a>>),
    Enum(Vec<Variant<'a>>),
}

pub struct Decl<'a> {
    pub tdecl: &'a TypeDecl,
    pub kind: DeclKind<'a>,
    /// Whether this type is deduplicated in the serialized output.
    pub dedup: bool,
}

/// The IR declarations of the local types of the crate, except the hidden ones.
pub struct Decls<'a> {
    krate: &'a TranslatedCrate,
    pub decls: HashMap<TypeDeclId, Decl<'a>>,
}

impl<'a> Decls<'a> {
    pub fn new(krate: &'a TranslatedCrate) -> Self {
        let mut decls = Decls {
            krate,
            decls: HashMap::new(),
        };
        for tdecl in &krate.type_decls {
            let name = tdecl.item_meta.name.debug_repr(krate);
            if tdecl.item_meta.is_local && !HIDDEN_TYPES.contains(&name.as_str()) {
                let decl = decls.decl(tdecl, &name);
                decls.decls.insert(tdecl.def_id, decl);
            }
        }
        decls
    }

    fn decl(&self, tdecl: &'a TypeDecl, name: &str) -> Decl<'a> {
        let mut dedup = DEDUPLICATED_TYPES.contains(&name);
        let kind = match &tdecl.kind {
            TypeDeclKind::Struct(fields) if fields.len() == 1 && fields[0].name == "_raw" => {
                DeclKind::Id
            }
            TypeDeclKind::Struct(fields)
                if fields.len() == 1
                    && (fields[0].is_positional
                        || tdecl
                            .item_meta
                            .attr_info
                            .attributes
                            .iter()
                            .any(|a| a.is_transparent())) =>
            {
                let field = &fields[0];
                dedup |= field.ty.as_adt().is_some_and(|tref| {
                    self.krate.item_name(tref.id).debug_repr(self.krate)
                        == "charon_lib::utils::hash_cons::HashConsed"
                });
                DeclKind::Alias(self.ty(&field.ty))
            }
            TypeDeclKind::Alias(ty) => DeclKind::Alias(self.ty(ty)),
            TypeDeclKind::Struct(fields) => DeclKind::Struct(self.fields(fields)),
            TypeDeclKind::Enum(variants) => DeclKind::Enum(
                variants
                    .iter()
                    .map(|variant| Variant {
                        variant,
                        fields: self.fields(&variant.fields),
                    })
                    .collect(),
            ),
            TypeDeclKind::Union(..) | TypeDeclKind::Opaque | TypeDeclKind::Error(_) => {
                panic!("unsupported type declaration: {name}")
            }
        };
        Decl { tdecl, kind, dedup }
    }

    fn fields(&self, fields: &'a IndexVec<FieldId, charon_lib::ast::Field>) -> Vec<Field<'a>> {
        fields
            .iter()
            .map(|field| Field {
                field,
                ty: self.ty(&field.ty),
            })
            .collect()
    }

    pub fn ty(&self, ty: &charon_lib::ast::Ty) -> Ty {
        match ty.kind() {
            TyKind::Scalar(scalar) => Ty::Scalar(*scalar),
            TyKind::TypeVar(DeBruijnVar::Free(id) | DeBruijnVar::Bound(_, id)) => {
                Ty::Var(id.index())
            }
            TyKind::Adt(tref) => {
                let mut args: Vec<Ty> = tref.generics.types.iter().map(|ty| self.ty(ty)).collect();
                let mut arg = || Box::new(args.remove(0));
                match tref.as_builtin() {
                    Some(BuiltinAdt::Box) => *arg(),
                    Some(BuiltinAdt::Tuple) => Ty::Tuple(args),
                    Some(BuiltinAdt::Str) => unimplemented!("{ty:?}"),
                    None => match self
                        .krate
                        .item_name(tref.id)
                        .debug_repr(self.krate)
                        .as_str()
                    {
                        "alloc::vec::Vec" | "thin_vec::ThinVec" => Ty::List(arg()),
                        "alloc::string::String" | "ustr::Ustr" => Ty::String,
                        "nonmax::NonMaxU16" => {
                            Ty::Scalar(ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U16)))
                        }
                        "charon_lib::utils::hash_cons::HashConsed"
                        | "charon_lib::ast::type_level::type_info::WithCachedTypeInfo" => *arg(),
                        "charon_lib::ids::index_vec::IndexVec" => {
                            Ty::List(Box::new(args.pop().unwrap()))
                        }
                        "charon_lib::ids::index_map::IndexMap" => Ty::IndexMap(arg(), arg()),
                        "core::result::Result" => Ty::Result(arg(), arg()),
                        // A newtype: we represent it by its contents.
                        "charon_lib::ast::items::item_map::ItemMap" => {
                            let fields = self.krate.type_decls[tref.id].kind.as_struct().unwrap();
                            self.ty(&fields[0].ty).subst(&args)
                        }
                        "indexmap::map::IndexMap" => Ty::Pairs(arg(), arg()),
                        _ => Ty::Adt(tref.id, args),
                    },
                }
            }
            _ => unimplemented!("{ty:?}"),
        }
    }
}
