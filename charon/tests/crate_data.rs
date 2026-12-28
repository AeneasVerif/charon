use charon_lib::ast::from_rustc;
use charon_lib::formatter::IntoFormatter;
use charon_lib::llbc_ast::*;
use charon_lib::pretty::Pretty;
use itertools::Itertools;
use std::collections::HashMap;

mod util;
use util::*;

fn translate(code: impl std::fmt::Display) -> anyhow::Result<TranslatedCrate> {
    util::translate_rust_text(code)
}

/// The type declarations written by the user, in order. Every crate also declares the types Rust
/// treats specially -- tuples, starting with `()` -- which these tests aren't about.
fn user_type_decls(crate_data: &TranslatedCrate) -> Vec<&TypeDecl> {
    crate_data
        .type_decls
        .iter()
        .filter(|decl| decl.src.is_normal())
        .collect()
}

/// A general item, with information shared by all items.
struct Item<'c> {
    name_str: String,
    // Not a ref because we do a little hack.
    generics: GenericParams,
    kind: ItemRef<'c>,
}

/// Get all the items for this crate.
fn items_by_name<'c>(crate_data: &'c TranslatedCrate) -> HashMap<String, Item<'c>> {
    crate_data
        .all_items()
        .map(|item| {
            let mut generics = item.generic_params().clone();
            if let ItemRef::TraitDecl(tdecl) = &item {
                // We do a little hack.
                assert!(generics.trait_clauses.is_empty());
                generics.trait_clauses = tdecl.implied_clauses.clone();
            }
            Item {
                name_str: item.item_meta().name.debug_repr(crate_data),
                generics,
                kind: item,
            }
        })
        .map(|item| (item.name_str.clone(), item))
        .collect()
}

#[test]
fn type_decl() -> anyhow::Result<()> {
    let crate_data = translate(
        "
        struct Struct;
        fn main() {}
        ",
    )?;
    let type_decls = user_type_decls(&crate_data);
    assert_eq!(
        type_decls[0].item_meta.name.debug_repr(&crate_data),
        "test_crate::Struct"
    );
    Ok(())
}

#[test]
fn marker_traits() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"//@ charon-arg=--monomorphize
        //@ charon-arg=--start-from=crate::main
        use std::cell::Cell;
        use std::marker::PhantomPinned;

        struct Everything;
        struct NotSendOrSync(*const ());
        struct NotSyncOrFreeze(Cell<u8>);
        struct NotUnpin(PhantomPinned);
        struct NotSized([u8]);

        fn main() {
            let _ = Everything;
            let _ = NotSendOrSync(std::ptr::null());
            let _ = NotSyncOrFreeze(Cell::new(0));
            let _ = NotUnpin(PhantomPinned);
            let _: Option<&NotSized> = None;
        }
        "#,
    )?;
    let fmt = crate_data.into_fmt();
    let marker_traits: HashMap<String, ImplementsMarkerTraits> = user_type_decls(&crate_data)
        .into_iter()
        .map(|decl| {
            let name = decl.item_meta.name.with_ctx(&fmt).to_string();
            (
                name.clone(),
                decl.marker_traits
                    .as_deref()
                    .copied()
                    .unwrap_or_else(|| panic!("missing marker traits for {name}")),
            )
        })
        .collect();

    let all = ImplementsMarkerTraits {
        is_sized: true,
        is_send: true,
        is_sync: true,
        is_freeze: true,
        is_unpin: true,
    };
    assert_eq!(marker_traits["test_crate::Everything"], all);
    assert_eq!(
        marker_traits["test_crate::NotSendOrSync"],
        ImplementsMarkerTraits {
            is_send: false,
            is_sync: false,
            ..all
        }
    );
    assert_eq!(
        marker_traits["test_crate::NotSyncOrFreeze"],
        ImplementsMarkerTraits {
            is_sync: false,
            is_freeze: false,
            ..all
        }
    );
    assert_eq!(
        marker_traits["test_crate::NotUnpin"],
        ImplementsMarkerTraits {
            is_unpin: false,
            ..all
        }
    );
    assert_eq!(
        marker_traits["test_crate::NotSized"],
        ImplementsMarkerTraits {
            is_sized: false,
            ..all
        }
    );
    Ok(())
}

#[test]
fn marker_traits_with_lifetimes() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        use std::cell::Cell;
        use std::marker::PhantomPinned;

        struct WithLifetime<'a>(&'a u8);
        struct WithLifetimeCellRef<'a>(&'a Cell<u8>);
        struct WithLifetimeCell<'a>(&'a u8, Cell<u8>);
        struct WithLifetimePtr<'a>(&'a u8, *const ());
        struct WithLifetimePinned<'a>(&'a u8, PhantomPinned);
        struct WithLifetimeUnsized<'a>(&'a u8, [u8]);
        struct WithTypeParam<T>(T);
        struct WithLifetimeAndType<'a, T>(&'a T);
        "#,
    )?;
    let fmt = crate_data.into_fmt();
    let marker_traits: HashMap<String, Option<ImplementsMarkerTraits>> =
        user_type_decls(&crate_data)
            .into_iter()
            .map(|decl| {
                let name = decl.item_meta.name.with_ctx(&fmt).to_string();
                (name, decl.marker_traits.as_deref().copied())
            })
            .collect();

    let all = ImplementsMarkerTraits {
        is_sized: true,
        is_send: true,
        is_sync: true,
        is_freeze: true,
        is_unpin: true,
    };
    assert_eq!(marker_traits["test_crate::WithLifetime"], Some(all));
    assert_eq!(
        marker_traits["test_crate::WithLifetimeCellRef"],
        Some(ImplementsMarkerTraits {
            is_send: false,
            is_sync: false,
            ..all
        })
    );
    assert_eq!(
        marker_traits["test_crate::WithLifetimeCell"],
        Some(ImplementsMarkerTraits {
            is_sync: false,
            is_freeze: false,
            ..all
        })
    );
    assert_eq!(
        marker_traits["test_crate::WithLifetimePtr"],
        Some(ImplementsMarkerTraits {
            is_send: false,
            is_sync: false,
            ..all
        })
    );
    assert_eq!(
        marker_traits["test_crate::WithLifetimePinned"],
        Some(ImplementsMarkerTraits {
            is_unpin: false,
            ..all
        })
    );
    assert_eq!(
        marker_traits["test_crate::WithLifetimeUnsized"],
        Some(ImplementsMarkerTraits {
            is_sized: false,
            ..all
        })
    );
    assert_eq!(marker_traits["test_crate::WithTypeParam"], None);
    assert_eq!(marker_traits["test_crate::WithLifetimeAndType"], None);
    Ok(())
}

#[test]
fn generic_parameter_variance() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        use std::marker::PhantomData;

        struct Covariant<'a, T>(&'a T);
        struct Invariant<'a, T>(&'a mut T);
        struct Contravariant<'a, T>(PhantomData<fn(&'a T)>);
        trait NoVarianceInformation<'a, T> {}
        fn late_bound(x: &u8, y: &mut &u8) {}
        fn nested<'a>(_: for<'b> fn(&'a u8, &'b u8)) {}
        "#,
    )?;
    let items = items_by_name(&crate_data);

    let variance = |item_name: &str| {
        let generics = &items[item_name].generics;
        (
            generics
                .regions
                .iter()
                .map(|param| param.variance)
                .collect_vec(),
            generics
                .types
                .iter()
                .map(|param| param.variance)
                .collect_vec(),
        )
    };

    assert_eq!(
        variance("test_crate::Covariant"),
        (vec![Variance::Covariant], vec![Variance::Covariant])
    );
    assert_eq!(
        variance("test_crate::Invariant"),
        (vec![Variance::Covariant], vec![Variance::Invariant])
    );
    assert_eq!(
        variance("test_crate::Contravariant"),
        (vec![Variance::Contravariant], vec![Variance::Contravariant])
    );
    assert_eq!(
        variance("test_crate::NoVarianceInformation"),
        (
            vec![Variance::Unknown],
            vec![Variance::Unknown, Variance::Unknown]
        )
    );
    assert_eq!(
        variance("test_crate::late_bound"),
        (
            vec![
                Variance::Covariant,
                Variance::Covariant,
                Variance::Invariant
            ],
            vec![]
        )
    );
    assert_eq!(
        variance("test_crate::nested"),
        (vec![Variance::Contravariant], vec![])
    );
    let nested = items["test_crate::nested"].kind.as_fun().unwrap();
    let TyKind::FnPtr(signature) = nested.signature.inputs[0].kind() else {
        panic!("expected a function pointer")
    };
    assert_eq!(
        signature.regions[RegionId::ZERO].variance,
        Variance::Covariant
    );
    Ok(())
}

#[test]
fn unknown_lifetime_mutability() -> anyhow::Result<()> {
    // The pretty-printer only shows the mutable lifetimes: here we check that we don't confuse
    // "shared" and "unknown". See also `ui/lifetime-mutability.rs`.
    let crate_data = translate(
        r#"
        trait Tr<'a> {}
        trait Proj<'a> { type Out; }
        impl<'a> Proj<'a> for u8 { type Out = &'a u32; }
        struct DynLt<'a, 'b>(Box<dyn Tr<'static> + 'a>, &'b u32);
        struct DynArg<'a, 'b>(Box<dyn Tr<'a> + 'b>);
        struct DynStatic<'a>(Box<dyn Tr<'a>>, &'a u32);
        struct DynMut<'a>(&'a mut (dyn Tr<'a> + 'a));
        struct ProjKnown<'a>(<u8 as Proj<'a>>::Out);
        struct ProjUnknown<'a, 'b, T: Proj<'a>>(T::Out, &'b u32);
        struct Outer<'x, 'y, 'z>(&'x u32, DynLt<'y, 'z>);
        struct Recursive<'a, 'b>(DynLt<'a, 'b>, Option<Box<Recursive<'a, 'b>>>);
        struct Growing<'a, T>(T, &'a u32, Option<Box<Growing<'a, (T, &'a u32)>>>);
        struct Grow1<'a, T>(&'a u32, T, Option<Box<Grow2<'a, (T, u8)>>>, Option<Box<Grow3<'a, (T, u16)>>>);
        struct Grow2<'a, T>(&'a u32, T, Option<Box<Grow1<'a, (T, u32)>>>, Option<Box<Grow3<'a, (T, u64)>>>);
        struct Grow3<'a, T>(&'a u32, T, Option<Box<Grow1<'a, (T, i8)>>>, Option<Box<Grow2<'a, (T, i16)>>>);
        trait Assoc { type Out; type Other; }
        struct Inst<T: Assoc>(T::Out);
        struct InstOther<T: Assoc>(T::Other);
        trait Super<'a>: Assoc<Out = &'a mut u32> {}
        struct ClauseInner<'a, 'b, T: Assoc<Out = &'a mut u32>>(Inst<T>, &'b u32);
        struct ClausePeekable<'a, I: Iterator<Item = &'a mut u32>>(std::iter::Peekable<I>);
        struct ClauseSuper<'a, T: Super<'a>>(Inst<T>, std::marker::PhantomData<&'a ()>);
        struct ClauseShared<'a, T: Assoc<Out = &'a u32>>(Inst<T>);
        struct ClauseDyn<'a, 'b, T: Assoc<Out = Box<dyn Tr<'static> + 'a>>>(Inst<T>, &'b u32);
        struct ClauseOther<'a, 'b, T: Assoc<Out = &'a u32>>(InstOther<T>, &'b u32);
        struct ClauseGrowing<'a, T: Assoc<Out = &'a u32>>(GrowingNoLt<T>);
        struct GrowingNoLt<T>(T, Option<Box<GrowingNoLt<(T, T)>>>);
        "#,
    )?;
    let mutabilities: HashMap<&str, Vec<_>> = user_type_decls(&crate_data)
        .into_iter()
        .filter_map(|ty| {
            let name = ty.item_meta.name.short_str()?;
            let regions = ty.generics.regions.iter();
            Some((name, regions.map(|r| r.mutability).collect()))
        })
        .collect();

    use LifetimeMutability::*;
    assert_eq!(mutabilities["DynLt"], [Unknown, Shared]);
    assert_eq!(mutabilities["DynArg"], [Unknown, Unknown]);
    assert_eq!(mutabilities["DynStatic"], [Shared]);
    assert_eq!(mutabilities["DynMut"], [Mutable]);
    assert_eq!(mutabilities["ProjKnown"], [Shared]);
    assert_eq!(mutabilities["ProjUnknown"], [Unknown, Shared]);
    assert_eq!(mutabilities["Outer"], [Shared, Unknown, Shared]);
    assert_eq!(mutabilities["Recursive"], [Unknown, Shared]);
    assert_eq!(mutabilities["Growing"], [Unknown]);
    assert_eq!(mutabilities["Grow1"], [Unknown]);
    assert_eq!(mutabilities["Grow2"], [Unknown]);
    assert_eq!(mutabilities["Grow3"], [Unknown]);
    assert_eq!(mutabilities["ClauseInner"], [Mutable, Shared]);
    assert_eq!(mutabilities["ClausePeekable"], [Mutable]);
    assert_eq!(mutabilities["ClauseSuper"], [Mutable]);
    assert_eq!(mutabilities["ClauseShared"], [Shared]);
    assert_eq!(mutabilities["ClauseDyn"], [Unknown, Shared]);
    assert_eq!(mutabilities["ClauseOther"], [Unknown, Shared]);
    assert_eq!(mutabilities["ClauseGrowing"], [Unknown]);
    Ok(())
}

#[test]
fn file_name() -> anyhow::Result<()> {
    let crate_data = translate(
        "
        type Foo = Option<()>;
        ",
    )?;
    let type_decls = user_type_decls(&crate_data);
    assert_eq!(
        type_decls[0].item_meta.name.debug_repr(&crate_data),
        "test_crate::Foo"
    );
    assert_eq!(
        type_decls[1].item_meta.name.debug_repr(&crate_data),
        "core::option::Option"
    );
    let file_id = type_decls[1].item_meta.span.data().file_id;
    let file = &crate_data.files[file_id];
    assert_eq!(file.name.to_string(), "/rustc/library/core/src/option.rs");
    Ok(())
}

#[test]
fn spans() -> anyhow::Result<()> {
    let crate_data = translate(
        "//@ charon-args=--reconstruct-fallible-operations
        pub fn sum(s: &[u32]) -> u32 {
            let mut sum = 0;
            let mut i = 0;
            while i < s.len() {
                sum += s[i];
                i += 1;
            }
            sum
        }
        ",
    )?;
    let function = &crate_data.fun_decls[0];
    // Span of the whole function.
    assert_eq!(repr_span(function.item_meta.span), "3:8-11:9");

    let body = &function.body.as_structured().unwrap();
    // Span of the function body
    assert_eq!(repr_span(body.body.span), "4:16-11:9");

    let sum_var = &body.locals.locals[2];
    assert_eq!(sum_var.name.as_deref(), Some("sum"));
    assert_eq!(repr_span(sum_var.span), "4:16-4:23");

    let the_loop = body
        .body
        .statements
        .iter()
        .find(|st| st.kind.is_loop())
        .unwrap();
    assert_eq!(repr_span(the_loop.span), "6:12-9:13");

    Ok(())
}

#[test]
fn macro_spans() -> anyhow::Result<()> {
    let crate_data = translate_rust_file("tests/ui/macro-spans.rs")?;
    let repr = |span: Span| {
        let repr_data = |data: SpanData| {
            let file_name = crate_data.files[data.file_id].name.to_string();
            let file_name = file_name.rsplit('/').next().unwrap().to_owned();
            format!("{file_name}:{}-{}", data.beg, data.end)
        };
        match span.generated_from_span() {
            Some(generated_from) => {
                format!(
                    "{} <- {}",
                    repr_data(span.data()),
                    repr_data(generated_from)
                )
            }
            None => repr_data(span.data()),
        }
    };

    let mut lines = vec![];
    for item in crate_data
        .all_items()
        .filter(|item| item.item_meta().is_local)
    {
        let name = item.item_meta().name.debug_repr(&crate_data);
        lines.push(format!("{name}: {}", repr(item.item_meta().span)));
        let ItemRef::Fun(fun) = item else { continue };
        let mut stmt_spans = vec![];
        let body = fun.body.as_structured().unwrap();
        body.body
            .dyn_visit_in_body(|st: &Statement| stmt_spans.push(st.span));
        match name.as_str() {
            // Show the statements of a function that uses a macro in its body.
            "test_crate::macro_expr" => {
                for span in stmt_spans.into_iter().map(repr).dedup() {
                    lines.push(format!("    {span}"));
                }
            }
            // Desugarings (`for`, `?`) aren't macros: their spans already point to user code.
            "test_crate::desugarings" => {
                assert!(
                    stmt_spans
                        .iter()
                        .all(|span| span.generated_from_span().is_none())
                )
            }
            _ => {}
        }
    }
    let expected = indoc::indoc!(
        "
        test_crate::Derived: macro-spans.rs:30:0-30:24
        test_crate::<impl Clone for ??>: macro-spans.rs:29:9-29:14
        test_crate::local: macro-spans.rs:11:0-11:15 <- macro-spans.rs:6:8-8:9
        test_crate::nested: macro-spans.rs:18:0-18:14 <- macro-spans.rs:6:8-8:9
        test_crate::from_aux: macro-spans.rs:20:0-20:39 <- macro-spans-aux.rs:5:8-7:9
        test_crate::included: macro-spans-included.rs:3:0-5:1
        test_crate::from_included_local: macro-spans-included.rs:14:0-14:38 <- macro-spans-included.rs:9:8-11:9
        test_crate::from_included: macro-spans.rs:23:0-23:32 <- macro-spans-included.rs:9:8-11:9
        test_crate::from_pathmod: macro-spans.rs:27:0-27:39 <- macro-spans-pathmod.rs:9:8-11:9
        test_crate::macro_expr: macro-spans.rs:37:0-39:1
            macro-spans.rs:38:12-38:13
            macro-spans.rs:38:4-38:14 <- macro-spans.rs:34:8-34:12
            macro-spans.rs:38:4-38:14 <- macro-spans.rs:34:11-34:12
            macro-spans.rs:39:1-39:1
        test_crate::desugarings: macro-spans.rs:41:0-47:1
        test_crate::pathmod::in_pathmod: macro-spans-pathmod.rs:3:0-5:1
        test_crate::pathmod::from_pathmod_local: macro-spans-pathmod.rs:15:0-15:36 <- macro-spans-pathmod.rs:9:8-11:9
        test_crate::<impl Clone for ??>::clone: macro-spans.rs:29:9-29:14"
    );
    assert_eq!(lines.join("\n"), expected.trim_start());
    Ok(())
}

#[test]
fn predicate_origins() -> anyhow::Result<()> {
    use PredicateOrigin::*;
    let crate_data = translate(
        "
        fn top_level_function<T: Clone>() where T: Default {}

        #[derive(Clone)]
        struct Struct<T: Clone> where T: Default { x: T }

        type TypeAlias<T: Clone> where T: Default = Struct<T>;

        impl<T: Clone> Struct<T> where T: Default {
            fn inherent_method<U: From<T>>() where T: From<U> {}
        }

        trait Trait<T: Copy>: Clone where T: Default {
            type AssocType: Default;
            fn trait_method<U: From<T>>() where T: From<U>;
        }

        impl<T: Copy> Trait<T> for Struct<T> where T: Default {
            type AssocType = ();
            fn trait_method<U: From<T>>() where T: From<U> {}
        }
        ",
    )?;
    let expected_function_clause_origins: Vec<(&str, Vec<_>)> = vec![
        (
            "test_crate::top_level_function",
            vec![
                (WhereClauseOnFn, "Sized"),
                (WhereClauseOnFn, "Clone"),
                (WhereClauseOnFn, "Default"),
            ],
        ),
        (
            "test_crate::Struct",
            vec![
                (WhereClauseOnType, "Sized"),
                (WhereClauseOnType, "Clone"),
                (WhereClauseOnType, "Default"),
            ],
        ),
        (
            "test_crate::TypeAlias",
            vec![
                (WhereClauseOnType, "Sized"),
                (WhereClauseOnType, "Clone"),
                (WhereClauseOnType, "Default"),
            ],
        ),
        (
            "test_crate::<inherent impl>::inherent_method",
            vec![
                (WhereClauseOnImpl, "Sized"),
                (WhereClauseOnImpl, "Clone"),
                (WhereClauseOnImpl, "Default"),
                (WhereClauseOnFn, "Sized"),
                (WhereClauseOnFn, "From"),
                (WhereClauseOnFn, "From"),
            ],
        ),
        (
            "test_crate::Trait",
            vec![
                (WhereClauseOnTrait, "MetaSized"),
                (WhereClauseOnTrait, "Clone"),
                (WhereClauseOnTrait, "Sized"),
                (WhereClauseOnTrait, "Copy"),
                (WhereClauseOnTrait, "Default"),
                (TraitItem(AssocTypeId::ZERO), "Sized"),
                (TraitItem(AssocTypeId::ZERO), "Default"),
            ],
        ),
        (
            "test_crate::<impl Trait for ??>",
            vec![
                (WhereClauseOnImpl, "Sized"),
                (WhereClauseOnImpl, "Copy"),
                (WhereClauseOnImpl, "Default"),
            ],
        ),
        (
            "test_crate::<impl Trait for ??>::trait_method",
            vec![
                (WhereClauseOnImpl, "Sized"),
                (WhereClauseOnImpl, "Copy"),
                (WhereClauseOnImpl, "Default"),
                (WhereClauseOnFn, "Sized"),
                (WhereClauseOnFn, "From"),
                (WhereClauseOnFn, "From"),
            ],
        ),
    ];
    let items_by_name = items_by_name(&crate_data);
    for (item_name, origins) in expected_function_clause_origins {
        let Some(item) = items_by_name.get(item_name) else {
            let keys = items_by_name
                .keys()
                .sorted()
                .map(|k| format!("- `{k}`"))
                .join("\n");
            panic!("Item `{item_name}` not found. Available items: \n{keys}")
        };
        let clauses = &item.generics.trait_clauses;
        assert_eq!(origins.len(), clauses.len(), "failed for {item_name}");
        for (clause, (expected_origin, expected_trait_name)) in clauses.iter().zip(origins) {
            let trait_decl = &crate_data[clause.trait_.skip_binder.id];
            let trait_name = trait_decl.item_meta.name.short_str().unwrap();
            assert_eq!(trait_name, expected_trait_name, "failed for {item_name}");
            assert_eq!(&clause.origin, &expected_origin, "failed for {item_name}");
        }
    }

    // The trait method declaration is not a standalone item anymore, but its
    // method-level clauses are still stored in the method binder.
    let trait_decl = &items_by_name["test_crate::Trait"]
        .kind
        .as_trait_decl()
        .unwrap();
    let method = &trait_decl.methods[TraitMethodId::ZERO];
    assert_eq!(method.skip_binder.name.0.to_string(), "trait_method");
    let origins = vec![
        (WhereClauseOnFn, "Sized"),
        (WhereClauseOnFn, "From"),
        (WhereClauseOnFn, "From"),
    ];
    let clauses = &method.params.trait_clauses;
    assert_eq!(origins.len(), clauses.len(), "failed for trait_method");
    for (clause, (expected_origin, expected_trait_name)) in clauses.iter().zip(origins) {
        let trait_decl = &crate_data[clause.trait_.skip_binder.id];
        let trait_name = trait_decl.item_meta.name.short_str().unwrap();
        assert_eq!(trait_name, expected_trait_name, "failed for trait_method");
        assert_eq!(&clause.origin, &expected_origin, "failed for trait_method");
    }

    Ok(())
}

#[test]
fn attributes() -> anyhow::Result<()> {
    // Use the `clippy::` prefix because it's ignored by rustc.
    let unknown_attrs = |item_meta: &ItemMeta| {
        item_meta
            .attr_info
            .attributes
            .iter()
            .filter_map(|a| a.as_unknown())
            .map(|a| a.to_string())
            .collect_vec()
    };
    let crate_data = translate(
        r#"
        #![feature(stmt_expr_attributes)]

        #[clippy::foo]
        #[clippy::foo(arg)]
        #[clippy::foo = "arg"]
        struct Struct;

        #[non_exhaustive]
        enum Enum {}

        #[clippy::foo]
        trait Trait {}

        #[clippy::foo]
        impl Trait for Struct {}

        #[clippy::foo]
        const FOO: () = ();

        #[clippy::foo]
        static BAR: () = ();

        #[inline(never)]
        /// This is a doc comment.
        fn main() {
            // Attribute on a closure.
            let _f = #[inline(always)] || 42;
        }
        "#,
    )?;
    let type_decls = user_type_decls(&crate_data);
    assert_eq!(
        unknown_attrs(&type_decls[0].item_meta),
        vec!["clippy::foo", "clippy::foo(arg)", "clippy::foo(\"arg\")"]
    );
    assert!(unknown_attrs(&type_decls[1].item_meta).is_empty());
    assert_eq!(
        unknown_attrs(&crate_data.trait_decls[0].item_meta),
        vec!["clippy::foo"]
    );
    assert_eq!(
        unknown_attrs(&crate_data.trait_impls[0].item_meta),
        vec!["clippy::foo"]
    );
    assert_eq!(
        unknown_attrs(&crate_data.global_decls[0].item_meta),
        vec!["clippy::foo"]
    );
    assert_eq!(
        unknown_attrs(&crate_data.global_decls[1].item_meta),
        vec!["clippy::foo"]
    );
    assert!(unknown_attrs(&crate_data.fun_decls[0].item_meta).is_empty());
    assert_eq!(
        crate_data.fun_decls[0].item_meta.attr_info.inline,
        Some(InlineAttr::Never)
    );
    let attrs = &crate_data.fun_decls[0].item_meta.attr_info.attributes;
    assert!(attrs.contains(&Attribute::DocComment(" This is a doc comment.".to_owned())));
    assert!(attrs.iter().any(|attr| matches!(
        attr,
        Attribute::Builtin(from_rustc::AttributeKind::Inline(
            from_rustc::InlineAttr::Never,
            _
        ))
    )));
    // Check that the `inline` attribute on closures gets picked up.
    let any_inline_always = crate_data
        .fun_decls
        .iter()
        .any(|decl| matches!(decl.item_meta.attr_info.inline, Some(InlineAttr::Always)));
    assert!(any_inline_always);
    Ok(())
}

#[test]
fn visibility() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        pub struct Pub;
        struct Priv;

        mod private {
            pub struct PubInPriv;
        }
        "#,
    )?;
    let type_decls = user_type_decls(&crate_data);
    assert_eq!(
        type_decls[0].item_meta.name.debug_repr(&crate_data),
        "test_crate::Pub"
    );
    assert!(type_decls[0].item_meta.attr_info.public);
    assert_eq!(
        type_decls[1].item_meta.name.debug_repr(&crate_data),
        "test_crate::Priv"
    );
    assert!(!type_decls[1].item_meta.attr_info.public);
    // Note how we think `PubInPriv` is public. It kind of is but there is no path to it; see the
    // `effective_visibility` test for `exported`, which captures that.
    assert_eq!(
        type_decls[2].item_meta.name.debug_repr(&crate_data),
        "test_crate::private::PubInPriv"
    );
    assert!(type_decls[2].item_meta.attr_info.public);
    Ok(())
}

#[test]
fn effective_visibility() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        pub struct Pub {
            pub field: u8,
            priv_field: u8,
        }
        impl Pub {
            pub fn pub_method(&self) {}
            fn priv_method(&self) {}
        }
        struct Priv;

        mod private {
            pub struct PubInPriv;
            pub struct Reexported;
            pub trait Sealed {}
        }
        pub use private::Reexported;

        pub trait SealedTrait: private::Sealed {
            fn method(&self);
        }
        impl private::Sealed for Pub {}
        impl SealedTrait for Pub {
            fn method(&self) {}
        }
        impl SealedTrait for private::PubInPriv {
            fn method(&self) {}
        }
        impl private::Sealed for private::PubInPriv {}
        "#,
    )?;
    let fmt = crate_data.into_fmt();
    let mut exported: HashMap<String, bool> = HashMap::new();
    for item in crate_data.all_items() {
        let meta = item.item_meta();
        let name = meta.name.with_ctx(&fmt).to_string();
        if let ItemRef::Type(decl) = item
            && let TypeDeclKind::Struct(fields) = &decl.kind
        {
            for field in fields {
                exported.insert(format!("{name}::{}", field.name), field.attr_info.exported);
            }
        }
        exported.insert(name, meta.attr_info.exported);
    }
    let expected: HashMap<&str, bool> = HashMap::from([
        ("()", true),
        ("core::marker::MetaSized", true),
        ("test_crate::Priv", false),
        ("test_crate::Pub", true),
        ("test_crate::Pub::field", true),
        ("test_crate::Pub::priv_field", false),
        ("test_crate::SealedTrait", true),
        ("test_crate::impl_SealedTrait_for_Pub", true),
        ("test_crate::impl_SealedTrait_for_Pub::method", true),
        ("test_crate::impl_SealedTrait_for_PubInPriv", false),
        ("test_crate::impl_SealedTrait_for_PubInPriv::method", false),
        ("test_crate::impl_Sealed_for_Pub", false),
        ("test_crate::impl_Sealed_for_PubInPriv", false),
        ("test_crate::private::PubInPriv", false),
        ("test_crate::private::Reexported", true),
        ("test_crate::private::Sealed", false),
        ("test_crate::{Pub}::priv_method", false),
        ("test_crate::{Pub}::pub_method", true),
    ]);
    for (name, expected) in &expected {
        assert_eq!(Some(expected), exported.get(*name));
    }
    Ok(())
}

#[test]
fn discriminants() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        enum Foo {
            Variant1,
            Variant2,
        }
        #[repr(u32)]
        enum Bar {
            Variant1 = 3,
            Variant2 = 42,
        }
        "#,
    )?;
    let type_decls = user_type_decls(&crate_data);
    fn get_enum_discriminants(ty: &TypeDecl) -> Vec<IntegerValue> {
        ty.kind
            .as_enum()
            .unwrap()
            .iter()
            .map(|v| v.discriminant)
            .collect()
    }
    assert_eq!(
        get_enum_discriminants(type_decls[0]),
        vec![
            IntegerValue::Signed(IntTy::Isize, 0),
            IntegerValue::Signed(IntTy::Isize, 1)
        ]
    );
    assert_eq!(
        get_enum_discriminants(type_decls[1]),
        vec![
            IntegerValue::Unsigned(UIntTy::U32, 3),
            IntegerValue::Unsigned(UIntTy::U32, 42)
        ]
    );
    Ok(())
}

#[test]
fn rename_attribute() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        #![feature(register_tool)]
        #![register_tool(charon)]
        #![register_tool(aeneas)]

        #[charon::rename("BoolTest")]
        pub trait BoolTrait {
            #[charon::rename("AsSoCtY")]
            type AssocTy;

            #[charon::rename("konst")]
            const ASSOC_CONST: u32 = 42;

            // Required method
            #[charon::rename("getTest")]
            fn get_bool(&self) -> bool;

            // Provided method
            #[charon::rename("retTest")]
            fn ret_true(&self) -> bool {
                true
            }
        }

        #[charon::rename("BoolImpl")]
        impl BoolTrait for bool {
            type AssocTy = ();

            fn get_bool(&self) -> bool {
                *self
            }
        }

        #[charon::rename("BoolFn")]
        fn test_bool_trait<T>(x: bool) -> bool {
            x.get_bool() && x.ret_true()
        }

        #[charon::rename("TypeTest")]
        type Test = i32;

        #[charon::rename("VariantsTest")]
        #[charon::variants_prefix("Simple")]
        #[charon::variants_suffix("_")]
        enum SimpleEnum {
            #[charon::rename("Variant1")]
            FirstVariant,
            SecondVariant,
            ThirdVariant,
        }

        #[charon::rename("StructTest")]
        struct Foo {
            #[charon::rename("FieldTest")]
            field1: u32,
        }

        #[charon::rename("Const_Test")]
        const C: u32 = 100 + 10 + 1;

        #[aeneas::rename("_TypeAeneas36")]
        type Test2 = u32;
        "#,
    )?;
    let type_decls = user_type_decls(&crate_data);

    assert_eq!(
        crate_data.trait_decls[0]
            .item_meta
            .attr_info
            .rename
            .as_deref(),
        Some("BoolTest")
    );

    assert_eq!(
        crate_data.trait_decls[0].types[0]
            .skip_binder
            .attr_info
            .rename
            .as_deref(),
        Some("AsSoCtY")
    );

    assert_eq!(
        crate_data.trait_decls[0].consts[0]
            .attr_info
            .rename
            .as_deref(),
        Some("konst")
    );

    assert_eq!(
        crate_data.trait_decls[0].methods[0]
            .skip_binder
            .item_meta
            .attr_info
            .rename
            .as_deref(),
        Some("getTest")
    );

    let fun_renames = crate_data
        .fun_decls
        .iter()
        .filter_map(|fun| fun.item_meta.attr_info.rename.as_deref())
        .sorted()
        .collect_vec();
    assert_eq!(fun_renames, ["BoolFn", "Const_Test", "konst", "retTest"]);

    assert_eq!(
        crate_data.trait_impls[0]
            .item_meta
            .attr_info
            .rename
            .as_deref(),
        Some("BoolImpl")
    );

    assert_eq!(
        type_decls[0].item_meta.attr_info.rename.as_deref(),
        Some("TypeTest")
    );

    assert_eq!(
        type_decls[1].item_meta.attr_info.rename.as_deref(),
        Some("VariantsTest")
    );

    assert_eq!(
        type_decls[1].kind.as_enum().unwrap()[0].renamed_name(),
        "Variant1"
    );
    assert_eq!(
        type_decls[1].kind.as_enum().unwrap()[1].renamed_name(),
        "SimpleSecondVariant_"
    );

    assert_eq!(
        type_decls[2].item_meta.attr_info.rename.as_deref(),
        Some("StructTest")
    );

    assert_eq!(
        crate_data.global_decls[0]
            .item_meta
            .attr_info
            .rename
            .as_deref(),
        Some("Const_Test")
    );

    assert_eq!(
        type_decls[3].item_meta.attr_info.rename.as_deref(),
        Some("_TypeAeneas36")
    );

    assert_eq!(
        type_decls[2].kind.as_struct().unwrap()[0]
            .attr_info
            .rename
            .as_deref(),
        Some("FieldTest")
    );
    Ok(())
}

#[test]
fn declaration_groups() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        fn foo() {}
        trait Foo {
            const FOO: usize = 42;
        }
        impl Foo for () {}
        "#,
    )?;

    // There are 2 function items: `foo`, and the initializer of `Trait::FOO`.
    assert_eq!(crate_data.fun_decls.iter().count(), 2);
    let initializer = crate_data
        .fun_decls
        .iter()
        .find_map(|fun| match &fun.src {
            FunSource::GlobalInitializer(global) => Some(global),
            _ => None,
        })
        .unwrap();
    let global = &crate_data.global_decls[initializer.id];
    assert_eq!(
        initializer.generics.as_ref(),
        &global.generics.identity_args()
    );
    assert!(matches!(global.src, GlobalSource::TraitDefault { .. }));

    let decl_groups = crate_data.ordered_decls.unwrap();
    // The reachable groups are MetaSized, (), foo, Foo, FOO's initializer, FOO, and impl Foo for ().
    assert_eq!(decl_groups.len(), 7);

    Ok(())
}

#[test]
fn impl_const_initializer_declaration_groups() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        pub trait Bits {
            const WIDTH: u32;
            const SHIFT: u32 = Self::WIDTH - 1;
            const MASK: u64;
        }
        impl Bits for u8 {
            const WIDTH: u32 = 8;
            const MASK: u64 = 1 << Self::SHIFT;
        }
        impl<const N: usize> Bits for [u8; N] {
            const WIDTH: u32 = N as u32;
            const MASK: u64 = 1 << Self::SHIFT;
        }
        pub fn mask() -> u64 { <u8 as Bits>::MASK }
        pub fn generic_mask<const N: usize>() -> u64 { <[u8; N] as Bits>::MASK }
        "#,
    )?;
    let groups = crate_data.ordered_decls.as_ref().unwrap();
    assert!(
        groups
            .iter()
            .all(|group| !matches!(group, DeclarationGroup::Mixed(_))),
        "associated consts must not form a mixed recursive group with their impl"
    );

    let position = |id: ItemId| {
        groups
            .iter()
            .position(|group| group.get_ids().contains(&id))
            .unwrap()
    };
    let mut checked_impls = std::collections::HashSet::new();
    let mut checked_masks = std::collections::HashSet::new();
    for initializer in crate_data.fun_decls.iter() {
        let FunSource::GlobalInitializer(global_ref) = &initializer.src else {
            continue;
        };
        let global = &crate_data.global_decls[global_ref.id];
        let GlobalSource::TraitImpl { impl_ref, .. } = &global.src else {
            continue;
        };
        // An impl uses its const, and the const uses its initializer. The reference to
        // Self in the initializer must not turn these dependencies into a cycle.
        assert!(position(initializer.def_id.into()) < position(global.def_id.into()));
        assert!(position(global.def_id.into()) < position(impl_ref.id.into()));
        checked_impls.insert(impl_ref.id);
        if global.item_meta.name.short_str() == Some("MASK") {
            checked_masks.insert(impl_ref.id);
        }
    }
    assert_eq!(
        checked_impls.len(),
        2,
        "both concrete and generic impls must be exercised"
    );
    assert_eq!(
        checked_masks, checked_impls,
        "both impls must retain their MASK initializer"
    );
    Ok(())
}

#[test]
fn adt_constructor_source() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        struct TupleStruct(u32);
        enum Enum {
            Variant(u32),
        }

        fn constructor_refs() {
            let _: fn(u32) -> TupleStruct = TupleStruct;
            let _: fn(u32) -> Enum = Enum::Variant;
        }
        "#,
    )?;

    let constructor_names = crate_data
        .fun_decls
        .iter()
        .filter(|fun| matches!(fun.src, FunSource::AdtConstructor))
        .map(|fun| fun.item_meta.name.debug_repr(&crate_data))
        .collect_vec();
    assert_eq!(
        constructor_names,
        ["test_crate::TupleStruct", "test_crate::Enum::Variant"]
    );

    Ok(())
}

#[test]
fn source_text() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        fn foo() {
            panic!()
        }
        mod bar {
            fn baz( x : usize )  ->() { 
            let _ = x;
                } fn quux () {}
        }
        struct Foo { x: usize }
        trait Trait {
            fn method() {}
        }
        impl Trait for () {}
        "#,
    )?;

    let sources = crate_data
        .all_items()
        .filter_map(|i| i.item_meta().source_text.as_ref())
        .collect_vec();
    assert_eq!(sources[0], "struct Foo { x: usize }");
    assert_eq!(
        sources[1],
        "trait Trait {\n            fn method() {}\n        }"
    );
    assert_eq!(sources[2], "impl Trait for () {}");
    assert_eq!(sources[3], "fn foo() {\n            panic!()\n        }");
    assert_eq!(
        sources[4],
        "fn baz( x : usize )  ->() { \n            let _ = x;\n                }"
    );
    assert_eq!(sources[5], "fn quux () {}");
    Ok(())
}

#[test]
fn known_trait_method_call() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        #[derive(Default)]
        struct Struct;
        fn use_default() -> Struct {
            Struct::default()
        }
        "#,
    )?;
    let function = &crate_data.fun_decls[0];
    assert_eq!(
        function.item_meta.name.debug_repr(&crate_data),
        "test_crate::use_default"
    );
    let body = &function.body.as_structured().unwrap().body;
    let call = body
        .statements
        .iter()
        .find_map(|stmt| match &stmt.kind {
            StatementKind::Call { call, .. } => Some(call),
            _ => None,
        })
        .unwrap();
    let FnOperand::Regular(fn_ptr) = &call.func else {
        panic!()
    };
    // Assert that this call referes to the method directly, without using a trait ref.
    let FnPtrKind::Fun(id) = fn_ptr.kind.as_ref() else {
        panic!()
    };
    // This is the function that gets called.
    let function = &crate_data.fun_decls[*id];
    assert_eq!(
        function.item_meta.name.debug_repr(&crate_data),
        "test_crate::<impl Default for ??>::default"
    );
    let FunSource::TraitImpl { .. } = &function.src else {
        panic!()
    };
    Ok(())
}

#[test]
fn target_dispatch_source() -> anyhow::Result<()> {
    let crate_data = translate(
        "//@ charon-args=--targets=x86_64-apple-darwin,i686-unknown-linux-gnu
        #[cfg(target_pointer_width = \"64\")]
        pub fn platform_val() -> u32 { 64 }

        #[cfg(target_pointer_width = \"32\")]
        pub fn platform_val() -> u32 { 32 }
        ",
    )?;

    // Find the dispatcher (the facade with a TargetDispatch body).
    let real_dispatcher = crate_data
        .fun_decls
        .iter()
        .find(|f| matches!(f.body, Body::TargetDispatch(_)))
        .expect("should have a TargetDispatch facade");
    let Body::TargetDispatch(dispatch_map) = &real_dispatcher.body else {
        unreachable!()
    };

    // Each target in the dispatch map should point to a function with
    // `FunSource::TargetDependent` whose `dispatcher` points back to the facade.
    for (_target, fun_ref) in dispatch_map {
        let target_fun = &crate_data.fun_decls[fun_ref.id];
        let FunSource::TargetDependent { dispatcher } = &target_fun.src else {
            panic!("expected TargetDependent source, got {:?}", target_fun.src)
        };
        assert_eq!(dispatcher.id, real_dispatcher.def_id);
    }
    Ok(())
}

#[test]
fn issue_1184_target_dispatch_unbound_item_generics() -> anyhow::Result<()> {
    let crate_data = translate(
        "//@ charon-args=--preset=aeneas --targets=x86_64-unknown-linux-gnu,i686-unknown-linux-gnu
        pub struct Foo<T>(core::marker::PhantomData<T>);

        impl<T> Foo<T> {
            pub fn bar() -> usize {
                #[cfg(target_pointer_width = \"64\")]
                { 64 }
                #[cfg(target_pointer_width = \"32\")]
                { 32 }
            }
        }
        ",
    )?;

    let real_dispatcher = crate_data
        .fun_decls
        .iter()
        .find(|f| matches!(f.body, Body::TargetDispatch(_)))
        .expect("should have a TargetDispatch facade");
    let Body::TargetDispatch(dispatch_map) = &real_dispatcher.body else {
        unreachable!()
    };

    fn assert_single_free_type_arg(generics: &GenericArgs) {
        let ty = generics
            .types
            .iter()
            .exactly_one()
            .expect("expected one type argument");
        assert!(matches!(ty.kind(), TyKind::TypeVar(DeBruijnVar::Free(_))));
    }

    for (_target, fun_ref) in dispatch_map {
        assert_single_free_type_arg(fun_ref.generics.as_ref());
        let target_fun = &crate_data.fun_decls[fun_ref.id];
        let FunSource::TargetDependent { dispatcher } = &target_fun.src else {
            panic!("expected TargetDependent source, got {:?}", target_fun.src)
        };
        assert_single_free_type_arg(dispatcher.generics.as_ref());
    }
    Ok(())
}

#[test]
fn target_info_cfg_values() -> anyhow::Result<()> {
    let crate_data =
        translate("//@ charon-args=--targets=i686-unknown-linux-gnu,x86_64-pc-windows-msvc")?;

    let linux = &crate_data.target_information["i686-unknown-linux-gnu"];
    // The arch is the `cfg(target_arch)` value, not the first component of the triple.
    assert_eq!(linux.arch, from_rustc::Arch::X86);
    assert_eq!(linux.vendor, "unknown");
    assert_eq!(linux.os, from_rustc::Os::Linux);
    assert_eq!(linux.env, from_rustc::Env::Gnu);
    assert_eq!(linux.cfg_abi, from_rustc::CfgAbi::Unspecified);
    assert_eq!(linux.families, ["unix"]);
    assert_eq!(linux.binary_format, from_rustc::BinaryFormat::Elf);

    let windows = &crate_data.target_information["x86_64-pc-windows-msvc"];
    assert_eq!(windows.arch, from_rustc::Arch::X86_64);
    assert_eq!(windows.vendor, "pc");
    assert_eq!(windows.os, from_rustc::Os::Windows);
    assert_eq!(windows.env, from_rustc::Env::Msvc);
    assert_eq!(windows.cfg_abi, from_rustc::CfgAbi::Unspecified);
    assert_eq!(windows.families, ["windows"]);
    assert_eq!(windows.binary_format, from_rustc::BinaryFormat::Coff);
    Ok(())
}

#[test]
fn target_info_panic_strategy() -> anyhow::Result<()> {
    // Without `-Cpanic`, each target uses its own default strategy.
    let crate_data = translate(
        "//@ charon-args=--targets=i686-unknown-linux-gnu,riscv64gc-unknown-none-elf
        #![no_std]",
    )?;
    let linux = &crate_data.target_information["i686-unknown-linux-gnu"];
    assert_eq!(linux.panic_strategy, from_rustc::PanicStrategy::Unwind);
    let riscv = &crate_data.target_information["riscv64gc-unknown-none-elf"];
    assert_eq!(riscv.panic_strategy, from_rustc::PanicStrategy::Abort);

    // `-Cpanic` overrides the target default.
    let crate_data = translate("//@ rustc-args=-Cpanic=abort")?;
    let target = crate_data
        .target_information
        .values()
        .exactly_one()
        .unwrap();
    assert_eq!(target.panic_strategy, from_rustc::PanicStrategy::Abort);
    let crate_data = translate("//@ rustc-args=-Zunstable-options -Cpanic=immediate-abort")?;
    let target = crate_data
        .target_information
        .values()
        .exactly_one()
        .unwrap();
    assert_eq!(
        target.panic_strategy,
        from_rustc::PanicStrategy::ImmediateAbort
    );
    Ok(())
}

#[test]
fn multiple_deserialize() -> anyhow::Result<()> {
    // Test that deserializing deduplicated values from two different invocations of Charon works
    // correctly. This is non-obvious because `HashConsId`s will overlap between two invocations,
    // yet the deserialization side-table is not reset between deserializations. It's however ok
    // because the second deserialization simply overrides the `HashConsId -> HashCons<T>` mapping
    // from the first one. This all breaks down if someone tries to deserialize a sub-value of the
    // whole crate of course.
    let krate1 = translate(
        "
        fn foo(_: bool) {}
        fn bar(_: bool) {}
        ",
    )?;
    let krate2 = translate(
        "
        fn foo(_: u32) {}
        fn bar(_: u32) {}
        ",
    )?;
    let ty1_1 = krate1.fun_decls[0].signature.inputs[0].clone();
    let ty1_2 = krate1.fun_decls[1].signature.inputs[0].clone();
    let ty2_1 = krate2.fun_decls[0].signature.inputs[0].clone();
    let ty2_2 = krate2.fun_decls[1].signature.inputs[0].clone();
    assert_eq!(ty1_1.kind().as_scalar(), Some(&ScalarTy::Bool));
    assert_eq!(ty1_2, ty1_1);
    assert_eq!(
        ty2_1.kind().as_scalar(),
        Some(&ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U32)))
    );
    assert_eq!(ty2_2, ty2_1);
    Ok(())
}

#[test]
fn reuses_default_only_for_default_copies() -> anyhow::Result<()> {
    let crate_data = translate(
        r#"
        pub trait Shape {
            const ID: u32;
            fn sides(&self) -> u32;
            fn describe(&self) -> u32 { self.sides() + 100 }
        }
        pub struct Square;
        impl Shape for Square {
            const ID: u32 = 1;
            fn sides(&self) -> u32 { 4 }
        }
        pub struct Triangle;
        impl Shape for Triangle {
            const ID: u32 = 2;
            fn sides(&self) -> u32 { 3 }
            fn describe(&self) -> u32 { 7 }
        }
        pub fn use_them() -> u32 {
            Square::ID + Square.sides() + Square.describe()
                + Triangle::ID + Triangle.sides() + Triangle.describe()
        }
        "#,
    )?;
    let mut seen = 0;
    for f in crate_data.fun_decls.iter() {
        if f.item_meta.is_local
            && let FunSource::TraitImpl { reuses_default, .. } = &f.src
        {
            // We don't pass `--duplicate-defaulted-methods`, so no copy of `describe` is
            // generated for `Square`.
            assert!(
                !reuses_default,
                "{} is written in its impl but is labelled `reuses_default`",
                f.item_meta.name.debug_repr(&crate_data)
            );
            seen += 1;
        }
    }
    for g in crate_data.global_decls.iter() {
        if g.item_meta.is_local
            && let GlobalSource::TraitImpl { reuses_default, .. } = &g.src
        {
            assert!(
                !reuses_default,
                "{} is written in its impl but is labelled `reuses_default`",
                g.item_meta.name.debug_repr(&crate_data)
            );
            seen += 1;
        }
    }
    assert_eq!(seen, 5, "3 impl methods and 2 impl consts");
    Ok(())
}
