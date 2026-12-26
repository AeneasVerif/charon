//@ known-failure
//@ charon-args=--mir elaborated
async fn foo() {
    let _c = || ();
}

fn closure_in_async_in_closure() {
    let _ = |x: &u8| {
        let _fut = async {
            let _c = || *x;
        };
    };
}
