//@ known-failure

// Dropping a future requires nontrivial glue, even though coroutine types are unsupported.
async fn future() {}

pub fn drop_future() {
    let _future = future();
}
