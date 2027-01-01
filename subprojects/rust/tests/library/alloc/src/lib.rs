//! What the programs of `tests/programs` use of `alloc`.
#![no_std]

pub mod vec {
    pub struct Vec<T>(T);
}
#[macro_export]
macro_rules! vec {
    () => {};
}
