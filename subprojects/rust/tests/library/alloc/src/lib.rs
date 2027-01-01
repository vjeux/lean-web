//! What the programs of `tests/programs` use of `alloc`.
#![no_std]

pub mod boxed {
    pub struct Box<T: ?Sized>(*const T);
}
pub mod fmt {
    pub fn format(text: core::fmt::Arguments<'_>) -> super::string::String {
        loop {}
    }
}
pub mod string {
    pub struct String(());
}
pub mod vec {
    pub struct Vec<T>(T);
    pub fn of<T, const N: usize>(items: [T; N]) -> Vec<T> {
        loop {}
    }
}
#[macro_export]
macro_rules! format {
    ($($t:tt)*) => {
        $crate::fmt::format(::core::format_args!($($t)*))
    };
}
#[macro_export]
macro_rules! vec {
    ($($x:expr),* $(,)?) => {
        $crate::vec::of([$($x),*])
    };
}
