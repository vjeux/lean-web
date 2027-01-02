//! What the programs of `tests/programs` use of `core`: so little of it that a landing needn't wait for the real one, which the suite `rust/library` runs.
#![no_core]

pub mod alloc {
    pub struct Layout(());
    pub unsafe trait GlobalAlloc {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8;
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout);
    }
}
pub mod arch {
    #[rustc_builtin_macro]
    pub macro asm($($t:tt)*) {}
    #[rustc_builtin_macro]
    pub macro naked_asm($($t:tt)*) {}
}
pub mod clone {
    pub trait Clone: Sized {
        fn clone(&self) -> Self;
    }
    #[rustc_builtin_macro]
    pub macro Clone($item:item) {}
}
pub mod cmp {
    pub trait PartialEq<Rhs: ?Sized = Self> {
        fn eq(&self, other: &Rhs) -> bool;
    }
    #[rustc_builtin_macro]
    pub macro PartialEq($item:item) {}
}
pub mod default {
    pub trait Default: Sized {
        fn default() -> Self;
    }
    #[rustc_builtin_macro]
    pub macro Default($item:item) {}
}
pub mod fmt {
    pub struct Error;
    pub trait Debug {}
    pub struct Arguments<'a>(&'a ());
    impl<'a> Arguments<'a> {
        pub fn new(template: &'a [u8], args: &'a [rt::Argument<'a>]) -> Self {
            loop {}
        }
        pub fn from_str(text: &'static str) -> Self {
            loop {}
        }
    }
    pub mod rt {
        pub struct Argument<'a>(&'a ());
    }
}
pub mod iter {
    pub trait Iterator {
        type Item;
        fn next(&mut self) -> super::option::Option<Self::Item>;
    }
    pub trait IntoIterator {
        type Item;
        type IntoIter: Iterator<Item = Self::Item>;
        fn into_iter(self) -> Self::IntoIter;
    }
}
pub mod mem {
    pub const fn size_of<T>() -> usize {
        loop {}
    }
    pub const fn align_of<T>() -> usize {
        loop {}
    }
    pub use super::intrinsics::transmute;
}
pub mod intrinsics {
    #[rustc_intrinsic]
    pub const unsafe fn transmute<Src, Dst>(src: Src) -> Dst;
}
pub mod num {
    impl f64 {
        pub const fn from_bits(v: u64) -> Self {
            loop {}
        }
    }
    impl u8 {
        pub const MAX: Self = 0xff;
    }
}
pub mod marker {
    pub trait Sized {}
    pub auto trait Send {}
    pub auto trait Sync {}
    pub trait Copy: super::clone::Clone {}
    pub trait StructuralPartialEq {}
    #[rustc_builtin_macro]
    pub macro Copy($item:item) {}
}
pub mod ops {
    pub trait Fn<Args> {}
    pub enum ControlFlow<B, C = ()> {
        Continue(C),
        Break(B),
    }
    pub trait FromResidual<R> {
        fn from_residual(residual: R) -> Self;
    }
    pub trait Try: FromResidual<Self::Residual> {
        type Output;
        type Residual;
        fn from_output(output: Self::Output) -> Self;
        fn branch(self) -> ControlFlow<Self::Residual, Self::Output>;
    }
    pub struct RangeFull;
    pub struct Range<T> {
        pub start: T,
        pub end: T,
    }
    pub struct RangeFrom<T> {
        pub start: T,
    }
    pub struct RangeTo<T> {
        pub end: T,
    }
    pub struct RangeToInclusive<T> {
        pub end: T,
    }
    pub struct RangeInclusive<T> {
        start: T,
        end: T,
    }
    impl<T> RangeInclusive<T> {
        pub const fn new(start: T, end: T) -> Self {
            Self { start, end }
        }
    }
}
pub mod option {
    pub enum Option<T> {
        None,
        Some(T),
    }
}
pub mod panicking {
    pub fn panic(text: &'static str) -> ! {
        loop {}
    }
    pub fn panic_fmt(text: super::fmt::Arguments<'_>) -> ! {
        loop {}
    }
}
pub mod panic {
    pub struct PanicInfo<'a>(&'a ());
    pub macro panic_2015 {
        ($($t:tt)*) => { $crate::panicking::panic_fmt($crate::format_args!($($t)*)) },
    }
    pub macro panic_2021 {
        ($($t:tt)*) => { $crate::panicking::panic_fmt($crate::format_args!($($t)*)) },
    }
}
pub mod result {
    pub enum Result<T, E> {
        Ok(T),
        Err(E),
    }
}
pub mod macros {
    pub mod builtin {
        #[rustc_builtin_macro]
        pub macro derive($item:item) {}
        #[rustc_builtin_macro]
        pub macro test($item:item) {}
        #[rustc_builtin_macro]
        pub macro global_allocator($item:item) {}
    }
}
pub use crate::macros::builtin::derive;
#[rustc_builtin_macro]
pub macro cfg_select($($tt:tt)*) {}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! stringify {
    ($($t:tt)*) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! cfg {
    ($($cfg:tt)*) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! assert {
    ($($t:tt)*) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! column {
    ($($t:tt)*) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! compile_error {
    ($($t:tt)*) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! concat {
    ($($t:tt)*) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! file {
    ($($t:tt)*) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! format_args {
    ($($t:tt)*) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! include {
    ($file:expr $(,)?) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! include_bytes {
    ($file:expr $(,)?) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! include_str {
    ($file:expr $(,)?) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! line {
    ($($t:tt)*) => {};
}
#[rustc_builtin_macro]
#[macro_export]
macro_rules! module_path {
    ($($t:tt)*) => {};
}
#[rustc_builtin_macro(core_panic)]
#[macro_export]
macro_rules! panic {
    ($($t:tt)*) => {};
}
pub mod prelude {
    pub mod v1 {
        pub use crate::clone::Clone;
        pub use crate::cmp::PartialEq;
        pub use crate::default::Default;
        pub use crate::iter::{IntoIterator, Iterator};
        pub use crate::macros::builtin::{derive, global_allocator, test};
        pub use crate::marker::{Copy, Send, Sized, Sync};
        pub use crate::ops::Fn;
        pub use crate::option::Option::{self, None, Some};
        pub use crate::result::Result::{self, Err, Ok};
        pub use crate::{
            assert, cfg, cfg_select, column, compile_error, concat, file, format_args, include, include_bytes, include_str, line, module_path,
            stringify,
        };
    }
    pub mod rust_2015 {
        pub use super::v1::*;
    }
    pub mod rust_2018 {
        pub use super::v1::*;
    }
    pub mod rust_2021 {
        pub use super::v1::*;
    }
    pub mod rust_2024 {
        pub use super::v1::*;
    }
}
