//! What the programs of `tests/programs` use of `core`: so little of it that a landing needn't wait for the real one, which the suite `rust/library` runs.
#![no_core]

#[prelude_import]
use prelude::rust_2024::*;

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
    pub enum Ordering {
        Less = -1,
        Equal = 0,
        Greater = 1,
    }
    pub trait PartialOrd<Rhs: ?Sized = Self>: PartialEq<Rhs> {
        fn partial_cmp(&self, other: &Rhs) -> super::option::Option<Ordering>;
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
        pub const fn new(template: &'a [u8], args: &'a [rt::Argument<'a>]) -> Self {
            loop {}
        }
        pub const fn from_str(text: &'static str) -> Self {
            loop {}
        }
    }
    pub mod rt {
        pub struct Argument<'a>(&'a ());
        impl Argument<'_> {
            pub const fn new_display<T>(x: &T) -> Argument<'_> {
                loop {}
            }
            pub const fn new_debug<T>(x: &T) -> Argument<'_> {
                loop {}
            }
            pub const fn new_lower_hex<T>(x: &T) -> Argument<'_> {
                loop {}
            }
            pub const fn new_upper_hex<T>(x: &T) -> Argument<'_> {
                loop {}
            }
            pub const fn new_octal<T>(x: &T) -> Argument<'_> {
                loop {}
            }
            pub const fn new_binary<T>(x: &T) -> Argument<'_> {
                loop {}
            }
            pub const fn new_pointer<T>(x: &T) -> Argument<'_> {
                loop {}
            }
            pub const fn new_lower_exp<T>(x: &T) -> Argument<'_> {
                loop {}
            }
            pub const fn new_upper_exp<T>(x: &T) -> Argument<'_> {
                loop {}
            }
            pub const fn from_usize(x: &usize) -> Argument<'_> {
                loop {}
            }
        }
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
    pub const trait Add<Rhs = Self> {
        type Output;
        fn add(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait AddAssign<Rhs = Self> {
        fn add_assign(&mut self, rhs: Rhs);
    }
    pub const trait Sub<Rhs = Self> {
        type Output;
        fn sub(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait SubAssign<Rhs = Self> {
        fn sub_assign(&mut self, rhs: Rhs);
    }
    pub const trait Mul<Rhs = Self> {
        type Output;
        fn mul(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait MulAssign<Rhs = Self> {
        fn mul_assign(&mut self, rhs: Rhs);
    }
    pub const trait Div<Rhs = Self> {
        type Output;
        fn div(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait DivAssign<Rhs = Self> {
        fn div_assign(&mut self, rhs: Rhs);
    }
    pub const trait Rem<Rhs = Self> {
        type Output;
        fn rem(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait RemAssign<Rhs = Self> {
        fn rem_assign(&mut self, rhs: Rhs);
    }
    pub const trait BitAnd<Rhs = Self> {
        type Output;
        fn bitand(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait BitAndAssign<Rhs = Self> {
        fn bitand_assign(&mut self, rhs: Rhs);
    }
    pub const trait BitOr<Rhs = Self> {
        type Output;
        fn bitor(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait BitOrAssign<Rhs = Self> {
        fn bitor_assign(&mut self, rhs: Rhs);
    }
    pub const trait BitXor<Rhs = Self> {
        type Output;
        fn bitxor(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait BitXorAssign<Rhs = Self> {
        fn bitxor_assign(&mut self, rhs: Rhs);
    }
    pub const trait Shl<Rhs = Self> {
        type Output;
        fn shl(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait ShlAssign<Rhs = Self> {
        fn shl_assign(&mut self, rhs: Rhs);
    }
    pub const trait Shr<Rhs = Self> {
        type Output;
        fn shr(self, rhs: Rhs) -> Self::Output;
    }
    pub const trait ShrAssign<Rhs = Self> {
        fn shr_assign(&mut self, rhs: Rhs);
    }
    pub const trait Not {
        type Output;
        fn not(self) -> Self::Output;
    }
    pub const trait Neg {
        type Output;
        fn neg(self) -> Self::Output;
    }
    pub const trait Deref {
        type Target: ?Sized;
        fn deref(&self) -> &Self::Target;
    }
    pub const trait DerefMut: Deref {
        fn deref_mut(&mut self) -> &mut Self::Target;
    }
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
    pub const fn panic_default_msg() -> ! {
        loop {}
    }
    pub const fn panic(text: &'static str) -> ! {
        loop {}
    }
    pub const fn panic_fmt(text: super::fmt::Arguments<'_>) -> ! {
        loop {}
    }
}
pub mod panic {
    pub struct PanicInfo<'a>(&'a ());
    pub macro panic_2015 {
        () => { $crate::panicking::panic_default_msg() },
        ($($t:tt)*) => { $crate::panicking::panic_fmt($crate::format_args!($($t)*)) },
    }
    pub macro panic_2021 {
        () => { $crate::panicking::panic_default_msg() },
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
        pub use crate::cmp::{PartialEq, PartialOrd};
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
