//! What the programs of `tests/programs` use of `core`: so little of it that a landing needn't wait for the real one, which the suite `rust/library` runs.
#![no_core]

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
}
pub mod marker {
    pub trait Sized {}
    pub trait Copy: super::clone::Clone {}
    #[rustc_builtin_macro]
    pub macro Copy($item:item) {}
}
pub mod ops {
    pub trait Fn<Args> {}
}
pub mod option {
    pub enum Option<T> {
        None,
        Some(T),
    }
}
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
pub mod prelude {
    pub mod v1 {
        pub use crate::clone::Clone;
        pub use crate::cmp::PartialEq;
        pub use crate::default::Default;
        pub use crate::marker::{Copy, Sized};
        pub use crate::ops::Fn;
        pub use crate::option::Option::{self, None, Some};
        pub use crate::{cfg, cfg_select, stringify};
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
