//! What the programs of `tests/programs` use of `std`.
#![no_std]

extern crate alloc as alloc_crate;

pub use alloc_crate::{boxed, format, string, vec};
pub use core::{
    alloc, assert, cfg, cfg_select, clone, cmp, column, compile_error, concat, default, derive, file, fmt,
    format_args, include, include_bytes, include_str, iter, line, marker, mem, module_path, ops, option, panic, result, stringify,
};
pub mod io {
    pub fn print(text: core::fmt::Arguments<'_>) {}
}
#[macro_export]
macro_rules! println {
    ($($t:tt)*) => {
        $crate::io::print($crate::format_args!($($t)*))
    };
}
#[macro_export]
macro_rules! thread_local {
    () => {};
}
pub mod prelude {
    pub mod v1 {
        pub use crate::boxed::Box;
        pub use crate::string::String;
        pub use crate::vec::Vec;
        pub use crate::{format, println, thread_local, vec};
        pub use core::prelude::v1::*;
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
