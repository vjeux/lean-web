//! What the programs of `tests/programs` use of `std`.
#![no_std]

extern crate alloc as alloc_crate;

pub use alloc_crate::vec;
pub use core::{cfg, cfg_select, clone, cmp, default, fmt, marker, ops, option, stringify};
#[macro_export]
macro_rules! thread_local {
    () => {};
}
pub mod prelude {
    pub mod v1 {
        pub use crate::vec::Vec;
        pub use core::prelude::v1::*;
        pub use crate::{thread_local, vec};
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
