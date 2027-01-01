#![forbid(unsafe_code)]
//! Unicode's locale data as one file that a run of Lean reads (spec 017 FR3): what `cldr data` writes, and the suite `locales` for itself; and ISO 4217's list of currencies, which two engines take in place of them.

pub mod currencies;
pub mod data;
mod dtd;
mod xml;
