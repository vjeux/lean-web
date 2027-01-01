#![forbid(unsafe_code)]
//! Unicode's locale data as one file that a run of Lean reads (spec 017 FR3): what `cldr data` writes, and the suite `locales` for itself; ISO 4217's list of currencies, which two engines take in place of them; and the locales that ICU takes
//! from them, and every engine with it.

pub mod currencies;
pub mod data;
mod dtd;
pub mod icu;
pub mod icu_codes;
mod xml;
