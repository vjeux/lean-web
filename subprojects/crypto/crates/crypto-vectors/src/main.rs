#![forbid(unsafe_code)]
//! The published test vectors of cryptography, as cases for the Lean runner (spec 063 FR6).
//!
//! `cavp` has NIST's response files, `acvp` its newer files, `wycheproof` Project Wycheproof's and `x509` paths of certificates. `examples` has those of the texts themselves, whose answers OpenSSL gives
//! (spec 006 FR17), and `held` what the library's own tests say that take too long for Lean's interpreter.

mod acvp;
mod ascii_der;
mod cavp;
mod cms;
mod diagnostic;
mod evp;
mod examples;
mod files;
mod held;
mod hpke;
mod jose;
mod json;
mod judge;
mod landing;
mod limbo;
mod modules;
mod ocsp;
mod pkcs12;
mod pkits;
mod printed;
mod quotations;
mod response;
mod worked;
mod wycheproof;
mod x509;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::examples::main(
        &[
            &acvp::Acvp,
            &cavp::Cavp,
            &evp::Evp,
            &examples::Examples,
            &held::Held,
            &modules::Modules,
            &printed::Printed,
            &quotations::Quotations,
            &wycheproof::Wycheproof,
            &x509::X509,
        ],
        &|node| Ok(Box::new(examples::OpenSsl::of(node)?)),
    )
}
