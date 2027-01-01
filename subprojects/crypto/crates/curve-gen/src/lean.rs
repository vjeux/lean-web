//! The curves as Lean.

use std::fmt::Write as _;

use anyhow::{Context as _, Result};

use crate::openssl::Named;
use crate::texts::{Curve, Shape, Text};
use crate::values::Number;

/// A module for each text, and one for OpenSSL's list.
pub fn files(texts: &[Text], named: &[Named]) -> Result<Vec<(String, String)>> {
    let mut files = Vec::new();
    for text in texts {
        files.push((format!("{}.lean", text.module), of_text(text)?));
    }
    files.push(("OpenSsl.lean".to_string(), of_openssl(named)));
    Ok(files)
}

fn head(module: &str, title: &str, from: &str) -> String {
    format!(
        "import Crypto.Curve.Printed\n\n/-!\n# {title}\n\nWritten by `curve-gen` from {from}. Not a file to change.\n-/\n\nnamespace Crypto.Ec.{module}\n\n"
    )
}

/// The name of a curve in Lean.
fn name(own: &str) -> String {
    let own: String = own.split(['-', ' ']).collect::<Vec<_>>().join("");
    let first = own.chars().take_while(char::is_ascii_uppercase).count();
    // `P256` and `Curve25519` begin small, as all definitions do.
    own[..first].to_lowercase() + &own[first..]
}

fn seed(digits: &str) -> String {
    format!("some (ofNatBE {} 0x{})", digits.len() / 2, digits.to_lowercase())
}

/// One of the forms of a number that Lean can have as it is.
fn plain<'a>(curve: &'a Curve, name: &str) -> Result<&'a str> {
    let forms = curve.values.get(name).with_context(|| format!("{} has no `{name}`", curve.name))?;
    let own = forms.iter().rfind(|own| own.is_plain());
    Ok(own.with_context(|| format!("{} has `{name}` in no digits", curve.name))?.above.as_str())
}

/// Each other form of a number beside the one that is taken, `(above, below * number, modulus)`: the two are the same, or have the same remainder when the modulus is not 0.
fn other(curve: &Curve) -> Result<Vec<String>> {
    let mut found = Vec::new();
    let of_field = ["a", "b", "gx", "gy", "c"];
    for (name, forms) in &curve.values {
        let is_signed = *name == "trace";
        let taken = match is_signed {
            true => forms[0].above.as_str(),
            false => match plain(curve, name) {
                Ok(taken) => taken,
                // FIPS 186-4's prime curves have -3 for a, and no digits of it.
                Err(_) => continue,
            },
        };
        let modulus = match of_field.contains(name) && curve.polynomial.is_none() {
            true => plain(curve, "p")?,
            false => "0",
        };
        for Number { above, below } in forms.iter().filter(|own| own.above != taken) {
            let times = below.as_ref().map(|below| format!("{below} * ")).unwrap_or_default();
            found.push(format!("({above}, {times}{taken}, {modulus})"));
        }
    }
    Ok(found)
}

fn of_text(text: &Text) -> Result<String> {
    let mut out = head(text.module, &format!("The curves of {}", text.cited), "the text");
    for curve in &text.curves {
        let own = one(text, curve).with_context(|| format!("{} of {}", curve.name, text.cited))?;
        out.push_str(&own);
    }
    for (shape, list, kind) in [
        (Shape::Weierstrass, "curves", "Printed"),
        (Shape::Montgomery, "montgomery", "PrintedMontgomery"),
        (Shape::Edwards, "edwards", "PrintedEdwards"),
    ] {
        let names: Vec<String> =
            text.curves.iter().filter(|own| own.shape == shape).map(|own| name(&own.name)).collect();
        if !names.is_empty() {
            let _ = write!(
                out,
                "/-- All of them, in their order. -/\ndef {list} : List {kind} := [\n  {}]\n\n",
                names.join(",\n  ")
            );
        }
    }
    let _ = writeln!(out, "end Crypto.Ec.{}", text.module);
    Ok(out)
}

fn one(text: &Text, curve: &Curve) -> Result<String> {
    let mut out = String::new();
    let is_letter = curve.section.len() == 1 && curve.section.starts_with(|c: char| c.is_ascii_uppercase());
    // An annex has more in it than its curves.
    let word = if is_letter { "annex " } else { "" };
    let see = if is_letter { "see " } else { "" };
    let name = name(&curve.name);
    let kind = match curve.shape {
        Shape::Weierstrass => "Printed",
        Shape::Montgomery => "PrintedMontgomery",
        Shape::Edwards => "PrintedEdwards",
    };
    let _ = write!(
        out,
        "/-- {} ({see}{}, {word}{}) -/\ndef {name} : {kind} where\n  name := \"{}\"\n",
        curve.name, text.cited, curve.section, curve.name
    );
    let value = |name: &str| plain(curve, name);
    // FIPS 186-4 has -3 for a, and no other form of it.
    let a = match value("a") {
        Ok(a) => a.to_string(),
        Err(_) => format!("{} {}", value("p")?, curve.values["a"][0].above.replace('-', "- ")),
    };
    let last = if curve.shape == Shape::Edwards { "d" } else { "b" };
    let [first, second] = if curve.shape == Shape::Montgomery { ["gu", "gv"] } else { ["gx", "gy"] };
    let field = match (&curve.polynomial, curve.shape) {
        (Some(exponents), _) => {
            let powers: Vec<String> = exponents.iter().map(|own| own.to_string()).collect();
            format!(
                "field := .binary {} (BinaryPolynomial.ofExponents [{}])",
                exponents[0],
                powers.join(", ")
            )
        }
        (None, Shape::Weierstrass) => format!("field := .prime {}", value("p")?),
        (None, _) => format!("p := {}", value("p")?),
    };
    let _ = write!(
        out,
        "  domain := {{\n    {field}\n    a := {a}\n    {last} := {}\n    {first} := {}\n    {second} := {}\n    n := {}\n    h := {}",
        value("b")?,
        value("gx")?,
        value("gy")?,
        value("n")?,
        value("h")?
    );
    if let Some(own) = &curve.seed {
        let _ = write!(out, "\n    seed := {}", seed(own));
    }
    out.push_str(" }\n");
    let other = other(curve)?;
    if !other.is_empty() {
        let _ = writeln!(out, "  again := [\n    {}]", other.join(",\n    "));
    }
    if !curve.strings.is_empty() {
        let strings: Vec<String> = curve
            .strings
            .iter()
            .map(|own| format!("ofNatBE {} 0x{}", own.len() / 2, own.to_lowercase()))
            .collect();
        let _ = writeln!(out, "  strings := [\n    {}]", strings.join(",\n    "));
    }
    if let Some(trace) = curve.values.get("trace") {
        let _ = writeln!(out, "  trace := some ({})", trace[0].above);
    }
    if curve.values.contains_key("c") {
        let _ = writeln!(out, "  c := some {}", value("c")?);
    }
    if curve.values.contains_key("z") {
        let _ = writeln!(out, "  z := some {}", value("z")?);
    }
    if let Some(bit) = &curve.bit {
        let _ = writeln!(out, "  bit := some {bit}");
    }
    out.push('\n');
    Ok(out)
}

fn of_openssl(named: &[Named]) -> String {
    let mut out = head(
        "OpenSsl",
        "The curves that OpenSSL knows by name",
        "`crypto/ec/ec_curve.c` of the pinned version",
    );
    out.push_str("/-- All of them, by OpenSSL's short names, in the order of its list. -/\ndef curves : List (String × Domain) := [\n");
    for (i, own) in named.iter().enumerate() {
        let [p, a, b, x, y, n] = &own.numbers;
        let field = match own.is_binary {
            true => format!(".binary (BinaryPolynomial.degree {p}) {p}"),
            false => format!(".prime {p}"),
        };
        let seed = own.seed.as_ref().map(|own| format!(", seed := {}", seed(own))).unwrap_or_default();
        let _ = write!(
            out,
            "  (\"{}\", {{\n    field := {field}\n    a := {a}, b := {b}\n    gx := {x}, gy := {y}\n    n := {n}, h := {}{seed} }}){}\n",
            own.name,
            own.cofactor,
            if i + 1 == named.len() { "]" } else { "," }
        );
    }
    out.push_str("\n/-- The object identifiers that it has for them. The two groups of RFC 2409 have none. -/\ndef identifiers : List (String × List Nat) := [\n");
    let with_id: Vec<String> =
        named.iter().filter_map(|own| Some(format!("(\"{}\", {:?})", own.name, own.id.as_ref()?))).collect();
    let _ = writeln!(out, "  {}]", with_id.join(",\n  "));
    out.push_str("\nend Crypto.Ec.OpenSsl\n");
    out
}
