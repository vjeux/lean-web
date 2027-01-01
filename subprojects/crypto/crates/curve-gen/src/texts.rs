//! How each text prints its curves.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::Document;
use versions::VersionSet;

use crate::document;
use crate::values::{
    Base, Number, by_label, digits, exponents, hexadecimal, is_groups, labelled, number, numbers,
};

/// The curves of one text.
pub struct Text {
    /// The module of Lean: `Sec2`.
    pub module: &'static str,
    /// How comments cite it: `SEC 2`.
    pub cited: &'static str,
    pub curves: Vec<Curve>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    /// y² = x³ + a x + b, or y² + x y = x³ + a x² + b.
    Weierstrass,
    /// B v² = u³ + A u² + u.
    Montgomery,
    /// a x² + y² = 1 + d x² y².
    Edwards,
}

/// A curve as a text prints it, with numbers as expressions of Lean.
#[derive(Clone, Debug)]
pub struct Curve {
    pub name: String,
    pub section: String,
    pub shape: Shape,
    /// The exponents of the polynomial of a binary field.
    pub polynomial: Option<Vec<u32>>,
    /// The numbers by their names in Lean, each with all forms that the text has of it: `p`, `a`, `b` (B of Montgomery's, d of Edwards'), `gx`, `gy`, `n`, `h`, `trace`, `c`, `z`.
    pub values: BTreeMap<&'static str, Vec<Number>>,
    pub seed: Option<String>,
    /// The base point as strings of bytes, in digits.
    pub strings: Vec<String>,
    /// The bit that stands for y.
    pub bit: Option<String>,
}

impl Curve {
    fn new(name: &str, section: &str, shape: Shape) -> Curve {
        Curve {
            name: name.to_string(),
            section: section.to_string(),
            shape,
            polynomial: None,
            values: BTreeMap::new(),
            seed: None,
            strings: Vec::new(),
            bit: None,
        }
    }

    /// Whether everything is there that makes a curve.
    fn whole(self) -> Result<Curve> {
        for name in ["a", "b", "gx", "gy", "n", "h"] {
            ensure!(self.values.contains_key(name), "{} has no `{name}`", self.name);
        }
        ensure!(
            self.polynomial.is_some() != self.values.contains_key("p"),
            "{} has no field, or two of them",
            self.name
        );
        Ok(self)
    }
}

/// The curves that Node has by name, each from the newest text that prints it, and those of SP 800-186 in Montgomery's and in Edwards' shape. W-25519, W-448 and E448 are in no list of OpenSSL's (spec 063
/// DEC-3).
pub fn read(set: &VersionSet) -> Result<Vec<Text>> {
    let sec2 = of_sec2(&document(set, "sec2", "sec2")?)?;
    let mut old = of_sec2(&document(set, "sec2", "sec2-1.0")?)?;
    old.retain(|own| sec2.iter().all(|new| new.name != own.name));
    let nist = of_nist(&document(set, "sp800-186", "sp800-186")?)?;
    let mut legacy = of_fips(&document(set, "fips186-4", "fips186-4")?)?;
    legacy.retain(|own| nist.iter().all(|new| new.name != own.name));
    let brainpool = std::fs::read_to_string(set.directory("rfc5639")?.join("rfc5639.txt"))?;
    let text = |module, cited, curves| Text { module, cited, curves };
    Ok(vec![
        text("Sec2", "SEC 2", sec2),
        text("Sec2V1", "SEC 2 version 1.0", old),
        text("Fips186", "FIPS 186-4", legacy),
        text("Sp800186", "SP 800-186", nist),
        text("Brainpool", "RFC 5639", of_brainpool(&brainpool)?),
        text("Sm2", "GB/T 32918.5", vec![of_sm2(&document(set, "sm2", "part5")?)?]),
        text("Wtls", "WAP-261-WTLS", of_wtls(&document(set, "wtls", "wtls")?)?),
    ])
}

/// The lines of a section, without footnotes.
fn lines(document: &Document, section: &str) -> Result<Vec<String>> {
    let own = document.section(section).with_context(|| format!("there is no section {section}"))?;
    let blocks = own.blocks.iter().filter(|block| !block.text().starts_with('^'));
    Ok(blocks.flat_map(|block| block.lines.iter().map(|placed| placed.line.text())).collect())
}

/// `label = value` for one of these labels.
fn equation<'a>(labels: &'a [&'a str]) -> impl Fn(&str) -> Option<(String, String)> + 'a {
    move |line| {
        let (label, value) = line.split_once('=')?;
        let label = label.trim();
        labels.contains(&label).then(|| (label.to_string(), value.trim().to_string()))
    }
}

/// One number as the forms of a value.
fn plain(text: &str) -> Result<Vec<Number>> {
    Ok(vec![Number { above: hexadecimal(&digits(text)?), below: None }])
}

/// SEC 2: every section with `Recommended Parameters` in its title. The base point is there as two strings, and p a second time as a sum.
fn of_sec2(document: &Document) -> Result<Vec<Curve>> {
    let mut found = Vec::new();
    for section in &document.sections {
        let Some(name) = section.title.strip_prefix("Recommended Parameters ") else { continue };
        let own = one_of_sec2(document, &section.name, name.trim());
        found.push(own.with_context(|| format!("in {}", section.name))?);
    }
    ensure!(!found.is_empty(), "SEC 2 has no curve");
    Ok(found)
}

fn one_of_sec2(document: &Document, section: &str, name: &str) -> Result<Curve> {
    let lines = lines(document, section)?;
    let labels = ["p", "a", "b", "S", "G", "n", "h", "f(x)"];
    let goes_on = |line: &str| is_groups(line) || line.starts_with('=');
    let values = labelled(lines.iter().map(String::as_str), equation(&labels), goes_on);
    let mut curve = Curve::new(name, section, Shape::Weierstrass);
    for (label, value) in values {
        match label.as_str() {
            "p" => {
                let (digits, sum) = value.split_once('=').context("p has no second form")?;
                let mut forms = plain(digits)?;
                forms.push(number(sum, Base::Decimal)?);
                curve.values.insert("p", forms);
            }
            "f(x)" => curve.polynomial = Some(exponents(&value)?),
            "S" => curve.seed = Some(digits(&value)?),
            "G" => curve.strings.push(digits(&value)?),
            "a" => drop(curve.values.insert("a", plain(&value)?)),
            "b" => drop(curve.values.insert("b", plain(&value)?)),
            "n" => drop(curve.values.insert("n", plain(&value)?)),
            "h" => drop(curve.values.insert("h", plain(&value)?)),
            _ => bail!("nobody knows `{label}`"),
        }
    }
    let whole = match curve.strings.as_slice() {
        [compressed, whole] if compressed.len() < whole.len() => whole.clone(),
        _ => bail!("the base point is not there in two forms"),
    };
    // Nothing of a point is missing: each coordinate has as many digits as the compressed point has behind its first byte.
    ensure!(
        whole.len() - 2 == 2 * (curve.strings[0].len() - 2),
        "the two strings of the base point have {} and {} digits",
        curve.strings[0].len(),
        whole.len()
    );
    let point =
        whole.strip_prefix("04").context("the second string of the base point has another first byte")?;
    let (x, y) = point.split_at(point.len() / 2);
    curve.values.insert("gx", plain(x)?);
    curve.values.insert("gy", plain(y)?);
    curve.whole()
}

/// FIPS 186-4, D.1.2 and D.1.3: numbers of the prime curves in decimal digits, and all of the binary ones in both bases.
fn of_fips(document: &Document) -> Result<Vec<Curve>> {
    let mut found = Vec::new();
    for section in &document.sections {
        let Some(name) = section.title.strip_prefix("Curve ") else { continue };
        let is_binary = section.name.starts_with("D.1.3.");
        if !is_binary && !section.name.starts_with("D.1.2.") {
            continue;
        }
        let own = one_of_fips(document, &section.name, name.trim(), is_binary);
        found.push(own.with_context(|| format!("in {}", section.name))?);
    }
    ensure!(found.len() == 15, "FIPS 186-4 has {} curves in place of 15", found.len());
    Ok(found)
}

fn one_of_fips(document: &Document, section: &str, name: &str, is_binary: bool) -> Result<Curve> {
    let mut curve = Curve::new(name, section, Shape::Weierstrass);
    let labels = ["p", "n", "SEED", "c", "a", "b", "G_x", "G_y"];
    let goes_on =
        |line: &str| line.split_whitespace().all(|group| group.chars().all(|c| c.is_ascii_hexdigit()));
    let lines = lines(document, section)?;
    // What stands after `Normal Basis:` is in that basis, which nothing here computes with; only the seed is there and nowhere else.
    let at = lines.iter().position(|line| line.trim() == "Normal Basis:").unwrap_or(lines.len());
    let read = |lines: &[String]| -> Result<BTreeMap<String, String>> {
        by_label(labelled(lines.iter().map(String::as_str), equation(&labels), goes_on))
    };
    let first = read(&lines[..at])?;
    let mut second = read(&lines[at..])?;
    for (label, value) in &first {
        let name = match label.as_str() {
            "p" | "n" => {
                let decimal: String = value.split(|c: char| c.is_whitespace() || c == '\\').collect();
                ensure!(decimal.bytes().all(|c| c.is_ascii_digit()), "`{value}` is no decimal number");
                let name = if label == "p" { "p" } else { "n" };
                curve.values.insert(name, vec![Number { above: decimal, below: None }]);
                continue;
            }
            "SEED" => {
                curve.seed = Some(digits(value)?);
                continue;
            }
            "a" => "a",
            "b" => "b",
            "c" => "c",
            "G_x" => "gx",
            "G_y" => "gy",
            _ => bail!("nobody knows `{label}`"),
        };
        curve.values.insert(name, plain(value)?);
    }
    let fixed = |text: &str| vec![Number { above: text.to_string(), below: None }];
    if is_binary {
        let (field, _) = section.rsplit_once('.').context("a curve is below its field")?;
        let head = self::lines(document, field)?;
        let of_field = by_label(labelled(head.iter().map(String::as_str), equation(&["p(t)"]), |_| false))?;
        curve.polynomial = Some(exponents(of_field.get("p(t)").context("a field has no polynomial")?)?);
        curve.seed = second.remove("SEED").map(|value| digits(&value)).transpose()?;
        // D.1.3: `E_a: y² + x y = x³ + a x² + 1` for Koblitz' curves, and a = 1 for the others; the cofactor is 4 for a = 0 and 2 otherwise.
        let is_koblitz = name.starts_with("K-");
        ensure!(is_koblitz == !curve.values.contains_key("b"), "b is not where it has to be");
        if is_koblitz {
            curve.values.insert("b", fixed("1"));
        } else {
            curve.values.insert("a", fixed("1"));
        }
        let is_zero = curve.values.get("a").is_some_and(|a| a[0].above == "0");
        curve.values.insert("h", fixed(if is_zero { "4" } else { "2" }));
    } else {
        // D.1.2: `E : y² = x³ - 3x + b`, and the cofactor is always 1.
        curve.values.insert("a", vec![Number { above: "-3".to_string(), below: None }]);
        curve.values.insert("h", fixed("1"));
    }
    curve.whole()
}

/// SP 800-186, 3.2 and 3.3: `label: value`, where a value has its other forms behind it.
fn of_nist(document: &Document) -> Result<Vec<Curve>> {
    let mut found = Vec::new();
    for section in &document.sections {
        let shape = match section.name.as_str() {
            name if name.starts_with("3.2.1.")
                || name.starts_with("3.3.1.")
                || name.starts_with("3.3.2.") =>
            {
                Shape::Weierstrass
            }
            "3.2.2.1" | "3.2.2.2" => Shape::Montgomery,
            "3.2.3.1" | "3.2.3.2" => Shape::Edwards,
            _ => continue,
        };
        if ["3.2.1.6", "3.2.1.7"].contains(&section.name.as_str()) {
            continue;
        }
        let lines = lines(document, &section.name)?;
        // Three curves are for old signatures only, and FIPS 186-4 has them.
        if lines.first().is_some_and(|line| line.starts_with("This curve is for legacy-use only.")) {
            continue;
        }
        let name = section.title.trim().trim_start_matches("Curve ");
        let own = one_of_nist(&lines, &section.name, name, shape);
        found.push(own.with_context(|| format!("in {}", section.name))?);
    }
    ensure!(found.len() == 16, "SP 800-186 has {} curves in place of 16", found.len());
    Ok(found)
}

/// What NIST says that these values have to be, each by its curve and its label, and how the one begins that stands in the text: v of Curve25519's base point has to be the negative of what it is (SP 800-186, correction 1).
const CORRECTED: [(&str, &str, &str, &str); 1] = [(
    "Curve25519",
    "G_v",
    "43114425171068552920764898935933967039",
    "14781619447589544791020593568409986887264606134616475288964881837755586237401 (=0x20ae19a1 b8a086b4 e01edd2c 7748d14c 923d4d7e 6d7c61b2 29e9c5a2 7eced3d9)",
)];

fn one_of_nist(lines: &[String], section: &str, name: &str, shape: Shape) -> Result<Curve> {
    const LABELS: [&str; 17] = [
        "p", "h", "n", "tr", "a", "b", "c", "d", "A", "B", "G_x", "G_y", "G_u", "G_v", "Seed", "f(z)",
        "basis",
    ];
    let label = |line: &str| {
        let line = match line {
            "Polynomial basis:" => "basis: polynomial",
            "Normal basis:" => "basis: normal",
            _ => line,
        };
        let (label, value) = line.split_once(':')?;
        LABELS.contains(&label).then(|| (label.to_string(), value.trim().to_string()))
    };
    let goes_on = |line: &str| {
        let is_of_a_number = |c: char| c.is_ascii_hexdigit() || " ()=\\^{}+-−–/⋅xpnhm".contains(c);
        !line.is_empty() && line.chars().all(is_of_a_number)
    };
    let mut curve = Curve::new(name, section, shape);
    let mut is_normal = false;
    for (label, mut value) in labelled(lines.iter().map(String::as_str), label, goes_on) {
        if let Some((.., was, is)) = CORRECTED.iter().find(|(curve, own, ..)| *curve == name && *own == label)
        {
            ensure!(value.contains(was), "`{label}` has another value than the one that NIST corrects");
            value = is.to_string();
        }
        let name = match label.as_str() {
            "basis" => {
                is_normal = value == "normal";
                continue;
            }
            // Nothing here computes in a normal basis.
            _ if is_normal => continue,
            "f(z)" => {
                curve.polynomial = Some(exponents(&value)?);
                continue;
            }
            "Seed" => {
                if !value.starts_with("n/a") {
                    let value = value.strip_prefix("0x").context("a seed without `0x`")?;
                    curve.seed = Some(digits(value)?);
                }
                continue;
            }
            "p" => "p",
            "h" => "h",
            "n" => "n",
            "tr" => "trace",
            "a" | "A" => "a",
            "b" | "B" | "d" => "b",
            "c" => "c",
            "G_x" | "G_u" => "gx",
            "G_y" | "G_v" => "gy",
            _ => bail!("nobody knows `{label}`"),
        };
        ensure!(!curve.values.contains_key(name), "`{label}` stands twice");
        curve.values.insert(name, numbers(&value, Base::Decimal)?);
    }
    curve.whole()
}

/// RFC 5639, 3: `Curve-ID: name` and `label = value`. A twisted curve is over the field of the one before it.
fn of_brainpool(text: &str) -> Result<Vec<Curve>> {
    let mut found: Vec<Curve> = Vec::new();
    let mut section = String::new();
    let mut is_open = false;
    let mut values: Vec<(String, String, String)> = Vec::new();
    for line in text.lines() {
        if let Some(number) = line.split_once(".  Domain Parameters for ").map(|(number, _)| number) {
            section = number.to_string();
            is_open = false;
        } else if section.is_empty() || line.starts_with("4.  ") {
            section.clear();
        } else if let Some(name) = line.trim().strip_prefix("Curve-ID: ") {
            found.push(Curve::new(name, &section, Shape::Weierstrass));
            is_open = false;
        } else if let Some((label, value)) = line.trim().split_once(" =") {
            let name = &found.last().context("a value before the first curve")?.name;
            values.push((name.clone(), label.to_string(), value.trim().to_string()));
            is_open = true;
        } else if is_open && is_digits(line.trim()) {
            values.last_mut().context("a value is open")?.2.push_str(line.trim());
        }
    }
    let mut last = None;
    for curve in &mut found {
        for (_, label, value) in values.iter().filter(|(name, ..)| *name == curve.name) {
            let name = match label.as_str() {
                "p" => "p",
                "A" => "a",
                "B" => "b",
                "x" => "gx",
                "y" => "gy",
                "q" => "n",
                "h" => "h",
                "Z" => "z",
                _ => bail!("nobody knows `{label}` of {}", curve.name),
            };
            ensure!(!curve.values.contains_key(name), "`{label}` of {} stands twice", curve.name);
            curve.values.insert(name, plain(value)?);
        }
        match curve.values.get("p") {
            Some(own) => last = Some(own.clone()),
            None => drop(curve.values.insert("p", last.clone().context("a twisted curve comes first")?)),
        }
    }
    ensure!(found.len() == 14, "RFC 5639 has {} curves in place of 14", found.len());
    found.into_iter().map(Curve::whole).collect()
}

fn is_digits(line: &str) -> bool {
    line.len() >= 8 && line.chars().all(|c| c.is_ascii_hexdigit())
}

/// GB/T 32918.5, 2: one curve.
fn of_sm2(document: &Document) -> Result<Curve> {
    let lines = lines(document, "2")?;
    let labels = ["p", "a", "b", "n", "x_G", "y_G"];
    let values = labelled(lines.iter().map(String::as_str), equation(&labels), is_groups);
    let mut curve = Curve::new("sm2p256v1", "2", Shape::Weierstrass);
    for (label, value) in by_label(values)? {
        let name = match label.as_str() {
            "p" => "p",
            "a" => "a",
            "b" => "b",
            "n" => "n",
            "x_G" => "gx",
            _ => "gy",
        };
        curve.values.insert(name, plain(&value)?);
    }
    // The text has no cofactor; Hasse's bounds leave only 1 for an n of the length of p.
    curve.values.insert("h", vec![Number { above: "1".to_string(), below: None }]);
    curve.whole()
}

/// WTLS, annex A, table 8. Table 9 behind it has two groups for Diffie and Hellman, which no list of Node's has.
fn of_wtls(document: &Document) -> Result<Vec<Curve>> {
    const LABELS: [&str; 17] = [
        "Assigned number",
        "Basic",
        "Field size",
        "Irreducible polynomial",
        "Elliptic curve E",
        "Seed",
        "Prime p",
        "Parameter a",
        "Parameter b",
        "Generating point G",
        "Order of G",
        "Cofactor K",
        "Exponent bits",
        "Prime modulus",
        "Prime factor (q)",
        "Generator",
        "r",
    ];
    let label = |line: &str| {
        let (label, value) = line.split_once("   ").or_else(|| line.split_once(" = "))?;
        LABELS.contains(&label).then(|| (label.to_string(), value.trim().to_string()))
    };
    // A second line of a point has the bit of y behind it, and the lines of table 9 have a note with the length before them.
    let goes_on = |line: &str| {
        let line = match line.split_once(" bits)   ") {
            Some((_, rest)) => rest,
            None => line,
        };
        let digits: String =
            line.split_whitespace().take_while(|word| !word.starts_with(['(', '_'])).collect();
        let digits = digits.trim_end_matches(',');
        line.starts_with("_(")
            || line.starts_with("= ")
            || digits.len() >= 8 && digits.chars().all(|c| c.is_ascii_hexdigit())
    };
    let lines = lines(document, "A")?;
    let start = lines.iter().position(|line| line.starts_with("Assigned number")).context("no curve")?;
    let values = labelled(lines[start..].iter().map(String::as_str), label, goes_on);
    let mut curves = Vec::new();
    let mut groups = 0;
    let starts: Vec<usize> = (0..values.len()).filter(|i| values[*i].0 == "Assigned number").collect();
    for (i, start) in starts.iter().enumerate() {
        let end = starts.get(i + 1).copied().unwrap_or(values.len());
        let own = by_label(values[*start..end].to_vec())?;
        let number = &own["Assigned number"];
        let of = |label: &str| own.get(label).with_context(|| format!("number {number} has no `{label}`"));
        if own.contains_key("Prime modulus") {
            groups += 1;
            continue;
        }
        let mut curve = Curve::new(&format!("wtls{number}"), "A", Shape::Weierstrass);
        match own.get("Prime p") {
            Some(p) => drop(curve.values.insert("p", plain(p)?)),
            None => curve.polynomial = Some(exponents(of("Irreducible polynomial")?)?),
        }
        for (name, label) in
            [("a", "Parameter a"), ("b", "Parameter b"), ("n", "Order of G"), ("h", "Cofactor K")]
        {
            curve.values.insert(name, plain(of(label)?)?);
        }
        if let Some(seed) = own.get("Seed") {
            let seed = seed.trim_start_matches("S =").trim_end_matches(';');
            curve.seed = Some(digits(seed)?);
        }
        if let Some(r) = own.get("r") {
            curve.values.insert("c", plain(r)?);
        }
        let point = of("Generating point G")?;
        // `(1,2)`, or two numbers in digits and `(ỹ_p = 01)` behind them.
        let (point, bit) = match point.strip_prefix('(').and_then(|point| point.strip_suffix(')')) {
            Some(point) => (point, None),
            None => {
                let (point, bit) = point.split_once('(').context("a point has no bit of y")?;
                let bit: String = bit.chars().filter(char::is_ascii_digit).collect();
                (point.trim_end_matches(['_', ' ']), Some(hexadecimal(&bit)))
            }
        };
        let (x, y) =
            point.split_once(',').with_context(|| format!("the point of number {number} has no comma"))?;
        curve.values.insert("gx", plain(x)?);
        curve.values.insert("gy", plain(y)?);
        curve.bit = bit;
        curves.push(curve.whole()?);
    }
    ensure!(curves.len() == 11 && groups == 2, "WTLS has {} curves and {groups} groups", curves.len());
    Ok(curves)
}
