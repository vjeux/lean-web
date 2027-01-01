//! The groups modulo a prime, as RFC 2409, RFC 3526 and RFC 7919 print them: the prime as a formula and in digits, its generator, and its number in a registry.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use versions::VersionSet;

use crate::values::{digits, hexadecimal, is_groups};

/// A group of numbers modulo a prime.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    /// Its name: that of its section in RFC 7919, and Node's for the others, which have none.
    pub name: String,
    pub cited: &'static str,
    pub section: String,
    /// Its number in the registry that its text belongs to.
    pub number: u32,
    /// What the prime is by its formula.
    pub formula: Formula,
    /// The prime in digits.
    pub prime: String,
    /// (p - 1)/2 in digits, which RFC 7919 prints too.
    pub half: Option<String>,
    pub generator: u32,
}

/// `2^bits - 2^(bits - 64) - 1 + 2^64 * ([2^(bits - 130) * constant] + plus)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Formula {
    pub bits: u32,
    /// `pi`, or `e`.
    pub constant: Constant,
    pub plus: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constant {
    E,
    Pi,
}

impl Formula {
    /// A formula in the form of one of these texts. All white space is left out first, for `2 ^704` and `{ [2^638 pi] + 149686 }` stand there too.
    pub fn read(text: &str) -> Result<Formula> {
        let own: String = text.chars().filter(|c| !c.is_whitespace()).collect();
        let bits: String =
            own.strip_prefix("2^").context("no power")?.chars().take_while(char::is_ascii_digit).collect();
        let bits: u32 = bits.parse()?;
        let (constant, plus) = match own.split_once("pi]+") {
            Some((_, plus)) => (Constant::Pi, plus),
            None => (Constant::E, own.split_once("e]+").context("neither pi nor e")?.1),
        };
        let plus: String = plus.chars().take_while(char::is_ascii_digit).collect();
        let found = Formula { bits, constant, plus: plus.parse()? };
        // Nothing of it is passed over: written again, it is the same.
        ensure!(found.write() == own, "`{own}` is another formula than `{}`", found.write());
        Ok(found)
    }

    /// The form of its text, without white space.
    fn write(self) -> String {
        let Formula { bits, constant, plus } = self;
        let (high, low) = (bits - 64, bits - 130);
        match constant {
            Constant::Pi => format!("2^{bits}-2^{high}-1+2^64*{{[2^{low}pi]+{plus}}}"),
            Constant::E => format!("2^{bits}-2^{high}+{{[2^{low}*e]+{plus}}}*2^64-1"),
        }
    }
}

/// The lines of an RFC without what its pages end and begin with.
fn lines(set: &VersionSet, name: &str) -> Result<Vec<String>> {
    let own = std::fs::read_to_string(set.directory(name)?.join(format!("{name}.txt")))?;
    let is_of_page = |line: &str| {
        line.contains("[Page ") || line.starts_with("RFC ") && line.ends_with(|c: char| c.is_ascii_digit())
    };
    Ok(own.lines().filter(|line| !is_of_page(line)).map(|line| line.trim().to_string()).collect())
}

/// The lines between the last one that is `from` and the next one that begins with `to`: the first is in the table of contents.
fn between<'a>(lines: &'a [String], from: &str, to: &str) -> Result<&'a [String]> {
    let start = lines.iter().rposition(|line| line == from).with_context(|| format!("no line `{from}`"))?;
    let rest = &lines[start + 1..];
    let end = rest.iter().position(|line| line.starts_with(to)).with_context(|| format!("no line `{to}`"))?;
    Ok(&rest[..end])
}

/// The numbers in digits of some lines, each as one string: lines of digits that stand under each other.
fn printed(lines: &[String]) -> Result<Vec<String>> {
    let mut found: Vec<String> = Vec::new();
    let mut is_open = false;
    for line in lines.iter().filter(|line| !line.is_empty()) {
        if !is_groups(line) {
            is_open = false;
            continue;
        }
        match found.last_mut().filter(|_| is_open) {
            Some(last) => last.push_str(&digits(line)?),
            None => found.push(digits(line)?),
        }
        is_open = true;
    }
    Ok(found)
}

/// What stands between two words of some lines, which are one text.
fn inside<'a>(text: &'a str, before: &str, after: &str) -> Result<&'a str> {
    let (_, rest) = text.split_once(before).with_context(|| format!("no `{before}`"))?;
    Ok(rest.split_once(after).with_context(|| format!("no `{after}` behind `{before}`"))?.0)
}

/// The number that a text begins with, behind a colon or white space: `: 2.`, ` 2 (decimal)`.
fn first_number(text: &str) -> Result<u32> {
    let own = text.trim_start_matches([':', ' ']);
    let digits: String = own.chars().take_while(char::is_ascii_digit).collect();
    digits
        .parse()
        .with_context(|| format!("`{}` begins with no number", own.chars().take(20).collect::<String>()))
}

/// A group of the two texts of IKE.
fn of_ike(lines: &[String], cited: &'static str, section: &str, title: &str, next: &str) -> Result<Group> {
    let own = between(lines, title, next)?;
    let text = own.join(" ");
    let number = match text.split_once("This group is assigned id ") {
        Some((_, rest)) => rest.chars().take_while(char::is_ascii_digit).collect::<String>(),
        // RFC 3526, 2: "Implementations have been using group 5 to designate this group, we standardize that practice here".
        None => inside(&text, "have been using group ", " to designate")?.to_string(),
    };
    let number: u32 = number.parse()?;
    let formula = inside(&text, "prime is", "}")?.trim_start_matches(':');
    let formula = Formula::read(&format!("{formula}}}"))?;
    let (_, generator) = text.split_once("The generator is").context("no generator")?;
    let [prime] =
        <[String; 1]>::try_from(printed(own)?).map_err(|all| anyhow::anyhow!("{} numbers", all.len()))?;
    Ok(Group {
        name: format!("modp{number}"),
        cited,
        section: section.to_string(),
        number,
        formula,
        prime: hexadecimal(&prime),
        half: None,
        generator: first_number(generator)?,
    })
}

/// A group of RFC 7919.
fn of_tls(lines: &[String], i: u32) -> Result<Group> {
    let start = lines
        .iter()
        .rposition(|line| line.starts_with(&format!("A.{i}.  ")))
        .with_context(|| format!("no A.{i}"))?;
    let name = lines[start].split_once("  ").context("a title")?.1.to_string();
    let rest = &lines[start + 1..];
    let end = rest
        .iter()
        .position(|line| line.starts_with(&format!("A.{}.  ", i + 1)) || line == "Acknowledgements")
        .with_context(|| format!("A.{i} has no end"))?;
    let own = &rest[..end];
    let text = own.join(" ");
    let number: u32 = inside(&text, "has registry value ", " and is calculated")?.parse()?;
    let formula = Formula::read(&format!("{}2^64 - 1", inside(&text, "p = ", "2^64 - 1")?))?;
    let (_, generator) = text.split_once("The generator is: g = ").context("no generator")?;
    let generator = first_number(generator)?;
    ensure!(text.contains("The group size is: q = (p-1)/2"), "{name} has another size");
    let [prime, half] =
        <[String; 2]>::try_from(printed(own)?).map_err(|all| anyhow::anyhow!("{} numbers", all.len()))?;
    Ok(Group {
        name,
        cited: "RFC 7919",
        section: format!("A.{i}"),
        number,
        formula,
        prime: hexadecimal(&prime),
        half: Some(hexadecimal(&half)),
        generator,
    })
}

/// All of them, in the order of their texts.
pub fn read(set: &VersionSet) -> Result<Vec<Group>> {
    let first = lines(set, "rfc2409")?;
    let more = lines(set, "rfc3526")?;
    let tls = lines(set, "rfc7919")?;
    let mut found = vec![
        of_ike(&first, "RFC 2409", "6.1", "6.1 First Oakley Default Group", "6.2 ")
            .context("RFC 2409, 6.1")?,
        of_ike(&first, "RFC 2409", "6.2", "6.2 Second Oakley Group", "6.3 ").context("RFC 2409, 6.2")?,
    ];
    for (section, bits) in [(2, 1536), (3, 2048), (4, 3072), (5, 4096), (6, 6144), (7, 8192)] {
        let title = format!("{section}.  {bits}-bit MODP Group");
        let own = of_ike(&more, "RFC 3526", &section.to_string(), &title, &format!("{}.  ", section + 1));
        found.push(own.with_context(|| format!("RFC 3526, {section}"))?);
    }
    for i in 1..=5 {
        found.push(of_tls(&tls, i).with_context(|| format!("RFC 7919, A.{i}"))?);
    }
    for own in &found {
        let count = own.prime.len() - 2;
        ensure!(4 * count == own.formula.bits as usize, "{} has {count} digits", own.name);
    }
    if found.len() != 13 {
        bail!("{} groups in place of 13", found.len());
    }
    Ok(found)
}

/// The module that has them.
pub fn lean(groups: &[Group]) -> String {
    let mut out = String::from(
        "import Crypto.Number.Printed\n\n/-!\n# The groups of RFC 2409, RFC 3526 and RFC 7919\n\nWritten by `curve-gen` from the texts. Not a file to change.\n-/\n\nnamespace Crypto.Group\n\n",
    );
    for own in groups {
        let Formula { bits, constant, plus } = own.formula;
        let constant = match constant {
            Constant::E => "e",
            Constant::Pi => "pi",
        };
        let _ = write!(
            out,
            "/-- {} ({}, {}) -/\ndef {} : Printed where\n  name := \"{}\"\n  number := {}\n  bits := {bits}\n  constant := .{constant}\n  plus := {plus}\n  p := {}\n",
            own.name, own.cited, own.section, own.name, own.name, own.number, own.prime
        );
        if let Some(half) = &own.half {
            let _ = writeln!(out, "  half := some {half}");
        }
        let _ = write!(out, "  g := {}\n\n", own.generator);
    }
    let names: Vec<&str> = groups.iter().map(|own| own.name.as_str()).collect();
    let _ = write!(
        out,
        "/-- All of them, in their order. -/\ndef printed : List Printed := [\n  {}]\n\n/-- One of them by its name, in whichever case its letters are, as Node takes it. -/\ndef named? (name : String) : Option Printed := printed.find? (·.name == name.toLower)\n\nend Crypto.Group\n",
        names.join(",\n  ")
    );
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR19: a formula is read in both forms, with the white space that the texts have in them, and no other formula is taken for one.
    #[test]
    fn formulas_are_read_whole() {
        let read = |text: &str| Formula::read(text).unwrap();
        let first = Formula { bits: 768, constant: Constant::Pi, plus: 149_686 };
        assert_eq!(read("2^768 - 2 ^704 - 1 + 2^64 * { [2^638 pi] + 149686 }"), first);
        let last = Formula { bits: 2048, constant: Constant::E, plus: 560_316 };
        assert_eq!(read("2^2048 - 2^1984 + {[2^1918 * e] + 560316 } * 2^64 - 1"), last);
        for wrong in [
            "2^768 - 2^704 + 1 + 2^64 * { [2^638 pi] + 149686 }",
            "2^768 - 2^705 - 1 + 2^64 * { [2^638 pi] + 149686 }",
            "2^768 - 2^704 - 1 + 2^64 * { [2^637 pi] + 149686 }",
            "2^768 - 2^704 - 1 + 2^64 * { [2^638 pi] - 149686 }",
            "2^2048 - 2^1984 + {[2^1918 e] + 560316 } * 2^64 - 1",
        ] {
            assert!(Formula::read(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 063 FR19: numbers in digits are whole, and two of them stay apart by the words between them.
    #[test]
    fn digits_under_each_other_are_one_number() {
        let lines = ["p is:", "", "FFFFFFFF 00000001", "", "00000002", "q is:", "7FFFFFFF"];
        let lines: Vec<String> = lines.iter().map(ToString::to_string).collect();
        assert_eq!(printed(&lines).unwrap(), ["FFFFFFFF0000000100000002", "7FFFFFFF"]);
    }
}
