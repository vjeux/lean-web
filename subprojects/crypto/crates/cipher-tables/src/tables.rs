//! Which tables there are, and how each text prints them.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, ensure};
use versions::VersionSet;

use crate::document;

/// How the numbers of a table are in Lean.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A string of bytes, from rows of 16 that are written as numbers.
    Bytes,
    Words32,
    /// Places of bits or words, and how far something is rotated.
    Numbers,
}

pub struct Table {
    pub name: String,
    pub section: &'static str,
    /// What it is, in our own words.
    pub says: String,
    pub kind: Kind,
    pub numbers: Vec<u32>,
}

/// The tables of one text, which are one module.
pub struct Module {
    pub name: &'static str,
    /// How comments cite the text.
    pub cited: &'static str,
    pub title: &'static str,
    pub tables: Vec<Table>,
}

impl Module {
    pub fn lean(&self) -> String {
        let has_bytes = self.tables.iter().any(|table| table.kind == Kind::Bytes);
        let mut out = if has_bytes { "import Crypto.Basic.Bytes\n\n".to_string() } else { String::new() };
        let Module { name, cited, title, tables } = self;
        let _ = write!(
            out,
            "/-!\n# {title}\n\nWritten by `cipher-tables` from {cited}. Not a file to change.\n-/\n\nnamespace Crypto.{name}.Gen\n"
        );
        for table in tables {
            let Table { name, section, says, kind, numbers } = table;
            let (of, per_row, digits) = match kind {
                Kind::Bytes => ("ByteArray", 16, 2),
                Kind::Words32 => ("List UInt32", 8, 8),
                Kind::Numbers => ("List Nat", 16, 0),
            };
            let rows: Vec<String> = numbers
                .chunks(per_row)
                .map(|row| match kind {
                    Kind::Bytes => {
                        let all: String = row.iter().map(|n| format!("{n:02x}")).collect();
                        format!("ofNatBE {} 0x{all}", row.len())
                    }
                    Kind::Words32 => {
                        row.iter().map(|n| format!("0x{n:0digits$x}")).collect::<Vec<_>>().join(", ")
                    }
                    Kind::Numbers => row.iter().map(u32::to_string).collect::<Vec<_>>().join(", "),
                })
                .collect();
            let value = match kind {
                Kind::Bytes => format!("  {}", rows.join(" ++\n  ")),
                _ => format!("  [{}]", rows.join(",\n   ")),
            };
            let _ = write!(out, "\n/-- {says} ({section}). -/\ndef {name} : {of} :=\n{value}\n");
        }
        let _ = write!(out, "\nend Crypto.{name}.Gen\n");
        out
    }
}

/// The lines of a section of a text in PDF.
fn lines(set: &VersionSet, name: &str, section: &str) -> Result<Vec<String>> {
    let document = document(set, name)?;
    let own =
        document.section(section).with_context(|| format!("there is no section {section} in {name}"))?;
    Ok(own.blocks.iter().flat_map(|block| block.lines.iter().map(|placed| placed.line.text())).collect())
}

/// The lines of an RFC without what its pages end and begin with.
fn lines_of_rfc(set: &VersionSet, name: &str) -> Result<Vec<String>> {
    let path = set.directory(name)?.join(format!("{name}.txt"));
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let is_of_page = |line: &str| {
        line.ends_with(']') && line.contains("[Page ") || line.starts_with("RFC ") || line.contains('\u{c}')
    };
    Ok(text.lines().filter(|line| !is_of_page(line)).map(|line| line.trim().to_string()).collect())
}

/// The lines after the one that is `from`, or after the last one that is, when a table of contents has it too.
fn after<'a>(lines: &'a [String], from: &str) -> Result<&'a [String]> {
    let at = lines.iter().rposition(|line| line == from).with_context(|| format!("no line `{from}`"))?;
    Ok(&lines[at + 1..])
}

fn numbers(text: &str, base: u32) -> Option<Vec<u32>> {
    text.split_whitespace().map(|word| u32::from_str_radix(word, base).ok()).collect()
}

/// A table of 256 bytes in rows of 16: behind a head with the sixteen columns, each row begins with its own number, `a0` or `A`, and empty lines and a letter that names an axis are passed over.
fn square(lines: &[String], base: u32) -> Result<Vec<u32>> {
    let columns: Vec<u32> = (0..16).collect();
    let head = lines.iter().position(|line| numbers(line, 16).is_some_and(|own| own == columns));
    let mut found = Vec::new();
    for line in &lines[head.context("no row of columns")? + 1..] {
        if found.len() == 256 {
            break;
        }
        if line.is_empty() || line == "x" {
            continue;
        }
        let (row, rest) = line.split_once(' ').with_context(|| format!("no row: `{line}`"))?;
        let row = u32::from_str_radix(row.trim_end_matches(':'), 16)?;
        let of_row = found.len() as u32;
        ensure!(row == of_row || 16 * row == of_row, "row {row:x} after {of_row} values");
        let own = numbers(rest, base).with_context(|| format!("not numbers: `{rest}`"))?;
        ensure!(own.len() == 16 && own.iter().all(|n| *n < 256), "a row of {} values", own.len());
        found.extend(own);
    }
    let mut sorted = found.clone();
    sorted.sort_unstable();
    ensure!(sorted == (0..256).collect::<Vec<u32>>(), "a table of bytes that is no permutation");
    Ok(found)
}

/// The rows of decimal numbers that come next, as many as make `count` numbers.
fn rows(lines: &[String], count: usize) -> Result<Vec<u32>> {
    let mut found = Vec::new();
    for line in lines {
        if found.len() >= count {
            break;
        }
        found.extend(numbers(line, 10).with_context(|| format!("not numbers: `{line}`"))?);
    }
    ensure!(found.len() == count, "{} numbers, and {count} were asked", found.len());
    Ok(found)
}

/// `name(0..15)   = 5, 14, 7`, for the five rounds of 16 steps.
fn steps(lines: &[String], name: &str) -> Result<Vec<u32>> {
    let mut found = Vec::new();
    for round in 0..5 {
        let (first, last) = (16 * round, 16 * round + 15);
        let (range, in_order) =
            (format!("{name}({first}..{last})"), format!("{name}(j)   = j   ({first} ≤ j ≤ {last})"));
        if lines.contains(&in_order) {
            found.extend(0..16);
            continue;
        }
        let own = lines
            .iter()
            .find_map(|line| line.strip_prefix(&range))
            .with_context(|| format!("no `{range}`"))?;
        let own = own.trim().trim_start_matches('=').replace(',', " ");
        let own = numbers(&own, 10).with_context(|| format!("not numbers: `{own}`"))?;
        ensure!(own.len() == 16, "{range} has {} values", own.len());
        found.extend(own);
    }
    Ok(found)
}

/// `K(j) = 5A827999x   (16 ≤ j ≤ 31)`, for the five rounds.
fn constants(lines: &[String], name: &str) -> Result<Vec<u32>> {
    let of_round = |round: u32| -> Result<u32> {
        let range = format!("({} ≤ j ≤ {})", 16 * round, 16 * round + 15);
        let own =
            lines.iter().find(|line| line.starts_with(&format!("{name}(j) = ")) && line.contains(&range));
        let own = own.with_context(|| format!("no `{name}` of round {round}"))?;
        let digits = own.split_once("= ").and_then(|(_, rest)| rest.split_once('x')).context("no digits")?.0;
        Ok(u32::from_str_radix(digits, 16)?)
    };
    (0..5).map(of_round).collect()
}

/// Words of eight hexadecimal digits, in the order in which lines have them.
fn words(lines: &[String]) -> Vec<u32> {
    let is_digit = |c: char| c.is_ascii_hexdigit();
    let all = lines
        .iter()
        .flat_map(|line| line.split(|c| !is_digit(c)).filter(|word| word.len() == 8).collect::<Vec<_>>());
    all.filter_map(|word| u32::from_str_radix(word, 16).ok()).collect()
}

fn table(name: &str, section: &'static str, says: &str, kind: Kind, numbers: Vec<u32>) -> Table {
    Table { name: name.to_string(), section, says: says.to_string(), kind, numbers }
}

pub fn read(set: &VersionSet) -> Result<Vec<Module>> {
    Ok(vec![
        aria(set)?,
        camellia(set)?,
        sm4(set)?,
        des(set)?,
        blake2(set)?,
        ripemd(set)?,
        sm3(set)?,
        rc2(set)?,
    ])
}

fn aria(set: &VersionSet) -> Result<Module> {
    let lines = lines_of_rfc(set, "rfc5794")?;
    let mut tables = Vec::new();
    for i in 1..=4 {
        let own = square(after(&lines, &format!("SB{i}:"))?, 16).with_context(|| format!("SB{i} of ARIA"))?;
        tables.push(table(
            &format!("sb{i}"),
            "RFC 5794, 2.4.2",
            &format!("The S-box SB{i}"),
            Kind::Bytes,
            own,
        ));
    }
    Ok(Module { name: "Aria", cited: "RFC 5794", title: "The tables of ARIA", tables })
}

fn camellia(set: &VersionSet) -> Result<Module> {
    let lines = lines_of_rfc(set, "rfc3713")?;
    let own = square(after(&lines, "SBOX1:")?, 10).context("SBOX1 of Camellia")?;
    let tables = vec![table("sbox1", "RFC 3713, 2.4.1", "The table SBOX1", Kind::Bytes, own)];
    Ok(Module { name: "Camellia", cited: "RFC 3713", title: "The table of Camellia", tables })
}

/// The bytes of π that RC2's keys are mixed with, and the numbers by which its parameters say how many bits of a key count. Both are permutations, each behind words that stand there once.
fn rc2(set: &VersionSet) -> Result<Module> {
    let lines = lines_of_rfc(set, "rfc2268")?;
    let digits =
        square(after(&lines, "the PITABLE in hexadecimal notation:")?, 16).context("RC2's PITABLE")?;
    let versions = square(after(&lines, "containing a version and an IV.")?, 16).context("RC2's versions")?;
    let tables = vec![
        table("piTable", "RFC 2268, 2", "The table PITABLE", Kind::Bytes, digits),
        table(
            "versions",
            "RFC 2268, 6",
            "Table: the version number for each number of effective key bits up to 255",
            Kind::Bytes,
            versions,
        ),
    ];
    Ok(Module { name: "Rc2", cited: "RFC 2268", title: "The tables of RC2", tables })
}

fn sm4(set: &VersionSet) -> Result<Module> {
    let box_ = square(&lines(set, "sm4", "6.2")?, 16).context("the S-box of SM4")?;
    let schedule = lines(set, "sm4", "7.3")?;
    let fixed = schedule.iter().position(|line| line.starts_with("(3)")).context("no fixed parameter")?;
    let (system, fixed) = (words(&schedule[..fixed]), words(&schedule[fixed..]));
    ensure!(system.len() == 4 && fixed.len() == 32, "{} and {} words of SM4", system.len(), fixed.len());
    let tables = vec![
        table("sbox", "GB/T 32907-2016, 6.2", "The S-box", Kind::Bytes, box_),
        table("fk", "GB/T 32907-2016, 7.3", "The system parameter FK", Kind::Words32, system),
        table(
            "ck",
            "GB/T 32907-2016, 7.3",
            "The fixed parameter CK, a word for each round",
            Kind::Words32,
            fixed,
        ),
    ];
    Ok(Module { name: "Sm4", cited: "GB/T 32907-2016", title: "The tables of SM4", tables })
}

fn des(set: &VersionSet) -> Result<Module> {
    let (transformation, function, annex) =
        (lines(set, "sp800-67", "2.1")?, lines(set, "sp800-67", "2.3")?, lines(set, "sp800-67", "A")?);
    let mut tables = vec![
        table(
            "ip",
            "SP 800-67, 2.1",
            "The initial permutation: for each bit, the place that it comes from, where 1 is the first",
            Kind::Numbers,
            rows(after(&transformation, "IP")?, 64)?,
        ),
        table(
            "ipInverse",
            "SP 800-67, 2.1",
            "The inverse of the initial permutation",
            Kind::Numbers,
            rows(after(&transformation, "IP^{-1}")?, 64)?,
        ),
        table(
            "e",
            "SP 800-67, 2.3, Table 1",
            "The bits that E takes",
            Kind::Numbers,
            rows(after(&function, "Table 1: E BIT-SELECTION TABLE")?, 48)?,
        ),
        table(
            "p",
            "SP 800-67, 2.3, Table 3",
            "The permutation P",
            Kind::Numbers,
            rows(after(&function, "Table 3: P")?, 32)?,
        ),
    ];
    ensure!(
        rows(after(&annex, "The primitive function P is:")?, 32)? == tables[3].numbers,
        "P is another one in the annex"
    );
    for i in 1..=8 {
        let own = rows(after(&annex, &format!("S{i}"))?, 64)?;
        ensure!(own.iter().all(|n| *n < 16), "S{i} of DES has more than four bits");
        // Each of its four rows is a permutation of the numbers of four bits.
        for row in own.chunks(16) {
            let mut row = row.to_vec();
            row.sort_unstable();
            ensure!(row == (0..16).collect::<Vec<u32>>(), "a row of S{i} is no permutation");
        }
        tables.push(table(
            &format!("s{i}"),
            "SP 800-67, A",
            &format!("The selection function S{i}, by its four rows"),
            Kind::Numbers,
            own,
        ));
    }
    tables.push(table(
        "pc1",
        "SP 800-67, A",
        "Permuted choice 1: the bits of C and of D",
        Kind::Numbers,
        rows(after(&annex, "PC-1")?, 56)?,
    ));
    tables.push(table(
        "pc2",
        "SP 800-67, A",
        "Permuted choice 2",
        Kind::Numbers,
        rows(after(&annex, "PC-2")?, 48)?,
    ));
    let schedule = after(&annex, "PC-1")?;
    let mut shifts = Vec::new();
    for line in schedule {
        let own = numbers(line, 10).unwrap_or_default();
        if own.len() == 2 && own[0] as usize == shifts.len() + 1 {
            shifts.push(own[1]);
        }
    }
    ensure!(shifts.len() == 16 && shifts.iter().sum::<u32>() == 28, "{} shifts of DES", shifts.len());
    tables.push(table(
        "shifts",
        "SP 800-67, A",
        "How far C and D are rotated to the left before each round",
        Kind::Numbers,
        shifts,
    ));
    Ok(Module { name: "Des", cited: "SP 800-67", title: "The tables of DES", tables })
}

fn blake2(set: &VersionSet) -> Result<Module> {
    let lines = lines_of_rfc(set, "rfc7693")?;
    let mut found = Vec::new();
    for round in 0..10 {
        let head = format!("SIGMA[{round}] |");
        let own =
            lines.iter().find_map(|line| line.strip_prefix(&head)).with_context(|| format!("no `{head}`"))?;
        let own = numbers(own.trim_end_matches('|'), 10).context("not numbers")?;
        let mut sorted = own.clone();
        sorted.sort_unstable();
        ensure!(sorted == (0..16).collect::<Vec<u32>>(), "SIGMA[{round}] is no permutation");
        found.extend(own);
    }
    let tables = vec![table(
        "sigma",
        "RFC 7693, 2.7",
        "SIGMA: which word of the block each half of a G takes, for ten rounds",
        Kind::Numbers,
        found,
    )];
    Ok(Module { name: "Blake2", cited: "RFC 7693", title: "The table of BLAKE2", tables })
}

fn ripemd(set: &VersionSet) -> Result<Module> {
    let lines = lines(set, "ripemd160", "A")?;
    let own = "RIPEMD-160, A";
    let start =
        lines.iter().position(|line| line.starts_with("initial value")).context("no initial value")?;
    // `h_0 = 67452301x; h_1 = EFCDAB89x;`
    let first: Vec<u32> = words(&lines[start..start + 3]);
    ensure!(first.len() == 5, "{} initial words of RIPEMD-160", first.len());
    let tables = vec![
        table("initial", own, "The initial value", Kind::Words32, first),
        table(
            "k",
            own,
            "The constants of the left line, one for each round",
            Kind::Words32,
            constants(&lines, "K")?,
        ),
        table("k'", own, "The constants of the right line", Kind::Words32, constants(&lines, "K^′")?),
        table(
            "r",
            own,
            "Which word of the block each step of the left line takes",
            Kind::Numbers,
            steps(&lines, "r")?,
        ),
        table(
            "r'",
            own,
            "Which word each step of the right line takes",
            Kind::Numbers,
            steps(&lines, "r^′")?,
        ),
        table("s", own, "How far each step of the left line rotates", Kind::Numbers, steps(&lines, "s")?),
        table("s'", own, "How far each step of the right line rotates", Kind::Numbers, steps(&lines, "s^′")?),
    ];
    Ok(Module {
        name: "Ripemd160",
        cited: "the paper of RIPEMD-160",
        title: "The tables of RIPEMD-160",
        tables,
    })
}

fn sm3(set: &VersionSet) -> Result<Module> {
    let first = words(&lines(set, "sm3", "4.1")?);
    let constants = words(&lines(set, "sm3", "4.2")?);
    ensure!(first.len() == 8 && constants.len() == 2, "{} and {} words of SM3", first.len(), constants.len());
    let tables = vec![
        table("initial", "GB/T 32905-2016, 4.1", "The initial value", Kind::Words32, first),
        table(
            "constants",
            "GB/T 32905-2016, 4.2",
            "The constants of the first 16 rounds and of the 48 others",
            Kind::Words32,
            constants,
        ),
    ];
    Ok(Module { name: "Sm3", cited: "GB/T 32905-2016", title: "The constants of SM3", tables })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(text: &str) -> Vec<String> {
        text.lines().map(|line| line.trim().to_string()).collect()
    }

    /// spec 063 FR19: a table whose rows have another number than they should is no table, and neither is one with a value twice.
    #[test]
    fn a_square_is_read_whole() {
        let head = "0 1 2 3 4 5 6 7 8 9 a b c d e f\n";
        let row = |r: u32, from: u32| {
            let own: Vec<String> = (0..16).map(|i| format!("{:02x}", from + i)).collect();
            format!("{:02x}: {}\n", 16 * r, own.join(" "))
        };
        let whole: String = (0..16).map(|r| row(r, 16 * r)).collect();
        assert_eq!(square(&of(&(head.to_string() + &whole)), 16).unwrap(), (0..256).collect::<Vec<u32>>());
        let missing: String = (0..16).filter(|r| *r != 7).map(|r| row(r, 16 * r)).collect();
        assert!(square(&of(&(head.to_string() + &missing)), 16).is_err());
        let twice: String = (0..16).map(|r| row(r, if r == 7 { 0 } else { 16 * r })).collect();
        assert!(square(&of(&(head.to_string() + &twice)), 16).is_err());
        assert!(square(&of(&whole), 16).is_err());
    }

    /// spec 063 FR19: what stands between rows of numbers, and a row too long, stop the reader.
    #[test]
    fn rows_are_numbers_only() {
        assert_eq!(rows(&of("1 2 3\n4 5 6\nand so on"), 6).unwrap(), [1, 2, 3, 4, 5, 6]);
        assert!(rows(&of("1 2 3\nand\n4 5 6"), 6).is_err());
        assert!(rows(&of("1 2 3\n4 5 6 7"), 6).is_err());
        assert!(rows(&of("1 2 3"), 6).is_err());
    }
}
