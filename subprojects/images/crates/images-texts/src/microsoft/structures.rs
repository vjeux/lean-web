//! The structures at the beginning of a bitmap file: the members as Microsoft's pages name them, one after the other, with the types that the header gives them, the numbers of the values that the
//! pages name, and how many bytes a row has.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;

use super::header::{Header, Structure};
use crate::lean::{Module, comment, quoted};
use crate::table::Table;

/// The structures, each behind those that it has inside.
const STRUCTURES: [&str; 9] = [
    "BITMAPFILEHEADER",
    "BITMAPCOREHEADER",
    "BITMAPINFOHEADER",
    "CIEXYZ",
    "CIEXYZTRIPLE",
    "BITMAPV4HEADER",
    "BITMAPV5HEADER",
    "RGBQUAD",
    "RGBTRIPLE",
];

/// The values of a member: the name of the type in Lean, what it is, and the tables that list them: the first one has all of them, and another one has no others.
const VALUES: [(&str, &str, &[&str]); 3] = [
    (
        "Compression",
        "How the pixels stand in the file.",
        &[
            "BITMAPINFOHEADER.biCompression",
            "BITMAPV4HEADER.bV4V4Compression",
            "BITMAPV5HEADER.bV5Compression",
        ],
    ),
    (
        "ColorSpace",
        "Which colors the numbers mean.",
        &["BITMAPV5HEADER.bV5CSType", "BITMAPV4HEADER.bV4CSType", "LOGCOLORSPACEA.lcsCSType"],
    ),
    (
        "Intent",
        "What to do with colors that a screen does not have.",
        &["BITMAPV5HEADER.bV5Intent", "LOGCOLORSPACEA.lcsIntent"],
    ),
];

/// The tables with the numbers of bits that a pixel can have.
const BIT_COUNTS: [&str; 3] =
    ["BITMAPINFOHEADER.biBitCount", "BITMAPV4HEADER.bV4BitCount", "BITMAPV5HEADER.bV5BitCount"];

/// The titles that tables of values have: the ICC's names stand in two of them.
const TITLES: [&[&str]; 3] = [&["Value"], &["Value", "Intent", "ICC name"], &["Value", "Intent", "ICC Name"]];

/// The rows below the titles of the table in a section, whose first column has values. What each means stands in the paragraphs behind the table.
fn values(text: &mut Reading, section: &str) -> Result<Vec<Vec<String>>> {
    let table = Table::read(&text.example(&format!("§{section}"), "+---+")?)?;
    let (titles, rows) = table.rows.split_first().context("a table has rows")?;
    ensure!(
        titles.is_title && TITLES.contains(&titles.texts().as_slice()),
        "the table of {section} has the titles {:?}",
        titles.texts()
    );
    // A long name is cut into two lines.
    let row = |cells: Vec<&str>| {
        cells
            .iter()
            .enumerate()
            .map(|(i, cell)| if i == 0 { cell.replace(' ', "") } else { (*cell).to_string() })
            .collect()
    };
    Ok(rows.iter().map(|own| row(own.texts())).collect())
}

fn first(rows: &[Vec<String>]) -> Vec<String> {
    rows.iter().map(|row| row[0].clone()).collect()
}

/// Code without the spaces in it.
fn dense(code: &str) -> String {
    code.split_whitespace().collect()
}

/// `stride = ((((biWidth * biBitCount) + 31) & ~31) >> 3);` as Lean, on numbers with 64 bits.
fn formula(line: &str, name: &str) -> Result<String> {
    let value = line
        .strip_prefix(name)
        .and_then(|own| own.strip_prefix(" = "))
        .and_then(|own| own.strip_suffix(';'))
        .with_context(|| format!("`{line}` does not say what `{name}` is"))?;
    ensure!(
        value.chars().all(|c| c.is_ascii_alphanumeric() || "()*+&~>- ".contains(c)),
        "`{value}` has other operators"
    );
    Ok(value.replace('&', "&&&").replace('~', "~~~").replace(">>", ">>>"))
}

/// What the pages show in code: where the table of colors begins, that it does so behind the header, and how many bytes a row has.
fn code(text: &mut Reading, header: &Header, out: &mut Module) -> Result<()> {
    let core = text.example("§BITMAPCOREHEADER.remarks", "pColor")?.text();
    ensure!(
        dense(&core) == "pColor=((LPBYTE)pBitmapCoreInfo+(WORD)(pBitmapCoreInfo->bcSize))",
        "the table begins elsewhere: {core}"
    );
    let info = text.example("§BITMAPINFOHEADER.remarks", "pColor")?.text();
    ensure!(
        dense(&info) == "pColor=((LPSTR)pBitmapInfo+(WORD)(pBitmapInfo->bmiHeader.biSize));",
        "the table begins elsewhere: {info}"
    );
    let whole = text.example("§BITMAPINFOHEADER.remarks", "typedef struct")?.text();
    let declared: String = header
        .structure("BITMAPINFO")?
        .members
        .iter()
        .map(|(name, of)| match of.strip_prefix('[') {
            Some(own) => format!("{}{name}[1];", own.trim_end_matches("; 1]")),
            None => format!("{of}{name};"),
        })
        .collect();
    ensure!(
        dense(&whole) == format!("typedefstructtagBITMAPINFO{{{declared}}}BITMAPINFO;"),
        "BITMAPINFO is another structure: {whole}"
    );
    let sizes = text.example("§BITMAPINFOHEADER.remarks", "stride = ")?;
    let [stride, size] = &sizes.lines[..] else { bail!("the formula has other lines: {:?}", sizes.lines) };
    out.define(
        "stride",
        &format!("How many bytes a row has, as the page has it: `{stride}`."),
        "BitVec 64 → BitVec 64 → BitVec 64",
        &format!("fun biWidth biBitCount => {}", formula(stride, "stride")?),
    );
    let size = formula(size, "biSizeImage")?;
    ensure!(size == "abs(biHeight) * stride", "the size of an image is `{size}`");
    out.define(
        "biSizeImage",
        "How many bytes all rows have.",
        "Int → Nat → Nat",
        "fun biHeight stride => biHeight.natAbs * stride",
    );
    Ok(())
}

/// A structure with its members, each with the words of its page, and how it stands in bytes.
fn structure(text: &Reading, header: &Header, name: &str, own: &Structure) -> Result<String> {
    let parts: Vec<_> = text
        .sections()
        .iter()
        .filter(|section| {
            section.name.starts_with(&format!("{name}.")) && section.title.starts_with("-field ")
        })
        .collect();
    let described: Vec<&str> =
        parts.iter().filter_map(|section| section.title.strip_prefix("-field ")).collect();
    let declared: Vec<&str> = own.members.iter().map(|(name, _)| name.as_str()).collect();
    ensure!(
        described == declared,
        "{name} has the members {declared:?}, and its page describes {described:?}"
    );
    let page = text.sections().iter().find(|section| section.name == name);
    let page = page.with_context(|| format!("{name} has no page"))?;
    let mut lean = format!("{}\nstructure {name} where\n", comment(&page.paragraphs[0].text(), 0));
    let (mut layouts, mut values) = (Vec::new(), Vec::new());
    for ((member, of), part) in own.members.iter().zip(parts) {
        let (lean_type, layout, _) = header.lean(of)?;
        lean += &format!("{}\n  {member} : {lean_type}\n", comment(&part.paragraphs[0].text(), 2));
        layouts.push(layout);
        values.push(format!("x.{member}"));
    }
    let (last, before) = layouts.split_last().context("a structure without members")?;
    let layout = before.iter().map(|own| format!(".pair ({own}) <|\n    ")).collect::<String>() + last;
    lean += &format!(
        "deriving Repr, DecidableEq, Inhabited\n\n/-- Its bytes: {}. -/\ndef {name}.layout : Layout .own {name} :=\n  .map (\n    {layout})\n    (fun ({}) => ⟨{}⟩)\n    fun x => ({})",
        header.size(name)?,
        declared.join(", "),
        declared.join(", "),
        values.join(", ")
    );
    Ok(lean)
}

pub fn module(text: &mut Reading, header: &Header) -> Result<Module> {
    let about = "What stands at the beginning of a bitmap file: the structures of Microsoft's header `wingdi.h`, whose pages say what each member is, and the numbers of the values that they name. The types of the members and the numbers are those of windows-rs 74, https://github.com/microsoft/windows-rs/blob/a57cc321bfdbac6bb98c488ba49f399da8fcb98a/metadata/win32/wingdi.rdl, which was made from that header.";
    let mut out = Module::new("Bmp.Structures", "Microsoft's pages on `wingdi.h`", about, &["Raster.Layout"]);
    for (name, about, tables) in VALUES {
        let all = tables.iter().map(|section| values(text, section)).collect::<Result<Vec<_>>>()?;
        let own = first(&all[0]);
        for (other, section) in all.iter().zip(tables) {
            ensure!(
                other.iter().all(|row| all[0].contains(row)),
                "{section} has other values for {name}: {other:?}"
            );
        }
        let mut lean = format!("/-- {about} -/\ninductive {name} where");
        own.iter().for_each(|own| lean += &format!("\n  | {own}"));
        out.put(&(lean + "\nderiving Repr, DecidableEq, Inhabited"));
        let numbers = own
            .iter()
            .map(|own| Ok(format!("\n  | .{own} => {}", header.number(own)?)))
            .collect::<Result<String>>()?;
        out.put(&format!(
            "/-- The number that a file has for it. -/\ndef {name}.number : {name} → Nat{numbers}"
        ));
        let names: Vec<String> = own.iter().map(|own| format!(".{own}")).collect();
        out.put(&format!("/-- The one with a number. -/\ndef {name}.of? (number : Nat) : Option {name} := [{}].find? (·.number = number)", names.join(", ")));
        // How the ICC calls it.
        if name == "Intent" {
            let icc: String =
                all[0].iter().map(|row| format!("\n  | .{} => {}", row[0], quoted(&row[2]))).collect();
            out.put(&format!(
                "/-- How a profile of the ICC calls it. -/\ndef Intent.icc : Intent → String{icc}"
            ));
        }
    }
    let counts =
        BIT_COUNTS.iter().map(|section| Ok(first(&values(text, section)?))).collect::<Result<Vec<_>>>()?;
    ensure!(
        counts.iter().all(|own| *own == counts[0]),
        "the tables for the bits of a pixel are different: {counts:?}"
    );
    let numbers = |counts: &[String]| format!("[{}]", counts.join(", "));
    out.define(
        "bitCounts",
        "How many bits a pixel can have. 0 is for a picture that is a JPEG or PNG file itself.",
        "List Nat",
        &numbers(&counts[0]),
    );
    let core = first(&values(text, "BITMAPCOREINFO.remarks")?);
    out.define(
        "coreBitCounts",
        "How many it can have with a `BITMAPCOREHEADER`.",
        "List Nat",
        &numbers(&core),
    );
    code(text, header, &mut out)?;
    for name in STRUCTURES {
        out.put(&structure(text, header, name, header.structure(name)?)?);
        out.define(&format!("{name}.size"), "How many they are.", "Nat", &header.size(name)?.to_string());
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18: a formula of C becomes one of Lean, and one with another name or operator is refused.
    #[test]
    fn formulas_are_read() {
        assert_eq!(formula("s = ((w + 31) & ~31) >> 3;", "s").unwrap(), "((w + 31) &&& ~~~31) >>> 3");
        assert!(
            formula("s = w | 1;", "s").is_err()
                && formula("t = w;", "s").is_err()
                && formula("s = w", "s").is_err()
        );
    }
}
