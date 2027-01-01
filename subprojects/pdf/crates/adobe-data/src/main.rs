#![forbid(unsafe_code)]
//! The data of Adobe that ISO 32000-2 refers to, as Lean (spec 070 FR10, FR11): the predefined CMaps with the characters of their collections (`cmaps.rs`), the
//! Adobe Glyph List and that of ITC Zapf Dingbats, by which the name of a glyph is a
//! character (9.10.2), and how wide the glyphs of the 14 standard fonts are, which a viewer has to have (9.6.2.2).
//!
//! What the standard leaves to whoever knows languages is Unicode's, from its Common Locale Data: the letters by which a list is numbered (table 382), and which
//! languages are read from right to left (13.7.2.2.6).
//!
//! `adobe-data gen [--check]` writes `Pdf.Adobe.Gen`, or says what of it is another one.

mod cmaps;
mod languages;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use versions::{DEFAULT_SET, Versions};

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/pdf/lean/Pdf/Adobe/Gen";

const GLYPHS: &str = "adobe-glyph-list";
const METRICS: &str = "adobe-core14-metrics";
const MAPS: &str = "cmap-resources";
const UNICODE: &str = "mapping-resources-pdf";
const LOCALES: &str = "cldr";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("adobe-data: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    match arguments {
        ["gen"] => {
            println!("{OUT}: {}", generated::write(Path::new(OUT), &made()?)?);
            Ok(true)
        }
        ["gen", "--check"] => generated::is_right(Path::new(OUT), &made()?),
        _ => bail!("the command is `gen [--check]`"),
    }
}

fn made() -> Result<generated::Files> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let read =
        |path: &Path| std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()));
    let glyphs = set.directory(GLYPHS)?;
    let lists = module(&read(&glyphs.join("glyphlist.txt"))?, &read(&glyphs.join("zapfdingbats.txt"))?)?;
    let mut fonts = Vec::new();
    for entry in std::fs::read_dir(set.directory(METRICS)?)? {
        let path = entry?.path();
        if path.extension().is_some_and(|extension| extension == "afm") {
            fonts.push(Font::read(&read(&path)?).with_context(|| path.display().to_string())?);
        }
    }
    fonts.sort_by(|a, b| a.name.cmp(&b.name));
    ensure!(fonts.len() == 14, "{} fonts, and not 14", fonts.len());
    let notice = notice_of(&read(&set.directory(METRICS)?.join("MustRead.html"))?)?;
    let mut modules = cmaps::modules(&set.directory(MAPS)?, &set.directory(UNICODE)?)?;
    modules.push(("Glyphs.lean".to_string(), lists));
    modules.push(("Metrics.lean".to_string(), metrics(&fonts, &notice)?));
    modules.push((
        "Languages.lean".to_string(),
        languages::module(&set.directory(LOCALES)?, set.version(LOCALES)?)?,
    ));
    generated::files(modules)
}

/// What the page that comes with the metrics says of them: it is the only sentence in it.
fn notice_of(page: &str) -> Result<String> {
    let start = page.find("This file and the 14").context("no notice about the metrics")?;
    let end = page[start..].find('<').context("a notice without an end")?;
    Ok(page[start..start + end].trim().to_string())
}

/// One of the 14 fonts: its name, who has the right to it, how high and how low its letters go, and how wide each glyph is, by name.
#[derive(Debug)]
struct Font {
    name: String,
    copyright: String,
    ascender: i32,
    descender: i32,
    widths: BTreeMap<String, u32>,
}

impl Font {
    /// From the file format of Adobe's font metrics: a key and its value in each line.
    fn read(text: &str) -> Result<Font> {
        let field = |key: &str| {
            text.lines().find_map(|line| line.trim().strip_prefix(key)).map(str::trim).map(str::to_string)
        };
        // Symbol and ITC Zapf Dingbats have no letters whose height one could say.
        let height = |key: &str| field(key).map_or(Ok(0), |text| text.parse());
        let mut widths = BTreeMap::new();
        for line in text.lines().map(str::trim).filter(|line| line.starts_with("C ")) {
            let part = |key: &str| {
                line.split(';')
                    .find_map(|part| part.trim().strip_prefix(key))
                    .map(str::trim)
                    .context(key.to_string())
            };
            let name = part("N ")?.to_string();
            ensure!(widths.insert(name.clone(), part("WX ")?.parse()?).is_none(), "`{name}` is there twice");
        }
        ensure!(!widths.is_empty(), "no glyphs");
        Ok(Font {
            name: field("FontName ").context("no name")?,
            copyright: field("Comment Copyright").context("no copyright")?,
            ascender: height("Ascender ")?,
            descender: height("Descender ")?,
            widths,
        })
    }
}

/// The module of the fonts. Twelve of them have the same glyphs, so each set of names stands there once, and a font has the widths in that order.
fn metrics(fonts: &[Font], notice: &str) -> Result<String> {
    let copyrights: BTreeSet<&str> = fonts.iter().map(|font| font.copyright.as_str()).collect();
    let copyrights: Vec<String> = copyrights.into_iter().map(|own| format!("Copyright {own}")).collect();
    let mut sets: Vec<Vec<&String>> = Vec::new();
    let mut of_fonts = Vec::new();
    for font in fonts {
        let names: Vec<&String> = font.widths.keys().collect();
        let set = sets.iter().position(|set| *set == names).unwrap_or_else(|| {
            sets.push(names);
            sets.len() - 1
        });
        let widths: Vec<String> = font.widths.values().map(u32::to_string).collect();
        of_fonts.push(format!(
            "  {{ name := {:?}, ascender := {}, descender := {}, names := glyphs{}, widths := [\n    {}] }}",
            font.name,
            font.ascender,
            font.descender,
            set + 1,
            lines(&widths, ", ").join("\n    ").replace(" \n", "\n")
        ));
    }
    ensure!(sets.len() == 3, "{} sets of glyphs, and not 3", sets.len());
    let sets: Vec<String> = sets
        .iter()
        .enumerate()
        .map(|(i, set)| {
            let names: Vec<String> = set.iter().map(ToString::to_string).collect();
            format!(
                "/-- The names of {} glyphs. -/\ndef glyphs{} : String := {}\n",
                set.len(),
                i + 1,
                wrapped(&names, " ")
            )
        })
        .collect();
    Ok(format!(
        "-- Written by `adobe-data gen` from Adobe's metrics of the 14 standard fonts, and not by hand.\n\n/-!\n# The metrics of the 14 standard fonts\n\n\
         The names of the glyphs, with spaces between them, and how wide each is, in thousandths of the size. Kerning and the boxes of the glyphs are left out.\n\n\
         {}\n\n{notice}\n-/\n\nnamespace Pdf.Adobe.Gen\n\n/-- One of the fonts: how high and how low its letters go, and the widths of its glyphs in the order of their names. -/\n\
         structure StandardFont where\n  name : String\n  ascender : Int\n  descender : Int\n  names : String\n  widths : List Nat\n\n{}\n\
         /-- The fonts by their names. -/\ndef standardFonts : List StandardFont := [\n{}]\n\nend Pdf.Adobe.Gen\n",
        copyrights.join("\n"),
        sets.join("\n"),
        of_fonts.join(",\n")
    ))
}

/// So wide is a line of what is written.
const WIDEST: usize = 140;

/// Words with something between them, in as many lines as it takes.
fn lines(words: &[String], between: &str) -> Vec<String> {
    let mut lines = vec![String::new()];
    for (i, word) in words.iter().enumerate() {
        let own = if i + 1 < words.len() { format!("{word}{between}") } else { word.clone() };
        if lines.last().is_some_and(|line| line.len() + own.len() + 4 > WIDEST) {
            lines.push(String::new());
        }
        lines.last_mut().expect("there is one from the beginning").push_str(&own);
    }
    lines
}

/// The same as a string of Lean: a backslash at the end of a line takes the next one, without its spaces, to the same string.
fn wrapped(words: &[String], between: &str) -> String {
    format!("\"\\\n  {}\"", lines(words, between).join("\\\n  "))
}

/// The module of both lists, with the notice that has to stay with them.
fn module(latin: &str, dingbats: &str) -> Result<String> {
    let (latin, dingbats) =
        (List::read(latin).context("glyphlist.txt")?, List::read(dingbats).context("zapfdingbats.txt")?);
    ensure!(latin.notice == dingbats.notice, "the two lists have different notices");
    Ok(format!(
        "-- Written by `adobe-data gen` from Adobe's lists of the names of glyphs, and not by hand.\n\n/-!\n# The characters of glyphs by their names\n\n\
         The Adobe Glyph List and that of ITC Zapf Dingbats: a line for each name, with the numbers of its characters in Unicode.\n\n{}\n-/\n\n\
         namespace Pdf.Adobe.Gen\n\n/-- `glyphlist.txt`, {} names. -/\ndef glyphs : String := {}\n\n/-- `zapfdingbats.txt`, {} names. -/\ndef dingbats : String := {}\n\n\
         end Pdf.Adobe.Gen\n",
        latin.notice,
        latin.names.len(),
        latin.lean(),
        dingbats.names.len(),
        dingbats.lean(),
    ))
}

/// Names with the numbers of their characters, as Adobe writes them.
#[derive(Debug)]
struct List<'a> {
    notice: String,
    names: Vec<(&'a str, &'a str)>,
}

impl List<'_> {
    fn read(text: &str) -> Result<List<'_>> {
        let comments: Vec<&str> =
            text.lines().map_while(|line| line.strip_prefix('#')).map(str::trim).collect();
        let is_rule = |line: &&str| line.len() > 9 && line.bytes().all(|byte| byte == b'-');
        let notice: Vec<&str> =
            comments.into_iter().skip_while(is_rule).take_while(|line| !is_rule(line)).collect();
        ensure!(
            notice.first().is_some_and(|line| line.starts_with("Copyright")),
            "no notice at the beginning"
        );
        let mut names = Vec::new();
        let mut known = BTreeSet::new();
        for line in text.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
            let (name, numbers) =
                line.split_once(';').with_context(|| format!("`{line}` is no name with numbers"))?;
            ensure!(name.bytes().all(|byte| byte.is_ascii_alphanumeric()), "`{name}` is no name");
            let is_number = |number: &str| number.len() == 4 && u16::from_str_radix(number, 16).is_ok();
            ensure!(numbers.split(' ').all(is_number), "`{numbers}` are no numbers of characters");
            ensure!(known.insert(name), "`{name}` is there twice");
            names.push((name, numbers));
        }
        ensure!(!names.is_empty(), "no names");
        Ok(List { notice: notice.join("\n"), names })
    }

    /// A string with a line for each name, which are together in lines of Lean.
    fn lean(&self) -> String {
        let lines: Vec<String> =
            self.names.iter().map(|(name, numbers)| format!("{name};{numbers}\\n")).collect();
        wrapped(&lines, "")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEAD: &str = "# ------------\n# Copyright somebody.\n#\n# Do.\n# ------------\n# Name: x\n#\n";

    /// spec 070 FR10: a list of glyphs is its names with their characters, and the notice that stands before them stays with it.
    #[test]
    fn lists_are_names_with_numbers() {
        let text = format!("{HEAD}A;0041\ndalet;05D3 05B2\n");
        let list = List::read(&text).unwrap();
        assert_eq!(list.notice, "Copyright somebody.\n\nDo.");
        assert_eq!(list.names, [("A", "0041"), ("dalet", "05D3 05B2")]);
        assert_eq!(list.lean(), "\"\\\n  A;0041\\ndalet;05D3 05B2\\n\"");
        let lean = module(&text, &text).unwrap();
        assert!(
            lean.contains("Copyright somebody.") && lean.contains("def dingbats : String := \"\\\n  A;0041")
        );
    }

    /// spec 070 FR11: a font of Adobe's metrics is its name and the widths of its glyphs, and what stands with them in the files stays with them.
    #[test]
    fn metrics_are_widths_by_names() {
        let of = |name: &str, glyph: &str| {
            let text = format!(
                "Comment Copyright (c) somebody\r\n\r\nFontName {name}\r\nAscender 683\r\nDescender -217\r\nC 65 ; WX 722 ; N A ; B 1 2 3 4 ;\r\nC -1 ; WX 250 ; N {glyph} ; B 0 0 0 0 ;\r\n"
            );
            Font::read(&text).unwrap()
        };
        let own = [of("One", "a"), of("Two", "b"), of("Three", "c"), of("Four", "a")];
        assert_eq!((own[0].ascender, own[0].descender, own[0].widths["a"]), (683, -217, 250));
        let lean = metrics(&own, "Do as it says.").unwrap();
        assert!(lean.contains("Copyright (c) somebody\n\nDo as it says."));
        assert!(lean.contains("def glyphs1 : String := \"\\\n  A a\""));
        assert!(lean.contains("name := \"Four\", ascender := 683, descender := -217, names := glyphs1, widths := [\n    722, 250] }]"));
        assert!(metrics(&own[..2], "").is_err());
        assert!(Font::read("FontName X\n").is_err());
        assert_eq!(
            notice_of("<td>This file and the 14 fonts. <font>").unwrap(),
            "This file and the 14 fonts."
        );
    }

    /// spec 070 FR10: what is no list is refused: a line without a number, a name twice, and a file without its notice.
    #[test]
    fn what_is_no_list_is_refused() {
        for wrong in ["A\n", "A;41\n", "A;0041\nA;0042\n", "A b;0041\n", ""] {
            assert!(List::read(&format!("{HEAD}{wrong}")).is_err(), "{wrong}");
        }
        assert!(List::read("A;0041\n").unwrap_err().to_string().contains("no notice"));
    }
}
