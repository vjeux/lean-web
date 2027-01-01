#![forbid(unsafe_code)]
//! `fonts-tables`: the structures and the tables of numbers of the OpenType specification, as Lean (spec 064 FR23; spec 003 FR8).
//!
//! - `take` writes the rows of the pages in `external/opentype/` into `spec-data/opentype/<version>/`, and those of the tables of WOFF 2.0 and Incremental Font Transfer into
//!   `spec-data/woff2/` and `spec-data/ift/`.
//! - `gen` makes the modules from these rows, and from what the pages say in prose, which is in `prose.txt` by hand; and one from the
//!   tables of Adobe's notes on CFF, whose rows are in `spec-data/cff/`.
//! - `gen --check` compares the modules with what `gen` writes, and where the pages are there, the rows with those that `take` finds.
//!
//! The suites `fonts/structures` and `fonts/values` compare what the modules say with the pages again.

mod data;
mod ift;
mod languages;
mod lean;
mod lists;
mod model;
mod notes;
mod prose;
mod rows;
mod subtags;
mod woff;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use fonts_pages::Page;
use versions::{DEFAULT_SET, Versions};

use crate::data::{Tables, tables};

/// Where the modules are, and where the rows are by the version of the pages, both from the root of the repository.
const OUT: &str = "subprojects/fonts/lean/Fonts/Gen/";
const ROWS: &str = "subprojects/fonts/spec-data/opentype/";
const NOTES: &str = "subprojects/fonts/spec-data/cff/";

/// The files of the rows.
const STRUCTURES: &str = "structures.txt";
const NUMBERS: &str = "numbers.txt";
const LISTS: &str = "lists.txt";
/// The rows of WOFF 2.0, by its version.
const WOFF2: &str = "subprojects/fonts/spec-data/woff2";
const WOFF2_ROWS: &str = "woff2.txt";
/// And those of Incremental Font Transfer.
const IFT: &str = "subprojects/fonts/spec-data/ift";
const IFT_ROWS: &str = "ift.txt";

/// The codes of languages, by the version of Unicode's locale data.
const CLDR: &str = "subprojects/fonts/spec-data/cldr";
const LANGUAGES: &str = "languages.txt";
/// The subtags of languages, by the date of IANA's registry.
const SUBTAGS: &str = "subprojects/fonts/spec-data/language-subtags";
const SUBTAG_ROWS: &str = "subtags.txt";
/// The data files of the Universal Shaping Engine.
const OVERRIDES: &str = "subprojects/fonts/spec-data/use/18.0";

const PROSE: &str = include_str!("prose.txt");

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(Path::new("."), &arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("fonts-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command for the repository with this root; `false` when it found something wrong.
fn run(root: &Path, arguments: &[&str]) -> Result<bool> {
    let versions = Versions::load(root)?;
    let set = versions.set(DEFAULT_SET)?;
    // The pages are in no repository, and a build does without them. The rows are.
    let pages = set.if_there("opentype")?;
    let out = root.join(OUT);
    let rows = root.join(ROWS).join(set.version("opentype")?);
    let notes = root.join(NOTES).join(set.version("cff")?);
    let woff_rows = root.join(WOFF2).join(set.version("woff2")?);
    let ift_rows = root.join(IFT).join(set.version("ift")?);
    let cldr_rows = root.join(CLDR).join(set.version("cldr")?);
    let cldr_taken = || -> Result<Option<Files>> {
        let Some(cldr) = set.if_there("cldr")? else { return Ok(None) };
        let rows =
            languages::take(&text_of(&cldr, languages::METADATA)?, &text_of(&cldr, languages::LIKELY)?)?;
        Ok(Some(vec![(LANGUAGES.to_string(), rows)]))
    };
    let subtag_rows = root.join(SUBTAGS).join(set.version("language-subtags")?);
    let subtags_taken = || -> Result<Option<Files>> {
        let Some(registry) = set.if_there("language-subtags")? else { return Ok(None) };
        Ok(Some(vec![(SUBTAG_ROWS.to_string(), subtags::take(&text_of(&registry, subtags::REGISTRY)?)?)]))
    };
    let made = || -> Result<Files> {
        let mut modules = modules(&read(&rows, STRUCTURES)?, &read(&rows, NUMBERS)?, PROSE)?;
        let of = |name: &str| read(&notes, &format!("{name}.txt"));
        modules.push(("CffNotes.lean".to_string(), notes::module(&of(notes::CFF)?, &of(notes::TYPE_2)?)?));
        let path = rows.join(LISTS);
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        modules.extend(lists::modules(&lists::lists(&text)?)?);
        modules.push(lists::overrides(&root.join(OVERRIDES))?);
        modules.push(("Languages.lean".to_string(), languages::module(&text_of(&cldr_rows, LANGUAGES)?)?));
        modules.push(("Subtags.lean".to_string(), subtags::module(&text_of(&subtag_rows, SUBTAG_ROWS)?)?));
        let woff = woff_rows.join(WOFF2_ROWS);
        let woff = std::fs::read_to_string(&woff).with_context(|| format!("reading {}", woff.display()))?;
        modules.push(("Woff.lean".to_string(), woff::module(&woff)?));
        let ift = ift_rows.join(IFT_ROWS);
        let ift = std::fs::read_to_string(&ift).with_context(|| format!("reading {}", ift.display()))?;
        modules.push(("Incremental.lean".to_string(), ift::module(&ift)?));
        Ok(modules)
    };
    match arguments {
        ["take"] => {
            write(&rows, &taken(&fonts_pages::pages(&set.directory("opentype")?)?)?)?;
            if let Some(woff) = set.if_there("woff2")? {
                write(&woff_rows, &page_taken(&woff, WOFF2_ROWS, woff::take)?)?;
            }
            if let Some(ift) = set.if_there("ift")? {
                write(&ift_rows, &page_taken(&ift, IFT_ROWS, ift::take)?)?;
            }
            if let Some(rows) = cldr_taken()? {
                write(&cldr_rows, &rows)?;
            }
            if let Some(rows) = subtags_taken()? {
                write(&subtag_rows, &rows)?;
            }
            Ok(true)
        }
        ["gen"] => {
            println!("fonts-tables: {}", generated::write(&out, &generated::files(made()?)?)?);
            Ok(true)
        }
        ["gen", "--check"] => {
            let mut is_good = generated::is_right(&out, &generated::files(made()?)?)?;
            if let Some(pages) = pages {
                is_good &= is_written(&rows, &taken(&fonts_pages::pages(&pages)?)?);
            } else {
                // Their server has only the newest ones.
                println!("fonts-tables: NOT COMPARED: the pages of OpenType are not there");
            }
            if let Some(woff) = set.if_there("woff2")? {
                is_good &= is_written(&woff_rows, &page_taken(&woff, WOFF2_ROWS, woff::take)?);
            }
            if let Some(ift) = set.if_there("ift")? {
                is_good &= is_written(&ift_rows, &page_taken(&ift, IFT_ROWS, ift::take)?);
            }
            if let Some(rows) = cldr_taken()? {
                is_good &= is_written(&cldr_rows, &rows);
            }
            if let Some(rows) = subtags_taken()? {
                is_good &= is_written(&subtag_rows, &rows);
            } else {
                // IANA's server has only the newest one.
                println!("fonts-tables: NOT COMPARED: the registry of subtags is not there");
            }
            Ok(is_good)
        }
        _ => bail!("the commands are `fonts-tables take` and `fonts-tables gen [--check]`"),
    }
}

/// What `take` finds in a text that is one page, as the file with its rows.
fn page_taken(directory: &Path, name: &str, take: fn(&str) -> Result<String>) -> Result<Files> {
    let path = directory.join("spec.html");
    let page = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    Ok(vec![(name.to_string(), take(&page)?)])
}

/// Files by their names, each with its text.
type Files = Vec<(String, String)>;

fn write(directory: &Path, files: &Files) -> Result<()> {
    std::fs::create_dir_all(directory)?;
    for (name, text) in files {
        let path = directory.join(name);
        std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
    }
    Ok(())
}

/// Whether the rows are what `take` writes. Each file that isn't is named.
fn is_written(directory: &Path, files: &Files) -> bool {
    let mut is_good = true;
    for (name, text) in files {
        let path = directory.join(name);
        if !std::fs::read_to_string(&path).is_ok_and(|written| written == *text) {
            eprintln!("{} is not what `fonts-tables take` writes", path.display());
            is_good = false;
        }
    }
    is_good
}

fn read(directory: &Path, name: &str) -> Result<Tables> {
    tables(&text_of(directory, name)?).with_context(|| directory.join(name).display().to_string())
}

fn text_of(directory: &Path, name: &str) -> Result<String> {
    let path = directory.join(name);
    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
}

/// The files with the rows of the pages.
fn taken(pages: &[Page]) -> Result<Files> {
    let of = |name: &str, own: rows::InOrder| {
        let text = data::text(&own);
        // A cell can have the marks of the file in it.
        ensure!(
            tables(&text)? == own.into_iter().collect::<Tables>(),
            "{name} would not say what the pages say"
        );
        Ok((name.to_string(), text))
    };
    let lists = lists::of_pages(pages)?;
    let text = lists::text(&lists);
    ensure!(lists::lists(&text)? == lists, "{LISTS} would not say what the pages say");
    let lists = (LISTS.to_string(), text);
    Ok(vec![of(STRUCTURES, rows::of_structures(pages))?, of(NUMBERS, rows::of_numbers(pages))?, lists])
}

/// The modules, by their names, from the rows of the pages and from what is said of them by hand.
fn modules(structures: &Tables, numbers: &Tables, prose: &str) -> Result<Files> {
    let all = model::library(&prose::prose(prose)?, structures, numbers)?;
    let own = all.iter().filter(|own| !own.items.is_empty());
    let mut modules: Vec<_> = own.map(|own| (format!("{}.lean", own.name), lean::module(own))).collect();
    modules.push(("Numbers.lean".to_string(), lean::numbers(&all)));
    modules.push(("Index.lean".to_string(), lean::index(&all)));
    Ok(modules)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: a build needs the rows, and no pages: these are in no repository, and their server may have others by then. Who asks
    /// for the rows again is told that they are not there.
    #[test]
    fn a_build_needs_no_pages() {
        let own = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        let root = std::env::temp_dir().join(format!("lean-web-fonts-tables-{}", std::process::id()));
        let copy = |path: &Path| {
            std::fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
            std::fs::copy(own.join(path), root.join(path)).unwrap();
        };
        let versions = Versions::load(&own).unwrap();
        let set = versions.set(DEFAULT_SET).unwrap();
        for file in ["external.toml", "versions.toml"] {
            copy(Path::new(file));
        }
        for (rows, files) in [
            (Path::new(ROWS).join(set.version("opentype").unwrap()), &[STRUCTURES, NUMBERS, LISTS][..]),
            (Path::new(NOTES).join(set.version("cff").unwrap()), &["5176.txt", "5177.txt"]),
            (Path::new(WOFF2).join(set.version("woff2").unwrap()), &[WOFF2_ROWS]),
            (Path::new(IFT).join(set.version("ift").unwrap()), &[IFT_ROWS]),
            (Path::new(OVERRIDES).to_path_buf(), &lists::OVERRIDES.map(|(file, _)| file)),
            (Path::new(CLDR).join(set.version("cldr").unwrap()), &[LANGUAGES]),
            (Path::new(SUBTAGS).join(set.version("language-subtags").unwrap()), &[SUBTAG_ROWS]),
        ] {
            files.iter().for_each(|file| copy(&rows.join(file)));
        }
        let ran = [&["gen"][..], &["gen", "--check"], &["take"]].map(|command| run(&root, command));
        let modules = std::fs::read_dir(root.join(OUT)).unwrap().count();
        std::fs::remove_dir_all(&root).unwrap();
        assert!(ran[0].as_ref().is_ok_and(|done| *done) && ran[1].as_ref().is_ok_and(|done| *done));
        assert!(modules > 30, "{modules}");
        assert!(ran[2].as_ref().unwrap_err().to_string().contains("is not fetched"));
    }

    const PAGE: &str = "# aaaa\n\n*Header, version 1.0*\n\n| Type | Name | Description |\n|---|---|---|\n\
        | uint16 | majorVersion | Major version, = 1. |\n| uint16 | minorVersion |  |\n| uint16 | setCount |  |\n\
        | Offset16 | setOffsets[setCount] | Offsets to Set tables, from beginning of aaaa table. |\n\n\
        *Header, version 1.1*\n\n| Type | Name | Description |\n|---|---|---|\n\
        | uint16 | majorVersion | Major version, = 1. |\n| uint16 | minorVersion |  |\n| uint16 | setCount |  |\n\
        | Offset16 | setOffsets[setCount] | Offsets to Set tables, from beginning of aaaa table. |\n\
        | Offset32 | dataOffset | Offset to the data, from beginning of aaaa table (may be NULL). |\n\n\
        *SetFormat1 table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | format |  |\n\
        | EntryRecord | entries[count] |  |\n\n\
        *SetFormat2 table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | format |  |\n| Tag | (reserved) |  |\n\n\
        *EntryRecord*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | flags |  |\n\
        | Offset16 | entryOffset | Offset to Entry table, from beginning of the Set table. |\n\n\
        *Entry table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint8 | end |  |\n\n\
        ## Flags\n\n| Mask | Name |\n|---|---|\n| 0x01 | Is wide |\n| 0xFE | Reserved |\n";

    const SAID: &str = "module Aaaa in Fonts.Aaaa\n> # A table\nwords \"data\" = \"data\"\n\n\
        aaaa | Header, version 1.0\naaaa | Header, version 1.1\n  name Header\n  > The start.\n\n\
        formats Set by uint16\n  > A set.\n\n\
        aaaa | SetFormat1 table\n  > One kind.\n  entries count length / 4\n\naaaa | SetFormat2 table\n\n\
        aaaa | EntryRecord\n  entryOffset if flags = 1\n  flags > What it has.\n\naaaa | Entry table\n\n\
        aaaa | Flags\n  numbers Flag\n  0x01 > In both directions.\n";

    const MODULE: &str = r#"
record Entry in "aaaa" "Entry table" where
  end_ "end" : uint8

record EntryRecord (table : Bytes) in "aaaa" "EntryRecord" where
  /-- What it has. -/
  flags : uint16
  entryOffset : Offset16 → Entry from table if (flags = 1)

/-- One kind. -/
record SetFormat1 (length : Nat) in "aaaa" "SetFormat1 table" where
  format : uint16
  entries "entries[count]" : EntryRecord(here)[length / 4]

record SetFormat2 in "aaaa" "SetFormat2 table" where
  format : uint16
  reserved "(reserved)" : Tag

/-- A set. -/
variants Set (length : Nat) by uint16 where
  | 1 => format1 : SetFormat1(length)
  | 2 => format2 : SetFormat2

/-- The start. -/
record Header (length : Nat) in "aaaa" "Header, version 1.0" to setOffsets,
    "aaaa" "Header, version 1.1" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  setCount : uint16
  setOffsets : Offset16[setCount] → Set(length)
  dataOffset : Offset32 → "data" if (minorVersion ≥ 1)

end Fonts.Aaaa
"#;

    fn written(page: &str, said: &str) -> Result<Files> {
        let taken = taken(&[fonts_pages::page("aaaa", page)])?;
        modules(&tables(&taken[0].1)?, &tables(&taken[1].1)?, said)
    }

    /// spec 064 FR23: what a page has of structures and of numbers is Lean with what is said by hand: an offset with its target and its
    /// start, what a structure needs of the one that it is in, the fields of a later version, formats by their names, and names that Lean
    /// has for itself.
    #[test]
    fn pages_become_lean() {
        let modules = written(PAGE, SAID).unwrap();
        let of =
            |name: &str| modules.iter().find(|(own, _)| own == name).map(|(_, text)| text.as_str()).unwrap();
        let own = of("Aaaa.lean").split_once("namespace Fonts.Aaaa\n").unwrap().1;
        assert_eq!(own, MODULE);
        let numbers = of("Numbers.lean").split_once("namespace Fonts.Aaaa\n").unwrap().1;
        assert_eq!(
            numbers,
            "\ntable_of Flag in \"aaaa\" \"Flags\" where\n  /-- In both directions. -/\n  isWide \"Is wide\" := 0x01\n  \
             reserved \"Reserved\" := 0xFE\n\nend Fonts.Aaaa\n"
        );
        let index = of("Index.lean");
        assert_eq!(index.matches(".layouts").count(), 5);
        assert_eq!(index.matches("Fonts.Aaaa.Flag.tables").count(), 1);
    }

    /// spec 064 FR23: a page whose words would be read as something else is refused, and is no reason to write a wrong file.
    #[test]
    fn what_the_rows_can_not_say_is_refused() {
        let page = "# a\n\n| Value | Name |\n|---|---|\n| 1 | left \\| right |\n";
        assert!(taken(&[fonts_pages::page("aaaa", page)]).is_err());
        assert!(taken(&[fonts_pages::page("aaaa", &page.replace(" \\| ", " or "))]).is_ok());
    }

    /// spec 064 FR23: nothing is left out without a word, and nothing is guessed: a structure or a table of numbers that nobody says anything
    /// of, words of an offset that lead to nothing known, a start that is not said to be this structure, and lines that say nothing.
    #[test]
    fn what_is_not_said_is_refused() {
        let refused = |page: &str, said: &str| format!("{:#}", written(page, said).unwrap_err());
        for (from, to, why) in [
            ("aaaa | Entry table\n\n", "", "says nothing of aaaa | Entry table"),
            ("words \"data\" = \"data\"\n", "", "`data` is nothing known here"),
            ("aaaa | Entry table", "aaaa | Entry", "Entry"),
            ("  entries count", "  entry count", "no field `entry`"),
            ("  0x01 > In both", "  0x02 > In both", "no row `0x02`"),
            (
                "entryOffset if flags",
                "entryOffset when flags",
                "`when` is nothing that can be said of a field",
            ),
        ] {
            assert_eq!(SAID.matches(from).count(), 1, "{from}");
            let why_not = refused(PAGE, &SAID.replace(from, to));
            assert!(why_not.contains(why), "{from}: {why_not}");
        }
        let other = PAGE.replace(
            "Offsets to Set tables, from beginning of aaaa table",
            "Offsets to Set tables, from beginning of bbbb table",
        );
        assert!(refused(&other, SAID).contains("counts from `bbbb table`, which is not said to be this"));
        // A record is a part of a table, and only the page or `prose.txt` can say from which of the two its offsets count.
        for says in ["Offset to Entry table.", "Offset to Entry table, from beginning of table."] {
            let other = PAGE.replace("Offset to Entry table, from beginning of the Set table.", says);
            let why = "is in a record, and nobody says from where it counts";
            assert!(refused(&other, SAID).contains(why), "{}", refused(&other, SAID));
            let said = SAID.replace(
                "  entryOffset if flags = 1\n",
                "  entryOffset if flags = 1\n  entryOffset from table\n",
            );
            assert_eq!(written(&other, &said).unwrap(), written(PAGE, SAID).unwrap());
        }
        // An offset is a number for its reader only where that is said.
        let other = PAGE.replace("Offset to Entry table, from beginning of the Set table.", "Where it is.");
        assert!(refused(&other, SAID).contains("is an offset, and nobody says where it leads"));
        let said =
            SAID.replace("  entryOffset if flags = 1\n", "  entryOffset if flags = 1\n  entryOffset apart\n");
        assert!(written(&other, &said).unwrap()[0].1.contains("  entryOffset : Offset16 if (flags = 1)\n"));
        for (says, why) in [
            ("Major version of the table.", "nobody says which `majorVersion` of Header is known"),
            ("0x0001000g for version 1.0", "nobody says which `majorVersion` of Header is known"),
        ] {
            assert!(refused(&PAGE.replace("Major version, = 1.", says), SAID).contains(why));
        }
    }
}
