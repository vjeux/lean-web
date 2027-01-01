//! The predefined CMaps of ISO 32000-2, table 116, and the characters of their collections in Unicode (9.10.2), as Lean (spec 070 FR10). Adobe gives
//! both out as CMap files: programs in a small language, of which these use one form only. A line that is not in this form stops the reader, so that
//! nothing of a file goes by unseen.
//!
//! A map has up to 18,000 runs of codes. Each is three numbers in Lean: how far behind the one before it a run begins, how many codes it has, and the
//! character of its first one. They stand in one text, in letters: digits of the base 26, of which the last one of each number is a capital letter.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::wrapped;

/// The collections of table 116 and of 9.10.2, by their ordering, with the directory of their maps, and the names of these in the order of the table. Korea1 has
/// gone into KR, whose maps the table doesn't name. That these are all of its names is a test in Lean.
const COLLECTIONS: [(&str, &str, &[&str]); 5] = [
    (
        "GB1",
        "Adobe-GB1-6",
        &[
            "GB-EUC-H",
            "GB-EUC-V",
            "GBpc-EUC-H",
            "GBpc-EUC-V",
            "GBK-EUC-H",
            "GBK-EUC-V",
            "GBKp-EUC-H",
            "GBKp-EUC-V",
            "GBK2K-H",
            "GBK2K-V",
            "UniGB-UCS2-H",
            "UniGB-UCS2-V",
            "UniGB-UTF16-H",
            "UniGB-UTF16-V",
        ],
    ),
    (
        "CNS1",
        "Adobe-CNS1-7",
        &[
            "B5pc-H",
            "B5pc-V",
            "HKscs-B5-H",
            "HKscs-B5-V",
            "ETen-B5-H",
            "ETen-B5-V",
            "ETenms-B5-H",
            "ETenms-B5-V",
            "CNS-EUC-H",
            "CNS-EUC-V",
            "UniCNS-UCS2-H",
            "UniCNS-UCS2-V",
            "UniCNS-UTF16-H",
            "UniCNS-UTF16-V",
        ],
    ),
    (
        "Japan1",
        "Adobe-Japan1-7",
        &[
            "83pv-RKSJ-H",
            "90ms-RKSJ-H",
            "90ms-RKSJ-V",
            "90msp-RKSJ-H",
            "90msp-RKSJ-V",
            "90pv-RKSJ-H",
            "Add-RKSJ-H",
            "Add-RKSJ-V",
            "EUC-H",
            "EUC-V",
            "Ext-RKSJ-H",
            "Ext-RKSJ-V",
            "H",
            "V",
            "UniJIS-UCS2-H",
            "UniJIS-UCS2-V",
            "UniJIS-UCS2-HW-H",
            "UniJIS-UCS2-HW-V",
            "UniJIS-UTF16-H",
            "UniJIS-UTF16-V",
        ],
    ),
    (
        "Korea1",
        "Adobe-Korea1-2",
        &[
            "KSC-EUC-H",
            "KSC-EUC-V",
            "KSCms-UHC-H",
            "KSCms-UHC-V",
            "KSCms-UHC-HW-H",
            "KSCms-UHC-HW-V",
            "KSCpc-EUC-H",
            "UniKS-UCS2-H",
            "UniKS-UCS2-V",
            "UniKS-UTF16-H",
            "UniKS-UTF16-V",
        ],
    ),
    ("KR", "Adobe-KR-9", &[]),
];

/// The module of each collection, from Adobe's maps and from its lists of characters in Unicode.
pub fn modules(maps: &Path, unicode: &Path) -> Result<Vec<(String, String)>> {
    let read =
        |path: &Path| std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()));
    let notice = notice(&read(&maps.join("LICENSE.md"))?, &read(&unicode.join("LICENSE.txt"))?)?;
    let one = |(ordering, directory, names): &(&str, &str, &[&str])| {
        let own = names.iter().map(|name| {
            let path = maps.join(directory).join("CMap").join(name);
            let map = Map::read(&read(&path)?).with_context(|| path.display().to_string())?;
            ensure!(map.name == *name && map.ordering == *ordering, "`{}` of {}", map.name, map.ordering);
            Ok(map)
        });
        let own: Vec<Map> = own.collect::<Result<_>>()?;
        let path = unicode.join("pdf2unicode").join(format!("Adobe-{ordering}-UCS2"));
        let texts = Map::read(&read(&path)?).with_context(|| path.display().to_string())?;
        ensure!(texts.ordering == format!("Adobe_{}_UCS2", ordering), "`{}`", texts.ordering);
        Ok((format!("{}.lean", module_of(ordering)), module(ordering, directory, &own, &texts, &notice)?))
    };
    COLLECTIONS.iter().map(one).collect()
}

/// `Gb1` for `GB1`.
fn module_of(ordering: &str) -> String {
    ordering.chars().enumerate().map(|(i, c)| if i == 0 { c } else { c.to_ascii_lowercase() }).collect()
}

/// What has to stay with the data of both: whose they are, each with its own years, and the same terms.
fn notice(maps: &str, unicode: &str) -> Result<String> {
    let parts = |text: &str| -> Result<(String, String)> {
        let (first, rest) = text.trim().split_once('\n').context("a license of one line")?;
        ensure!(first.starts_with("Copyright "), "`{first}` is no copyright");
        Ok((first.trim().to_string(), rest.trim().replace('\r', "")))
    };
    let ((first, terms), (second, others)) = (parts(maps)?, parts(unicode)?);
    let plain = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
    ensure!(plain(&terms) == plain(&others), "the two have different terms");
    Ok(format!("{first} (the maps)\n{second} (the characters in Unicode)\n\n{terms}"))
}

/// A code: how many bytes it has, and these as a number.
type Code = (usize, u32);

/// A CMap file.
#[derive(Debug, Default)]
struct Map {
    name: String,
    ordering: String,
    is_vertical: bool,
    /// The map that it goes on from.
    base: Option<String>,
    codespace: Vec<(Code, Code)>,
    /// Codes that stand for no character, all of a range with one value.
    undefined: Vec<(Code, Code, u32)>,
    characters: BTreeMap<Code, u32>,
    texts: BTreeMap<Code, Vec<u32>>,
}

impl Map {
    fn read(text: &str) -> Result<Map> {
        let mut map = Map::default();
        let mut block: Option<(&str, usize)> = None;
        for line in text.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('%')) {
            let words: Vec<&str> = line.split_whitespace().collect();
            if let Some((kind, left)) = block {
                if line.strip_prefix("end") == Some(kind) {
                    ensure!(left == 0, "`{line}` comes {left} lines early");
                    block = None;
                } else {
                    map.mapping(kind, &words).with_context(|| format!("`{line}` in a block of `{kind}`"))?;
                    block = Some((kind, left.checked_sub(1).context("a block has more lines than it says")?));
                }
                continue;
            }
            match words[..] {
                [count, begins] if begins.starts_with("begin") && begins != "begin" => {
                    let kind = &begins["begin".len()..];
                    let count = count.parse().with_context(|| format!("`{line}`"))?;
                    // By the language 100 at most.
                    ensure!(count <= 100, "`{line}`");
                    block = Some((kind, count));
                }
                ["/Ordering", ordering, "def"] => {
                    map.ordering = ordering.trim_matches(['(', ')']).to_string();
                }
                ["/CMapName", name, "def"] => map.name = name.trim_start_matches('/').to_string(),
                ["/WMode", mode, "def"] => map.is_vertical = mode.parse::<u8>()? == 1,
                [name, "usecmap"] => map.base = Some(name.trim_start_matches('/').to_string()),
                ["/Registry", "(Adobe)", "def"]
                | ["/Supplement" | "/CMapVersion" | "/CMapType" | "/UIDOffset", _, "def"]
                | ["/XUID", .., "def"]
                | ["/CIDSystemInfo", "3", "dict", "dup", "begin"]
                | ["/CIDInit", "/ProcSet", "findresource", "begin"]
                | ["12", "dict", "begin"]
                | ["CMapName", "currentdict", "/CMap", "defineresource", "pop"]
                | ["begincmap" | "endcmap" | "end"]
                | ["end", "def"] => {}
                _ => bail!("nobody knows `{line}`"),
            }
        }
        ensure!(block.is_none() && !map.name.is_empty(), "it ends in a block, or has no name");
        Ok(map)
    }

    fn mapping(&mut self, kind: &str, words: &[&str]) -> Result<()> {
        match (kind, words) {
            ("codespacerange", [low, high]) => self.codespace.push((code(low)?, code(high)?)),
            ("notdefrange", [low, high, value]) => {
                self.undefined.push((code(low)?, code(high)?, value.parse()?));
            }
            ("cidrange", [low, high, value]) => self.add(code(low)?, code(high)?, value.parse()?)?,
            ("cidchar", [own, value]) => self.add(code(own)?, code(own)?, value.parse()?)?,
            ("bfrange", [low, high, value]) => self.add_texts(code(low)?, code(high)?, &units(value)?)?,
            ("bfchar", [own, value]) => self.add_texts(code(own)?, code(own)?, &units(value)?)?,
            _ => bail!("another form"),
        }
        Ok(())
    }

    fn add(&mut self, low: Code, high: Code, first: u32) -> Result<()> {
        for (i, own) in between(low, high)?.enumerate() {
            let value = first + u32::try_from(i)?;
            ensure!(self.characters.insert(own, value).is_none(), "a code is there twice");
        }
        Ok(())
    }

    /// The last unit goes up with the codes. By 9.10.3 only its last byte can, up to 255. Adobe's own lists go on from there, and their own table from the
    /// characters to codes of Unicode (`cid2code.txt`) has the same.
    fn add_texts(&mut self, low: Code, high: Code, first: &[u16]) -> Result<()> {
        for (i, own) in between(low, high)?.enumerate() {
            let mut units = first.to_vec();
            let last = units.last_mut().context("a text without letters")?;
            *last = last.checked_add(u16::try_from(i)?).context("a unit above FFFF")?;
            let text: Vec<u32> =
                char::decode_utf16(units).map(|c| c.map(u32::from)).collect::<Result<_, _>>()?;
            // These two say that there is none: KR has 0 for a few with a full stop or a parenthesis, and all have U+FFFD for the first one.
            if text != [0] && text != [0xFFFD] {
                ensure!(self.texts.insert(own, text).is_none(), "a code is there twice");
            }
        }
        Ok(())
    }
}

/// `<8140>`: how many bytes, and the number.
fn code(word: &str) -> Result<Code> {
    let digits = hexadecimal(word)?;
    ensure!(digits.len() <= 8, "a code of more than four bytes");
    Ok((digits.len() / 2, u32::from_str_radix(digits, 16)?))
}

/// The units of UTF-16 of a text.
fn units(word: &str) -> Result<Vec<u16>> {
    let digits = hexadecimal(word)?;
    ensure!(digits.len() % 4 == 0, "half a unit");
    (0..digits.len() / 4).map(|i| Ok(u16::from_str_radix(&digits[4 * i..4 * i + 4], 16)?)).collect()
}

fn hexadecimal(word: &str) -> Result<&str> {
    let digits = word.strip_prefix('<').and_then(|word| word.strip_suffix('>'));
    let digits = digits.with_context(|| format!("`{word}` is no string of hexadecimal digits"))?;
    let is_right = !digits.is_empty() && digits.len() % 2 == 0;
    ensure!(is_right && digits.bytes().all(|byte| byte.is_ascii_hexdigit()), "`{word}` has other digits");
    Ok(digits)
}

fn between(low: Code, high: Code) -> Result<impl Iterator<Item = Code>> {
    ensure!(low.0 == high.0 && low.1 <= high.1, "a range that ends before it begins");
    Ok((low.1..=high.1).map(move |code| (low.0, code)))
}

/// Codes in a row with values in a row: the first one, how many, and its value.
fn runs(codes: impl Iterator<Item = (u32, u32)>) -> Vec<(u32, u32, u32)> {
    let mut runs: Vec<(u32, u32, u32)> = Vec::new();
    for (code, value) in codes {
        match runs.last_mut() {
            Some((low, count, first)) if *low + *count == code && *first + *count == value => *count += 1,
            _ => runs.push((code, 1, value)),
        }
    }
    runs
}

/// A number in letters.
fn letters(mut number: u32) -> String {
    let digit = |own: u32, first: u8| char::from(first + u8::try_from(own).unwrap_or_default());
    let mut out = vec![digit(number % 26, b'A')];
    number /= 26;
    while number > 0 {
        out.push(digit(number % 26, b'a'));
        number /= 26;
    }
    out.into_iter().rev().collect()
}

/// Runs as `CodeTable.read` takes them, in lines of Lean.
fn table(runs: &[(u32, u32, u32)]) -> String {
    let mut stop = 0;
    let words: Vec<String> = runs
        .iter()
        .map(|&(low, count, first)| {
            let gap = low - stop;
            stop = low + count;
            [gap, count, first].map(letters).concat()
        })
        .collect();
    wrapped(&words, "")
}

/// From here on a value is the number of a text with several characters, and no character itself.
const SEVERAL: u32 = 0x11_0000;

fn bytes((length, number): Code) -> String {
    let all: Vec<String> = number.to_be_bytes()[4 - length..].iter().map(|b| format!("0x{b:02X}")).collect();
    format!("[{}]", all.join(", "))
}

/// The module of a collection: its maps, and its characters in Unicode.
fn module(ordering: &str, directory: &str, maps: &[Map], texts: &Map, notice: &str) -> Result<String> {
    let mut out = format!(
        "import Pdf.Graphics.CMap\n\n-- Written by `adobe-data gen` from Adobe's CMaps, and not by hand.\n\n/-!\n# The collection {directory}\n\n\
         Its CMaps that ISO 32000-2 names (table 116), and its characters in Unicode (9.10.2). `CodeTable.read` takes the texts apart.\n\n{notice}\n-/\n\n\
         namespace Pdf.Adobe.Gen\n"
    );
    for map in maps {
        ensure!(map.texts.is_empty(), "`{}` maps to texts", map.name);
        let lengths: std::collections::BTreeSet<usize> =
            map.characters.keys().map(|(length, _)| *length).collect();
        let own: Vec<(usize, Vec<_>)> = lengths
            .into_iter()
            .map(|length| {
                let codes = map.characters.iter().filter(|((own, _), _)| *own == length);
                (length, runs(codes.map(|((_, code), value)| (*code, *value))))
            })
            .collect();
        let count: usize = own.iter().map(|(_, runs)| runs.len()).sum();
        write!(
            out,
            "\n/-- {} codes in {count} runs. -/\ndef «{}» : PredefinedMap where\n  name := \"{}\"\n  ordering := \"{ordering}\"\n",
            map.characters.len(),
            map.name,
            map.name
        )?;
        if map.is_vertical {
            out.push_str("  isVertical := true\n");
        }
        if let Some(base) = &map.base {
            writeln!(out, "  base := some \"{base}\"")?;
        }
        if !map.codespace.is_empty() {
            let all = map.codespace.iter().map(|(low, high)| format!("⟨{}, {}⟩", bytes(*low), bytes(*high)));
            writeln!(out, "  codespace := [{}]", all.collect::<Vec<_>>().join(", "))?;
        }
        if !map.undefined.is_empty() {
            let one = |(low, high, value): &(Code, Code, u32)| {
                format!(
                    "{{ range := ⟨{}, {}⟩, first := {value}, isSame := true }}",
                    bytes(*low),
                    bytes(*high)
                )
            };
            let all: Vec<String> = map.undefined.iter().map(one).collect();
            writeln!(out, "  undefined := [{}]", all.join(", "))?;
        }
        let all: Vec<String> =
            own.iter().map(|(length, runs)| format!("({length}, {})", table(runs))).collect();
        writeln!(out, "  tables := [{}]", all.join(",\n    "))?;
    }
    ensure!(texts.characters.is_empty() && texts.base.is_none(), "the list of characters is no list");
    ensure!(texts.texts.keys().all(|(length, _)| *length == 2), "a character whose number is no unit");
    let mut several: Vec<String> = Vec::new();
    let codes: Vec<(u32, u32)> = texts
        .texts
        .iter()
        .map(|((_, code), text)| match text[..] {
            [one] => Ok((*code, one)),
            _ => {
                let number = SEVERAL + u32::try_from(several.len())?;
                several.push(text.iter().chain(&[0]).map(|own| letters(*own)).collect());
                Ok((*code, number))
            }
        })
        .collect::<Result<_>>()?;
    let runs = runs(codes.iter().copied());
    let maps: Vec<String> = maps.iter().map(|map| format!("«{}»", map.name)).collect();
    write!(
        out,
        "\n/-- {} characters in {} runs, {} of which are several ones in Unicode. -/\ndef {} : CharacterSet where\n  ordering := \"{ordering}\"\n  maps := [\
         {}]\n  characters := {}\n  several := {}\n\nend Pdf.Adobe.Gen\n",
        codes.len(),
        runs.len(),
        several.len(),
        ordering.to_lowercase(),
        crate::lines(&maps, ", ").join("\n    ").replace(" \n", "\n"),
        table(&runs),
        wrapped(&several, ""),
    )?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEAD: &str = "%!PS\n/CIDInit /ProcSet findresource begin\n\n12 dict begin\n\nbegincmap\n\n/CIDSystemInfo 3 dict dup begin\n  /Registry (Adobe) def\n  /Ordering (GB1) def\n  /Supplement 0 def\nend def\n\n/CMapVersion 1.0 def\n/CMapType 1 def\n/XUID [1 10 25555] def\n";
    const END: &str = "endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n";

    fn read(body: &str) -> Result<Map> {
        Map::read(&format!("{HEAD}{body}{END}"))
    }

    /// spec 070 FR10: a CMap file is its ranges, its mappings by how many bytes a code has, and the map that it goes on from, and codes in a row are one run.
    #[test]
    fn maps_are_runs_of_codes() {
        let map = read(
            "/CMapName /Own-V def\n/WMode 1 def\n/Own-H usecmap\n2 begincodespacerange\n  <00>   <80>\n  <8140> <FEFE>\nendcodespacerange\n\
             1 beginnotdefrange\n<00> <1f> 7716\nendnotdefrange\n2 begincidchar\n<20> 814\n<8142> 30\nendcidchar\n1 begincidrange\n<8140> <8141> 28\nendcidrange\n",
        )
        .unwrap();
        assert_eq!((map.name.as_str(), map.ordering.as_str(), map.is_vertical), ("Own-V", "GB1", true));
        assert_eq!(map.base.as_deref(), Some("Own-H"));
        let two = map.characters.iter().filter(|((length, _), _)| *length == 2);
        assert_eq!(runs(two.map(|((_, code), value)| (*code, *value))), [(0x8140, 3, 28)]);
        let texts = read("/CMapName /Adobe-GB1-UCS2 def\n2 beginbfrange\n<0001> <0002> <00ff>\n<0004> <0005> <d83cdd10>\nendbfrange\n2 beginbfchar\n<0000> <fffd>\n<0007> <90cefe00>\nendbfchar\n").unwrap();
        assert_eq!(
            texts.texts.values().cloned().collect::<Vec<_>>(),
            [vec![0xFF], vec![0x100], vec![0x1F110], vec![0x1F111], vec![0x90CE, 0xFE00]]
        );
        let lean = module("GB1", "Adobe-GB1-6", &[map], &texts, "Copyright somebody.").unwrap();
        assert!(lean.contains("def «Own-V» : PredefinedMap where\n  name := \"Own-V\"\n  ordering := \"GB1\"\n  isVertical := true\n  base := some \"Own-H\"\n"), "{lean}");
        assert!(lean.contains("codespace := [⟨[0x00], [0x80]⟩, ⟨[0x81, 0x40], [0xFE, 0xFE]⟩]"), "{lean}");
        assert!(
            lean.contains("undefined := [{ range := ⟨[0x00], [0x1F]⟩, first := 7716, isSame := true }]"),
            "{lean}"
        );
        // 32 is 1 · 26 + 6, and 814 is 1 · 676 + 5 · 26 + 8; 0x8140 is 1 · 17576 + 22 · 676 + 24 · 26 + 16, and 28 is 1 · 26 + 2.
        assert!(lean.contains("tables := [(1, \"\\\n  bGBbfI\"),\n    (2, \"\\\n  bwyQDbC\")]"), "{lean}");
        // 0x90CE is 2 · 17576 + 2 · 676 + 21 · 26 + 20, and 0xFE00 is 3 · 17576 + 18 · 676 + 4 · 26 + 24.
        assert!(lean.contains("  several := \"\\\n  ccvUdseYA\"\n"), "{lean}");
    }

    /// spec 070 FR10: numbers in letters end with a capital one each.
    #[test]
    fn numbers_are_letters() {
        assert_eq!([0, 25, 26, 675, 676].map(letters), ["A", "Z", "bA", "zZ", "baA"]);
        assert_eq!(table(&[(5, 3, 2), (18, 1, 26)]), "\"\\\n  FDCKBbA\"");
        assert_eq!(module_of("CNS1"), "Cns1");
    }

    /// spec 070 FR10: what is in no form that is known stops, and so does a file that says something twice or less than it counts.
    #[test]
    fn what_is_no_map_is_refused() {
        for wrong in [
            "/Own usefont\n",
            "1 begincidchar\n<20> 1\n<21> 2\nendcidchar\n",
            "2 begincidchar\n<20> 1\nendcidchar\n",
            "2 begincidchar\n<20> 1\n<20> 2\nendcidchar\n",
            "1 begincidrange\n<21> <20> 1\nendcidrange\n",
            "1 begincidrange\n<20> <0021> 1\nendcidrange\n",
            "1 begincidchar\n<2> 1\nendcidchar\n",
            "1 beginbfchar\n<0001> <d83c>\nendbfchar\n",
            "1 beginrearrangedfont\n<20>\nendrearrangedfont\n",
        ] {
            assert!(read(&format!("/CMapName /Own def\n{wrong}")).is_err(), "{wrong}");
        }
        assert!(read("").is_err());
        let licenses = ("Copyright 1990 A.\n\nDo it.", "Copyright 1991 A.\nDo  it.\n");
        assert!(notice(licenses.0, licenses.1).unwrap().ends_with("(the characters in Unicode)\n\nDo it."));
        assert!(
            notice(licenses.0, "Copyright 1991 A.\n\nDon't.").is_err()
                && notice("Do it.\nNow.", licenses.1).is_err()
        );
    }
}
