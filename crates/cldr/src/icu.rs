//! Which locales ICU takes from Unicode's locale data (spec 017 FR5): ECMA-402 leaves open which there are (§9.1), all three engines have their data from that library, and it has no file for 215 of the 1,120 locales of CLDR 48.
//! `tools/cldr/cldr-to-icu/config.xml` is what its own files are made by, and `icuver.txt` says of which version of the data.

use std::path::Path;

use crate::icu_codes::{self, Codes};
use crate::xml::{self, Element};
use anyhow::{Context as _, Result, ensure};

/// The name of the input, and its files.
pub const INPUT: &str = "icu";
const CONFIG: &str = "tools/cldr/cldr-to-icu/config.xml";
const VERSION: &str = "icu4c/source/data/misc/icuver.txt";

/// What a release of ICU takes, by the names of the data.
#[derive(Debug, PartialEq, Eq)]
pub struct Taken {
    /// The version of the locale data, as `icuver.txt` has it: `48`.
    cldr: String,
    /// Languages, with a script where that is not the likely one. All regions of each of them are taken. Some old names are there, too, which have a region then.
    locales: Vec<String>,
    /// The locales that it has collations for, each by its whole name.
    collations: Vec<String>,
    /// Names that stand for another one, for all data and for collations.
    aliases: Vec<(String, String)>,
    collation_aliases: Vec<(String, String)>,
    /// How it reads language tags and writes them.
    codes: Codes,
    /// The currencies that it has as common ones in use.
    currencies: Vec<String>,
}

/// What the release in a directory takes.
pub fn read(directory: &Path) -> Result<Taken> {
    let text = |name: &str| {
        let path = directory.join(name);
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    };
    let cldr = text(VERSION)?;
    let cldr = cldr.split_once("CLDRVersion{\"").and_then(|(_, rest)| rest.split_once('"'));
    let codes =
        icu_codes::read(&text(icu_codes::TAGS)?, &text(icu_codes::LOCALES)?, &text(icu_codes::LIKELY)?)?;
    let currencies = icu_codes::currencies_in_use(&text(icu_codes::CURRENCIES)?)?;
    let cldr = cldr.with_context(|| format!("{VERSION} names no version"))?.0;
    of_config(&text(CONFIG)?, cldr, codes, currencies).with_context(|| format!("reading {CONFIG}"))
}

fn of_config(text: &str, cldr: &str, codes: Codes, currencies: Vec<String>) -> Result<Taken> {
    let root = xml::read(text)?;
    let convert = only(&root, "convert")?;
    let mut collations = all(convert, "directory").filter(|own| attribute(own, "dir") == Some("coll"));
    let collations = collations.next().context("nothing says which collations are taken")?;
    Ok(Taken {
        cldr: cldr.to_string(),
        locales: names(only(convert, "localeIds")?)?,
        collations: names(only(collations, "localeIds")?)?,
        aliases: aliases(convert)?,
        collation_aliases: aliases(collations)?,
        codes,
        currencies,
    })
}

fn all<'a>(element: &'a Element, name: &'a str) -> impl Iterator<Item = &'a Element> {
    element.children.iter().filter(move |child| child.name == name)
}

fn only<'a>(element: &'a Element, name: &'a str) -> Result<&'a Element> {
    let mut own = all(element, name);
    let first = own.next().with_context(|| format!("<{}> has no <{name}>", element.name))?;
    ensure!(own.next().is_none(), "<{}> has more than one <{name}>", element.name);
    Ok(first)
}

fn attribute<'a>(element: &'a Element, name: &str) -> Option<&'a str> {
    element.attributes.iter().find(|(own, _)| own == name).map(|(_, value)| value.as_str())
}

/// The names in a list, which has remarks behind `//` and a comma between two names, or the end of a line.
fn names(list: &Element) -> Result<Vec<String>> {
    let words =
        list.text.lines().flat_map(|line| line.split("//").next().unwrap_or("").split([',', ' ', '\t']));
    let found: Vec<String> = words.filter(|word| !word.is_empty()).map(str::to_string).collect();
    let is_name = |name: &String| {
        name.split('_').all(|part| !part.is_empty() && part.chars().all(|c| c.is_ascii_alphanumeric()))
    };
    ensure!(!found.is_empty(), "line {}: a list of no names", list.line);
    ensure!(found.iter().all(is_name), "line {}: one of these is no name of a locale: {found:?}", list.line);
    Ok(found)
}

fn aliases(element: &Element) -> Result<Vec<(String, String)>> {
    let of = |alias: &Element, name: &str| {
        attribute(alias, name)
            .map(str::to_string)
            .with_context(|| format!("line {}: an alias without its {name}", alias.line))
    };
    all(element, "forcedAlias").map(|alias| Ok((of(alias, "source")?, of(alias, "target")?))).collect()
}

/// What the releases take, as Lean.
pub fn module(releases: &[(&str, Taken)]) -> String {
    let list = |names: &[String]| {
        let lines: Vec<String> = names
            .chunks(20)
            .map(|some| some.iter().map(|name| format!("\"{name}\"")).collect::<Vec<_>>().join(", "))
            .collect();
        format!("[\n    {}]", lines.join(",\n    "))
    };
    let pairs = |pairs: &[(String, String)]| {
        let pairs: Vec<String> = pairs.iter().map(|(from, to)| format!("(\"{from}\", \"{to}\")")).collect();
        let lines: Vec<String> = pairs.chunks(12).map(|some| some.join(", ")).collect();
        format!("[{}]", lines.join(",\n      "))
    };
    let versions: Vec<&str> = releases.iter().map(|(version, _)| *version).collect();
    let mut out = format!(
        "import Intl.Data.Taken\n\n/-! The locales that ICU takes from Unicode's locale data, by the files that its own data are made by, of the versions {}: generated by `cldr gen`. -/\n\nnamespace Intl.Data.Gen.Icu\n\n",
        versions.join(" and ")
    );
    let name = |version: &str| format!("v{}", version.replace('.', "_"));
    for (version, taken) in releases {
        out += &format!(
            "def {} : Taken where\n  cldr := \"{}\"\n  locales := {}\n  collations := {}\n  aliases := {}\n  collationAliases := {}\n  codes := {{\n    beginnings := {}\n    languages := {}\n    wholes := {}\n    writtenLanguages := {}\n    writtenRegions := {}\n    likelyLanguages := {}\n    likelyRegions := {}\n    namedRegions := {} }}\n  currencies := {}\n\n",
            name(version),
            taken.cldr,
            list(&taken.locales),
            list(&taken.collations),
            pairs(&taken.aliases),
            pairs(&taken.collation_aliases),
            pairs(&taken.codes.beginnings),
            pairs(&taken.codes.languages),
            pairs(&taken.codes.wholes),
            pairs(&taken.codes.written_languages),
            pairs(&taken.codes.written_regions),
            pairs(&taken.codes.likely_languages),
            pairs(&taken.codes.likely_regions),
            pairs(&taken.codes.named_regions),
            list(&taken.currencies)
        );
    }
    let all: Vec<String> = versions.iter().map(|version| name(version)).collect();
    out + &format!("def all : List Taken := [{}]\n\nend Intl.Data.Gen.Icu\n", all.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;

    const LISTS: &str = "<config><convert>
        <localeIds>
            // A
            af, az_Cyrl

            // K, and a line that ends without a comma
            ks
            ks_Deva, // behind a name
            in_ID
        </localeIds>
        <directory dir=\"coll\" inheritLanguageSubtag=\"zh_Hant\"><forcedAlias source=\"yue\" target=\"zh_Hant\"/><localeIds>root, // R
            af</localeIds></directory>
        <directory dir=\"rbnf\"><localeIds>root</localeIds></directory>
        <forcedAlias source=\"ars\" target=\"ar_SA\"/></convert></config>";

    /// spec 017 FR5: the first list has the locales, and that of a directory those of its data; what stands behind `//` is a remark, and the end of a line ends a name, too.
    #[test]
    fn lists_and_aliases_are_read() {
        let pair = |from: &str, to: &str| (from.to_string(), to.to_string());
        let strings = |all: &[&str]| all.iter().map(|one| one.to_string()).collect::<Vec<_>>();
        let codes = || Codes {
            beginnings: vec![pair("sgn-br", "bzs")],
            languages: vec![pair("aar", "aa")],
            wholes: vec![pair("hy-arevela", "hy")],
            written_languages: vec![pair("in", "id")],
            written_regions: vec![pair("bu", "mm")],
            likely_languages: vec![pair("aam", "aas")],
            likely_regions: vec![pair("172", "ru")],
            named_regions: vec![pair("an", "cw")],
        };
        let taken = of_config(LISTS, "48", codes(), vec!["EUR".to_string()]).unwrap();
        let expected = Taken {
            cldr: "48".to_string(),
            locales: strings(&["af", "az_Cyrl", "ks", "ks_Deva", "in_ID"]),
            collations: strings(&["root", "af"]),
            aliases: vec![pair("ars", "ar_SA")],
            collation_aliases: vec![pair("yue", "zh_Hant")],
            codes: codes(),
            currencies: vec!["EUR".to_string()],
        };
        assert_eq!(taken, expected);
        let lean = module(&[("78.3", taken)]);
        assert!(
            lean.contains(
                "def v78_3 : Taken where\n  cldr := \"48\"\n  locales := [\n    \"af\", \"az_Cyrl\", "
            ),
            "{lean}"
        );
        assert!(
            lean.contains("aliases := [(\"ars\", \"ar_SA\")]")
                && lean
                    .contains("beginnings := [(\"sgn-br\", \"bzs\")]\n    languages := [(\"aar\", \"aa\")]")
                && lean.ends_with("def all : List Taken := [v78_3]\n\nend Intl.Data.Gen.Icu\n")
        );
    }

    /// spec 017 FR5: a file of another form is refused, for a list that is not found would be one of no locales.
    #[test]
    fn another_list_of_locales_is_refused() {
        let codes = || Codes {
            beginnings: vec![],
            languages: vec![],
            wholes: vec![],
            written_languages: vec![],
            written_regions: vec![],
            likely_languages: vec![],
            likely_regions: vec![],
            named_regions: vec![],
        };
        let why = |text: &str| format!("{:#}", of_config(text, "48", codes(), Vec::new()).unwrap_err());
        assert!(why("<config/>").contains("<config> has no <convert>"));
        assert!(why(&LISTS.replace("\"coll\"", "\"collations\"")).contains("which collations"));
        assert!(why(&LISTS.replace("af, az_Cyrl", "af; az_Cyrl")).contains("no name of a locale"));
        assert!(why(&LISTS.replace(" target=\"ar_SA\"", "")).contains("an alias without its target"));
        assert!(why("<config><convert><localeIds>//</localeIds><directory dir=\"coll\"><localeIds>af</localeIds></directory></convert></config>").contains("a list of no names"));
    }
}
