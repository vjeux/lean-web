//! The tables in ICU's sources by which it reads a language tag and writes one (spec 017 FR7): `uloc_tag.cpp` and `uloc.cpp`, and the codes in `langInfo.txt` that stand for another one where it adds likely subtags. Two engines take
//! their tags from there, and its lists of old codes are other ones than those of the locale data: some are from a registry of 2018, and some are ICU's own.

use anyhow::{Context as _, Result, bail, ensure};

/// The files.
pub const TAGS: &str = "icu4c/source/common/uloc_tag.cpp";
pub const LOCALES: &str = "icu4c/source/common/uloc.cpp";
pub const LIKELY: &str = "icu4c/source/data/misc/langInfo.txt";
pub const CURRENCIES: &str = "icu4c/source/common/ucurr.cpp";

type Pairs = Vec<(String, String)>;

/// What the two files say of old codes, in lower case and with `-`.
#[derive(Debug, PartialEq, Eq)]
pub struct Codes {
    /// The beginnings of tags that are read as something else, in the order in which they are tried.
    pub beginnings: Pairs,
    /// Codes of three letters for which there is one of two.
    pub languages: Pairs,
    /// Identifiers that are another one as a whole.
    pub wholes: Pairs,
    /// Codes of languages and of regions that are written as another one.
    pub written_languages: Pairs,
    pub written_regions: Pairs,
    /// Codes that stand for another one where likely subtags are added.
    pub likely_languages: Pairs,
    pub likely_regions: Pairs,
    /// Regions that have the name of another one, if they have none of their own.
    pub named_regions: Pairs,
}

/// The values of a table, `None` for a `nullptr`: the strings between its `{` and the `};` behind it, without what stands in remarks.
fn table(text: &str, name: &str) -> Result<Vec<Option<String>>> {
    let begin = [" ", "*"].iter().filter_map(|before| text.find(&format!("{before}{name}["))).min();
    let begin = begin.with_context(|| format!("there is no table {name}"))?;
    let rest = &text[begin..];
    let open = rest.find('{').with_context(|| format!("{name} has no beginning"))?;
    let end = rest.find("};").or_else(|| rest.find("}\n;")).or_else(|| rest.find("\n}"));
    let mut own = &rest[open + 1..end.with_context(|| format!("{name} has no end"))?];
    let mut values = Vec::new();
    loop {
        own = own.trim_start_matches(|c: char| c.is_ascii_whitespace() || ",{}".contains(c));
        if own.is_empty() {
            return Ok(values);
        } else if let Some(remark) = own.strip_prefix("/*") {
            own = remark.split_once("*/").with_context(|| format!("{name} has a remark without an end"))?.1;
        } else if let Some(remark) = own.strip_prefix("//") {
            own = remark.split_once('\n').map_or("", |(_, rest)| rest);
        } else if let Some(rest) = own.strip_prefix("nullptr") {
            values.push(None);
            own = rest;
        } else if let Some(rest) = own.strip_prefix('"') {
            let (value, rest) = rest.split_once('"').with_context(|| format!("{name} has half a string"))?;
            values.push(Some(value.to_string()));
            own = rest;
        } else {
            bail!("{name} has something else than strings: {}", own.chars().take(20).collect::<String>());
        }
    }
}

/// Two tables that go together: a code in the one, and what stands for it at the same place of the other.
fn replaced(text: &str, old: &str, new: &str) -> Result<Pairs> {
    let (from, to) = (table(text, old)?, table(text, new)?);
    ensure!(
        from.len() == to.len() && from.iter().zip(&to).all(|(a, b)| a.is_none() == b.is_none()),
        "{old} and {new} do not go together"
    );
    let all = from.into_iter().flatten().zip(to.into_iter().flatten());
    Ok(all.map(|(from, to)| (from.to_lowercase(), to.to_lowercase())).collect())
}

/// An array of a resource of ICU that has two strings in each row.
fn array(text: &str, name: &str) -> Result<Pairs> {
    let rest = text.split_once(&format!("{name}{{")).with_context(|| format!("there is no array {name}"))?.1;
    let own = rest.split_once('}').with_context(|| format!("{name} has no end"))?.0;
    let values: Vec<String> = own
        .split(|c: char| c == ',' || c.is_ascii_whitespace())
        .filter(|word| !word.is_empty())
        .map(|word| Some(word.strip_prefix('"')?.strip_suffix('"')?.to_lowercase()))
        .collect::<Option<_>>()
        .with_context(|| format!("{name} has something else than strings"))?;
    ensure!(!values.is_empty() && values.len() % 2 == 0, "{name} has half a row, or none");
    Ok(values.chunks(2).map(|row| (row[0].clone(), row[1].clone())).collect())
}

/// A table that has two strings in each row, in the syntax of a tag.
fn pairs(text: &str, name: &str) -> Result<Pairs> {
    let values: Option<Vec<String>> = table(text, name)?.into_iter().collect();
    let values = values.with_context(|| format!("{name} has a nullptr"))?;
    ensure!(values.len() % 2 == 0, "{name} has half a row");
    let tag = |id: &str| id.replace("__", "-").replace('_', "-").to_lowercase();
    Ok(values.chunks(2).map(|row| (tag(&row[0]), tag(&row[1]))).collect())
}

/// The currencies that ICU lists as common ones in use, from `ucurr.cpp`: what V8 goes by for `Intl.supportedValuesOf` (`currencies-in-use`).
pub fn currencies_in_use(text: &str) -> Result<Vec<String>> {
    let begin = text.find("gCurrencyList[] = {").context("there is no table gCurrencyList")?;
    let end = text[begin..].find("};").context("gCurrencyList has no end")? + begin;
    let mut all = Vec::new();
    for row in text[begin..end].split("{\"").skip(1) {
        let (code, rest) = row.split_once("\",").context("a row without a code")?;
        let kind = rest.split_once('}').context("a row without an end")?.0;
        let kinds: Vec<&str> = kind.split('|').map(str::trim).collect();
        let is = |one: &str, other: &str| match (kinds.contains(&one), kinds.contains(&other)) {
            (true, false) => Ok(true),
            (false, true) => Ok(false),
            _ => bail!("the currency {code} is neither {one} nor {other}, or both"),
        };
        ensure!(code.len() == 3 && kinds.len() == 2, "{code} is no row of this table");
        if is("UCURR_COMMON", "UCURR_UNCOMMON")? & is("UCURR_NON_DEPRECATED", "UCURR_DEPRECATED")? {
            all.push(code.to_string());
        }
    }
    ensure!(!all.is_empty(), "gCurrencyList has no currency in use");
    Ok(all)
}

/// The tables of a release, from the text of the three files.
pub fn read(tags: &str, locales: &str, likely: &str) -> Result<Codes> {
    let (short, long) = (table(locales, "LANGUAGES")?, table(locales, "LANGUAGES_3")?);
    ensure!(
        short.len() == long.len() && short.iter().zip(&long).all(|(a, b)| a.is_none() == b.is_none()),
        "LANGUAGES and LANGUAGES_3 do not go together"
    );
    let own =
        long.into_iter().flatten().zip(short.into_iter().flatten()).filter(|(long, short)| long != short);
    let mut languages = Pairs::new();
    for (long, short) in own {
        // The lists are searched from the front, so the first of two holds.
        if !languages.iter().any(|(known, _)| *known == long) {
            languages.push((long, short));
        }
    }
    let mut beginnings = pairs(tags, "LEGACY")?;
    beginnings.extend(pairs(tags, "REDUNDANT")?);
    Ok(Codes {
        beginnings,
        languages,
        wholes: pairs(locales, "CANONICALIZE_MAP")?,
        written_languages: pairs(tags, "DEPRECATEDLANGS")?,
        written_regions: pairs(tags, "DEPRECATEDREGIONS")?,
        likely_languages: array(likely, "languageAliases")?,
        likely_regions: array(likely, "regionAliases")?,
        named_regions: replaced(locales, "DEPRECATED_COUNTRIES", "REPLACEMENT_COUNTRIES")?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const TAGS: &str = "constexpr const char* LEGACY[] = {
/*  legacy          preferred */
    \"art-lojban\",   \"jbo\",
};
constexpr const char* REDUNDANT[] = {
//  redundant       preferred, \"no\", \"row\"
    \"sgn-br\",       \"bzs\",
    // variant tag with preferred value
    \"ja-latn-hepburn-heploc\", \"ja-latn-alalc97\",
};
constexpr char DEPRECATEDLANGS[][4] = { \"in\", \"id\" };
constexpr char DEPRECATEDREGIONS[][3] = {
    \"BU\",       \"MM\",
};
";
    const LOCALES: &str = "constexpr const char* LANGUAGES[] = {
    \"aa\", \"ace\", \"jv\",
nullptr,
    \"jw\", \"xx\", /* obsolete */
nullptr
};
constexpr const char* LANGUAGES_3[] = { /* in the same order */ \"aar\", \"ace\", \"jav\", nullptr, \"jaw\", \"aar\", nullptr };
constexpr CanonicalizationMap CANONICALIZE_MAP[] = {
    { \"hy__AREVELA\",    \"hy\" }, /* Registered IANA variant */
    { \"zh_MIN_NAN\",     \"nan\" },
};
constexpr const char* DEPRECATED_COUNTRIES[] = {
    \"AN\", \"UK\", nullptr, nullptr /* deprecated country list */
};
constexpr const char* REPLACEMENT_COUNTRIES[] = {
/*  \"AN\", \"UK\" */
    \"CW\", \"GB\", nullptr, nullptr  /* replacement country codes */
};
";
    const LIKELY: &str = "langInfo:table(nofallback){
    likely{
        languageAliases{
            \"aam\",\"aas\",
            \"tl\",\"fil\",
        }
        regionAliases{
            \"172\",\"RU\",
            \"SU\",\"RU\",
        }
    }
}
";

    /// spec 017 FR7: each table as it stands there, without its remarks, and in the syntax of a tag; the first of two rows for one code holds.
    #[test]
    fn tables_of_old_codes_are_read() {
        let own =
            |all: &[(&str, &str)]| all.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect::<Pairs>();
        let expected = Codes {
            beginnings: own(&[
                ("art-lojban", "jbo"),
                ("sgn-br", "bzs"),
                ("ja-latn-hepburn-heploc", "ja-latn-alalc97"),
            ]),
            languages: own(&[("aar", "aa"), ("jav", "jv"), ("jaw", "jw")]),
            wholes: own(&[("hy-arevela", "hy"), ("zh-min-nan", "nan")]),
            written_languages: own(&[("in", "id")]),
            written_regions: own(&[("bu", "mm")]),
            likely_languages: own(&[("aam", "aas"), ("tl", "fil")]),
            likely_regions: own(&[("172", "ru"), ("su", "ru")]),
            named_regions: own(&[("an", "cw"), ("uk", "gb")]),
        };
        assert_eq!(read(TAGS, LOCALES, LIKELY).unwrap(), expected);
    }

    const CURRENCIES: &str = "
} gCurrencyList[] = {
    {\"ADP\", UCURR_COMMON|UCURR_DEPRECATED},
    {\"AED\", UCURR_COMMON|UCURR_NON_DEPRECATED},
    {\"BOV\", UCURR_UNCOMMON|UCURR_NON_DEPRECATED},
    {\"XEU\", UCURR_UNCOMMON|UCURR_DEPRECATED},
    {\"ZWG\", UCURR_COMMON | UCURR_NON_DEPRECATED},
    { nullptr, 0 } // Leave here to denote the end of the list.
};
";

    /// spec 017 FR8: the currencies in use are those that are common ones and not deprecated; the end of the list is no currency, and a row that says something else is refused, for a currency would be missing then.
    #[test]
    fn currencies_in_use_are_read() {
        assert_eq!(currencies_in_use(CURRENCIES).unwrap(), ["AED", "ZWG"]);
        let why = |text: &str| format!("{:#}", currencies_in_use(text).unwrap_err());
        assert!(why("").contains("there is no table gCurrencyList"));
        assert!(why(&CURRENCIES.replace("};", "")).contains("has no end"));
        assert!(why(&CURRENCIES.replace("\"AED\", UCURR_COMMON|", "\"AED\", ")).contains("AED is no row"));
        assert!(why(&CURRENCIES.replace("UCURR_UNCOMMON", "UCURR_RARE")).contains("BOV is neither"));
        assert!(why(&CURRENCIES.replace("\"AED\"", "\"AE\"")).contains("AE is no row"));
        assert!(why(&CURRENCIES.replace("NON_DEPRECATED", "DEPRECATED")).contains("no currency in use"));
    }

    /// spec 017 FR7: a table that is not there, or has another form, is refused, for no old code would be known then.
    #[test]
    fn another_form_of_a_table_is_refused() {
        let why = |tags: &str, locales: &str| format!("{:#}", read(tags, locales, LIKELY).unwrap_err());
        assert!(why(&TAGS.replace("LEGACY", "OLD"), LOCALES).contains("no table LEGACY"));
        assert!(why(&TAGS.replace("\"bzs\",", ""), LOCALES).contains("half a row"));
        assert!(why(&TAGS.replace("\"bzs\"", "BZS"), LOCALES).contains("something else than strings"));
        assert!(why(TAGS, &LOCALES.replace("\"jav\", ", "")).contains("do not go together"));
        assert!(why(TAGS, &LOCALES.replace("\"CW\", ", "")).contains("do not go together"));
        let likely = |text: &str| format!("{:#}", read(TAGS, LOCALES, text).unwrap_err());
        assert!(likely(&LIKELY.replace("regionAliases", "regions")).contains("no array regionAliases"));
        assert!(likely(&LIKELY.replace("\"fil\",", "")).contains("half a row"));
        assert!(likely(&LIKELY.replace("\"fil\"", "fil")).contains("something else than strings"));
    }
}
