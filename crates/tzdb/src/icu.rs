//! What ICU's data say of time zones (spec 017 FR12), from the texts of its resources: which names stand for which zone, the region of each, the groups of zones with a common name, and when a zone has which standard offset. The
//! engines bring them with their version of the time zone database, and they have more and other names than that.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

/// A part of a resource: a table of parts by their names, a list, a text or some numbers.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Part {
    Table(Vec<(String, Part)>),
    List(Vec<Part>),
    Text(String),
    Numbers(Vec<i64>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Text(String),
    Word(String),
    Sign(char),
}

/// The tokens of a resource's text, without its remarks.
fn tokens(text: &str) -> Result<Vec<Token>> {
    let (mut rest, mut all) = (text.trim_start_matches('\u{FEFF}'), Vec::new());
    loop {
        rest = rest.trim_start();
        let Some(first) = rest.chars().next() else { return Ok(all) };
        if let Some(remark) = rest.strip_prefix("/*") {
            rest = remark.split_once("*/").context("a remark without an end")?.1;
        } else if let Some(remark) = rest.strip_prefix("//") {
            rest = remark.split_once('\n').map_or("", |(_, behind)| behind);
        } else if let Some(text) = rest.strip_prefix('"') {
            let (own, behind) = text.split_once('"').context("a text without an end")?;
            all.push(Token::Text(own.to_string()));
            rest = behind;
        } else if "{}:,".contains(first) {
            all.push(Token::Sign(first));
            rest = &rest[1..];
        } else {
            let end = rest.find(|c: char| c.is_whitespace() || "{}:,\"".contains(c)).unwrap_or(rest.len());
            all.push(Token::Word(rest[..end].to_string()));
            rest = &rest[end..];
        }
    }
}

/// What stands between two braces, whose first is read already. A part has a name, the name of its kind, both or none in front of its own brace.
fn inside(tokens: &mut std::iter::Peekable<std::slice::Iter<'_, Token>>) -> Result<Part> {
    let (mut table, mut list, mut texts, mut numbers) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    loop {
        match tokens.next().context("a part without an end")? {
            Token::Sign('}') => break,
            Token::Sign(',') => {}
            Token::Sign('{') => list.push(inside(tokens)?),
            Token::Sign(':') => {
                // A part without a name, such as `:int { 358 }`.
                ensure!(matches!(tokens.next(), Some(Token::Word(_))), "a `:` without the name of a kind");
                ensure!(tokens.next() == Some(&Token::Sign('{')), "a kind without a part");
                list.push(inside(tokens)?);
            }
            Token::Sign(other) => bail!("`{other}` where a part begins"),
            token @ (Token::Text(own) | Token::Word(own)) => match tokens.peek() {
                Some(Token::Sign('{' | ':')) => {
                    if tokens.next() == Some(&Token::Sign(':')) {
                        ensure!(
                            matches!(tokens.next(), Some(Token::Word(_))),
                            "`{own}:` without the name of a kind"
                        );
                        ensure!(tokens.next() == Some(&Token::Sign('{')), "`{own}` has a kind and no part");
                    }
                    table.push((own.clone(), inside(tokens)?));
                }
                // Digits between quotation marks are no number: `"0102"` are two bytes.
                _ if matches!(token, Token::Text(_)) => texts.push(own.clone()),
                _ => numbers.push(own.parse().with_context(|| format!("`{own}` is no number"))?),
            },
        }
    }
    let kinds = [!table.is_empty(), !list.is_empty(), !texts.is_empty(), !numbers.is_empty()];
    ensure!(kinds.iter().filter(|is_there| **is_there).count() <= 1, "a part with parts of two kinds");
    Ok(match kinds {
        [true, ..] => Part::Table(table),
        [_, _, true, _] if texts.len() == 1 => Part::Text(texts.remove(0)),
        [_, _, true, _] => Part::List(texts.into_iter().map(Part::Text).collect()),
        [_, _, _, true] => Part::Numbers(numbers),
        _ => Part::List(list),
    })
}

impl Part {
    fn read(text: &str) -> Result<Part> {
        let tokens = tokens(text)?;
        let mut all = tokens.iter().peekable();
        let first = all.position(|token| *token == Token::Sign('{')).context("a text without a resource")?;
        ensure!(first > 0, "a resource without a name");
        let part = inside(&mut all)?;
        ensure!(all.next().is_none(), "something behind the resource");
        Ok(part)
    }

    fn get(&self, name: &str) -> Result<&Part> {
        let Part::Table(table) = self else { bail!("`{name}` is asked of something else than a table") };
        Ok(&table.iter().find(|(own, _)| own == name).with_context(|| format!("there is no `{name}`"))?.1)
    }

    fn table(&self) -> Result<&[(String, Part)]> {
        match self {
            Part::Table(table) => Ok(table),
            _ => bail!("something else than a table"),
        }
    }

    fn list(&self) -> Result<Vec<&Part>> {
        match self {
            Part::List(list) => Ok(list.iter().collect()),
            // A list of one text is written like a text.
            Part::Text(_) => Ok(vec![self]),
            _ => bail!("something else than a list"),
        }
    }

    fn text(&self) -> Result<&str> {
        match self {
            Part::Text(text) => Ok(text),
            _ => bail!("something else than a text"),
        }
    }

    fn texts(&self) -> Result<Vec<&str>> {
        self.list()?.into_iter().map(Part::text).collect()
    }

    fn numbers(&self) -> Result<&[i64]> {
        match self {
            Part::Numbers(numbers) => Ok(numbers),
            _ => bail!("something else than numbers"),
        }
    }
}

/// The names of a zone have `:` for `/` where they are names of parts.
fn zone(name: &str) -> String {
    name.replace(':', "/")
}

/// The standard offsets of a zone, each with the instant from which on it holds but the first. A rule for the years behind the last change has the last one.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Offsets(Vec<(Option<i64>, i64)>);

impl Offsets {
    fn read(part: &Part) -> Result<Offsets> {
        let all = part.table()?;
        let numbers = |name: &str| match all.iter().find(|(own, _)| own == name) {
            Some((_, part)) => part.numbers(),
            None => Ok(&[][..]),
        };
        // An instant that 32 bits have no room for is two numbers.
        let wide = |name: &str| -> Result<Vec<i64>> {
            let (pairs, rest) = numbers(name)?.as_chunks::<2>();
            ensure!(rest.is_empty(), "{name} has half an instant");
            Ok(pairs.iter().map(|[high, low]| (high << 32) | (low & 0xFFFF_FFFF)).collect())
        };
        let instants = [wide("transPre32")?, numbers("trans")?.to_vec(), wide("transPost32")?].concat();
        // Each kind of time is a standard offset and by how much the clocks are ahead of it.
        let kinds = numbers("typeOffsets")?;
        let map = match all.iter().find(|(own, _)| own == "typeMap") {
            Some((_, map)) => hexadecimal(map.text()?).context("typeMap")?,
            None => Vec::new(),
        };
        ensure!(map.len() == instants.len(), "{} instants and {} kinds of time", instants.len(), map.len());
        let of =
            |kind: usize| kinds.get(2 * kind).copied().with_context(|| format!("no kind of time {kind}"));
        let mut steps = vec![(None, of(0)?)];
        for (at, kind) in instants.iter().zip(map) {
            let offset = of(kind)?;
            if steps.last().is_some_and(|(_, last)| *last != offset) {
                steps.push((Some(*at), offset));
            }
        }
        let of_rule = numbers("finalRaw")?.first();
        ensure!(
            of_rule.is_none_or(|own| steps.last().is_some_and(|(_, last)| last == own)),
            "the last rule is for another standard offset"
        );
        Ok(Offsets(steps))
    }
}

/// The bytes of a part of the kind `bin`.
fn hexadecimal(text: &str) -> Result<Vec<usize>> {
    ensure!(text.is_ascii() && text.len() % 2 == 0, "half a byte");
    let byte = |i: usize| usize::from_str_radix(&text[i..i + 2], 16);
    (0..text.len())
        .step_by(2)
        .map(byte)
        .collect::<Result<_, _>>()
        .context("something else than hexadecimal digits")
}

/// What the three texts of an update of ICU's data say, as lines for `Intl.Zones.Directory.addLine`: a word for the kind of line, and its fields behind tabs. Those about groups of zones are for themselves, for an engine can have them of
/// another update.
fn lines(zones: &str, types: &str, groups: &str) -> Result<[Vec<String>; 2]> {
    let (zones, types, groups) = (
        Part::read(zones).context("the zones")?,
        Part::read(types).context("the names")?,
        Part::read(groups).context("the groups of zones")?,
    );
    let (names, regions) = (zones.get("Names")?.texts()?, zones.get("Regions")?.texts()?);
    let all = zones.get("Zones")?.list()?;
    ensure!(
        names.len() == regions.len() && names.len() == all.len(),
        "the lists of zones are not as long as each other"
    );
    // A link is the number of its zone.
    let mut offsets = BTreeMap::new();
    for (name, part) in names.iter().zip(&all) {
        let target = match part {
            Part::Numbers(number) => {
                usize::try_from(number[0]).ok().and_then(|i| all.get(i)).context("a link to nothing")?
            }
            _ => part,
        };
        offsets.insert(*name, Offsets::read(target).with_context(|| format!("the zone {name}"))?);
    }
    let region: BTreeMap<&str, &str> = names.iter().copied().zip(regions).collect();
    let today = types.get("ianaMap")?.get("timezone")?.table()?;
    let mut lines = Vec::new();
    for (own, short) in types.get("typeMap")?.get("timezone")?.table()? {
        let own = zone(own);
        // The database has lost one of the names.
        let (Some(region), Some(offsets)) = (region.get(own.as_str()), offsets.get(own.as_str())) else {
            bail!("the zone {own} has no clocks");
        };
        let today =
            today.iter().find(|(name, _)| zone(name) == own).map(|(_, today)| today.text()).transpose()?;
        lines.push(
            ["zone", &own, short.text()?, region, today.unwrap_or("")].join("\t").trim_end().to_string(),
        );
        let mut steps = String::new();
        for (at, offset) in &offsets.0 {
            match at {
                None => write!(steps, "{offset}")?,
                Some(at) => write!(steps, ",{at} {offset}")?,
            }
        }
        lines.push(format!("offsets\t{own}\t{steps}"));
    }
    for (other, own) in types.get("typeAlias")?.get("timezone")?.table()? {
        lines.push(format!("alias\t{}\t{}", zone(other), own.text()?));
    }
    let zones = std::mem::take(&mut lines);
    for (own, uses) in groups.get("metazoneInfo")?.table()? {
        for part in uses.list()? {
            let fields = part.texts()?;
            ensure!(matches!(fields.len(), 1 | 3), "a use of a group with {} fields", fields.len());
            lines.push(format!("use\t{}\t{}", zone(own), fields.join("\t")));
        }
    }
    for (group, places) in groups.get("mapTimezones")?.table()? {
        for (region, own) in places.table()? {
            lines.push(format!("place\t{group}\t{region}\t{}", own.text()?));
        }
    }
    for (_, own) in groups.get("primaryZones")?.table()? {
        lines.push(format!("primary\t{}", own.text()?));
    }
    Ok([zones, lines])
}

/// The Lean module for the directory of an update, from its directory.
pub fn module(version: &str, directory: &Path) -> Result<String> {
    let read = |name: &str| {
        let path = directory.join(format!("tzdata/icunew/{version}/44/{name}.txt"));
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    };
    let [zones, groups] = lines(&read("zoneinfo64")?, &read("timezoneTypes")?, &read("metaZones")?)?;
    Ok(format!(
        "/-! What ICU's data say of time zones with the time zone database {version}: generated by `tzdb gen` from `zoneinfo64.txt`, \
         `timezoneTypes.txt` and `metaZones.txt`. -/\n\nnamespace Intl.Zones.Gen.Icu.V{version}\n\n/-- Two lines for each zone, and one \
         for each other name of one. -/\ndef zones : String := \"{}\"\n\n/-- A line for each use of a group, and for each zone that stands for \
         a group or a region. -/\ndef groups : String := \"{}\"\n\nend Intl.Zones.Gen.Icu.V{version}\n",
        crate::zones::literal(&zones),
        crate::zones::literal(&groups)
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    const ZONES: &str = "// A remark\nzoneinfo64:table(nofallback) {\n TZVersion { \"2026e\" }\n Zones:array {\n  /* A/Old */ :int { 1 } //Z#0\n  /* A/Town */ :table {\n    transPre32:intvector { -1, 2139673464 }\n    trans:intvector { 0, 100, 200 }\n    transPost32:intvector { 0, -2125888096 }\n    typeOffsets:intvector { 600, 0, 3600, 0, 3600, 3600 }\n    typeMap:bin { \"0102010201\" }\n    finalRule { \"EU\" }\n    finalRaw:int { 3600 }\n    finalYear:int { 1997 }\n  } //Z#1\n  /* Etc/X */ :table {\n    typeOffsets:intvector { 0, 0 }\n  }\n }\n Names { \"A/Old\",\"A/Town\" // 2\n , \"Etc/X\" }\n Rules { EU:intvector { 2, -31 } }\n Regions:array { \"AD\", \"AD\", \"001\" }\n}\n";
    const TYPES: &str = "\u{FEFF}timezoneTypes:table(nofallback){\n ianaMap{ timezone{ \"A:Old\"{\"A/Town\"} } }\n typeAlias{ timezone{ \"A:Town\"{\"A/Old\"} Zulu{\"Etc/X\"} } }\n typeMap{ timezone{ \"A:Old\"{\"adald\"} \"Etc:X\"{\"utc\"} } }\n}\n";
    const GROUPS: &str = "metaZones:table(nofallback){\n mapTimezones{ Middle{ 001{\"A/Old\"} CH{\"A/Old\"} } }\n metazoneIds{ amer{\"Middle\"} }\n metazoneInfo{ \"A:Old\"{ { \"West\", \"1970-01-01 00:00\", \"1984-03-16 00:00\", } { \"Middle\", } } }\n primaryZones{ AD{\"A/Old\"} }\n}\n";

    /// spec 017 FR12: a zone by the name that the data have for it, with its short name, its region and what the database calls it today; a link has the clocks of its zone; of its clocks the standard offset and when it changes, also with
    /// instants of 64 bits; and the groups, with an instant for a beginning and an end where the data say them.
    #[test]
    fn data_of_icu_are_lines() {
        let [zones, groups] = lines(ZONES, TYPES, GROUPS).unwrap();
        assert_eq!(
            zones,
            [
                "zone\tA/Old\tadald\tAD\tA/Town",
                "offsets\tA/Old\t600,-2155293832 3600",
                "zone\tEtc/X\tutc\t001",
                "offsets\tEtc/X\t0",
                "alias\tA/Town\tA/Old",
                "alias\tZulu\tEtc/X",
            ]
        );
        assert_eq!(
            groups,
            [
                "use\tA/Old\tWest\t1970-01-01 00:00\t1984-03-16 00:00",
                "use\tA/Old\tMiddle",
                "place\tMiddle\t001\tA/Old",
                "place\tMiddle\tCH\tA/Old",
                "primary\tA/Old",
            ]
        );
    }

    /// spec 017 FR12: what the three texts have not in this form is refused, and not left out.
    #[test]
    fn other_data_of_icu_are_refused() {
        let why = |zones: &str, types: &str, groups: &str| {
            format!("{:#}", lines(zones, types, groups).unwrap_err())
        };
        assert!(
            why(&ZONES.replace("\"0102010201\"", "\"01020102\""), TYPES, GROUPS)
                .contains("5 instants and 4 kinds")
        );
        assert!(why(&ZONES.replace("-1, 2139673464", "-1"), TYPES, GROUPS).contains("half an instant"));
        assert!(
            why(&ZONES.replace("{ \"AD\", \"AD\", \"001\" }", "{ \"AD\", \"001\" }"), TYPES, GROUPS)
                .contains("as long as each other")
        );
        assert!(why(&ZONES.replace(":int { 1 }", ":int { 7 }"), TYPES, GROUPS).contains("a link to nothing"));
        assert!(why(ZONES, &TYPES.replace("\"Etc:X\"", "\"Etc:Y\""), GROUPS).contains("Etc/Y has no clocks"));
        assert!(why(ZONES, &TYPES.replace("typeAlias", "typeAliases"), GROUPS).contains("no `typeAlias`"));
        assert!(why(ZONES, TYPES, &GROUPS.replace("\"1984-03-16 00:00\",", "")).contains("with 2 fields"));
        assert!(why(ZONES, TYPES, &GROUPS[..GROUPS.len() - 3]).contains("without an end"));
        assert!(why(ZONES, TYPES, &format!("{GROUPS}more")).contains("something behind"));
    }
}
