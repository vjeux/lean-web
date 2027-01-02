//! What the pages of OpenType list besides structures and numbers: the registries of tags, the registered features, and for each script the
//! features that are applied, the classes of its characters and the tags of its languages. `take` writes the rows into `lists.txt`, cell by
//! cell, and `gen` makes two modules from them. A cell that has another form than those that are known here stops both. In front of the rows stand the numbers of what they are made of in their section
//! (`fonts_pages::parts`), which the modules name: what these say is there then, and a section has more to say than its table.
//!
//! ```text
//! script-khmer#features/7 | features
//!   pref | Pre-base form substitution | GSUB | required
//! ```

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use fonts_pages::{Block, Page, Part, Said, Section, Table, parts, tables_of_their_own};

/// Lists in the order of the pages: the parts that they are made of, what the rows are, and the rows.
pub type Lists = Vec<(String, String, Vec<Vec<String>>)>;

const HEAD: &str = "\
# What the pages of the OpenType specification list, written by `fonts-tables take` and not by hand (spec 064 FR23).
# Not under the license of the rest of the repository: see LICENSE.md.
";

/// The address of some parts of a section: `script-khmer#features/7`, `script-khmer#shaping-features/1,2,3`.
fn place_of(
    page: &Page,
    section: &Section,
    parts: &[Part],
    is_one: impl Fn(&Part) -> bool,
) -> Result<String> {
    let own = parts.iter().zip(1..).filter(|(part, _)| is_one(part)).map(|(_, at)| format!("{at}"));
    let own = own.collect::<Vec<_>>().join(",");
    let place = format!("{}#{}", page.name, section.address);
    ensure!(!own.is_empty(), "nothing of {place} is what its list is made of");
    Ok(format!("{place}/{own}"))
}

/// The section of some parts.
fn section_of(place: &str) -> &str {
    place.split('/').next().unwrap_or(place)
}

/// The lists of all pages.
pub fn of_pages(pages: &[Page]) -> Result<Lists> {
    let mut found = Lists::new();
    for page in pages {
        let of_their_own = tables_of_their_own(page);
        for section in &page.sections {
            let whole = format!("{}#{}", page.name, section.address);
            let parts = parts(page, section, &of_their_own);
            let place = |is_one: &dyn Fn(&Part) -> bool| place_of(page, section, &parts, is_one);
            if section.title.starts_with("Tag: ") && page.name.starts_with("features_") {
                let rows = feature(section).with_context(|| whole.clone())?;
                found.push((place(&is_of_a_feature)?, "feature".to_string(), rows));
            }
            for (at, block) in section.blocks.iter().enumerate() {
                if let (Block::Code { lines, .. }, "ompl") = (block, page.name.as_str()) {
                    let rows = pairs(lines).with_context(|| whole.clone())?;
                    found.push((place(&|part| part.at == at)?, "pairs".to_string(), rows));
                }
                let Block::Table(table) = block else { continue };
                if let Some((what, rows)) = list(page, &page.tables[*table]).with_context(|| whole.clone())? {
                    // A table that is a unit by itself has no number in its section, and its suite compares it.
                    let own = match of_their_own.contains(table) {
                        true => whole.clone(),
                        false => place(&|part| part.at == at && part.said == Said::Table)?,
                    };
                    found.push((own, what.to_string(), rows));
                }
            }
            let (steps, blocks) = steps(section);
            if page.name.starts_with("script-") && !steps.is_empty() {
                found.push((place(&|part| blocks.contains(&part.at))?, "steps".to_string(), steps));
            }
        }
    }
    Ok(found)
}

/// The text of the file.
pub fn text(lists: &Lists) -> String {
    let mut out = HEAD.to_string();
    for (place, what, rows) in lists {
        let _ = writeln!(out, "\n{place} | {what}");
        for row in rows {
            let _ = writeln!(out, "{}", format!("  {}", row.join(" | ")).trim_end());
        }
    }
    out
}

/// The lists that the file has.
pub fn lists(text: &str) -> Result<Lists> {
    let mut found = Lists::new();
    for line in text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        if let Some(row) = line.strip_prefix("  ") {
            let (_, _, rows) = found.last_mut().context("a row is under no list")?;
            rows.push(
                row.split(" |").map(|cell| cell.strip_prefix(' ').unwrap_or(cell).to_string()).collect(),
            );
        } else {
            let (place, what) = line.split_once(" | ").with_context(|| format!("`{line}` is no list"))?;
            found.push((place.to_string(), what.to_string(), Vec::new()));
        }
    }
    Ok(found)
}

/// The words between two marks, which the pages write in four ways.
fn quoted(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find(['\'', '‘', '"', '“']) {
        rest = &rest[at + rest[at..].chars().next().map_or(1, char::len_utf8)..];
        let Some(end) = rest.find(['\'', '’', '"', '”']) else { break };
        found.push(rest[..end].to_string());
        rest = &rest[end + rest[end..].chars().next().map_or(1, char::len_utf8)..];
    }
    found
}

fn is_tag(text: &str) -> bool {
    text.len() == 4 && text.bytes().all(|b| (0x20..0x7F).contains(&b)) && !text.starts_with(' ')
}

/// The tags that some words name.
fn tags(text: &str) -> Vec<String> {
    quoted(text).into_iter().filter(|tag| is_tag(tag)).collect()
}

/// The tags of a list in a sentence, where a comma can stand in the place of the second mark: `'chws, 'fwid'`.
fn tags_in(sentence: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut rest = sentence;
    while let Some(at) = rest.find(['\'', '‘', '"', '“']) {
        rest = &rest[at + rest[at..].chars().next().map_or(1, char::len_utf8)..];
        let Some(tag) = rest.get(..4).filter(|tag| is_tag(tag)) else { continue };
        let is_closed = rest[4..].starts_with(['\'', '’', '"', '”']);
        if is_closed || rest[4..].starts_with(',') && !tag.contains(' ') {
            found.push(tag.to_string());
            rest = &rest[4 + rest[4..].chars().next().map_or(0, char::len_utf8)..];
        }
    }
    found
}

/// The pairs of the list of mirrored characters, `0028; 0029 # LEFT PARENTHESIS`.
fn pairs(lines: &[String]) -> Result<Vec<Vec<String>>> {
    let mut rows = Vec::new();
    for line in lines.iter().map(|line| line.split('#').next().unwrap_or_default().trim()) {
        if line.is_empty() {
            continue;
        }
        let (one, other) = line.split_once(';').with_context(|| format!("`{line}` is no pair"))?;
        let code = |code: &str| u32::from_str_radix(code.trim(), 16).map(|code| format!("{code:04X}"));
        rows.push(vec![code(one)?, code(other)?]);
    }
    Ok(rows)
}

/// The tags in a cell: those between marks, or the cell itself.
fn tags_of(cell: &str) -> Result<Vec<String>> {
    let own = tags(cell);
    if own.is_empty() { Ok(vec![one_tag(cell)?]) } else { Ok(own) }
}

fn one_tag(cell: &str) -> Result<String> {
    let bare = cell.trim().trim_matches(['\'', '‘', '’', '"', '“', '”']);
    let tag = format!("{bare:<4}");
    ensure!(is_tag(&tag), "`{cell}` is no tag");
    Ok(tag)
}

/// Which jamo a table of Hangul's page has, by its heading.
fn jamo_kind(heading: &str) -> Option<&'static str> {
    match heading.trim_matches(['*', '\\']) {
        "Leading Consonants" => Some("leading"),
        "Vowels" => Some("vowel"),
        "Trailing Consonants" => Some("trailing"),
        _ => None,
    }
}

/// What the rows of a table are, and the rows.
type Listed = (&'static str, Vec<Vec<String>>);

/// The rows of a table, if it is one of those that this module knows.
fn list(page: &Page, table: &Table) -> Result<Option<Listed>> {
    // Some pages have the names of columns in bold.
    let columns: Vec<&str> = table.columns.iter().map(|name| name.trim_matches('*')).collect();
    let cell = |row: &[String], at: usize| row.get(at).map_or("", String::as_str).trim().to_string();
    let all = || std::iter::once(&table.columns).chain(&table.rows);
    let is_script = page.name.starts_with("script-");
    Ok(Some(match &columns[..] {
        [name, ..] if page.name == "tt_instructions" && name.contains('[') => {
            let name = name.split(['[', '\\']).next().unwrap_or_default().trim();
            let row = table.rows.iter().find(|row| matches!(cell(row, 0).as_str(), "Code Range" | "Code"));
            let codes = cell(row.with_context(|| format!("{name} has no code"))?, 1);
            let codes: Vec<&str> = codes.split(['-', '–']).map(str::trim).collect();
            let row = vec![codes[0].to_string(), codes[codes.len() - 1].to_string(), name.to_string()];
            ("instruction", vec![row])
        }
        ["Script", "Script Tag", ..] => {
            // two tags of a script stand in one cell, each with what it is for
            let mut rows = Vec::new();
            for row in &table.rows {
                rows.extend(
                    tags_of(&cell(row, 1))?.into_iter().map(|tag| vec![tag, cell(row, 0), cell(row, 2)]),
                );
            }
            ("scripts", rows)
        }
        ["Language system", "Language system tag", ..] => {
            let mut rows = Vec::new();
            for row in &table.rows {
                for tag in tags_of(&cell(row, 1))? {
                    rows.push(vec![tag, cell(row, 0), cell(row, 2)]);
                }
            }
            ("languages", rows)
        }
        ["Baseline tag", ..] => {
            let rows =
                table.rows.iter().map(|row| Ok(vec![one_tag(&cell(row, 0))?])).collect::<Result<_>>()?;
            ("baselines", rows)
        }
        ["Axis tag", "Name"] => {
            let rows = table.rows.iter().map(|row| Ok(vec![one_tag(&cell(row, 0))?, cell(row, 1)]));
            ("axes", rows.collect::<Result<_>>()?)
        }
        ["Tag", "Name", "Format", "Description"] => {
            let rows =
                table.rows.iter().map(|row| Ok(vec![one_tag(&cell(row, 0))?, cell(row, 1), cell(row, 2)]));
            ("metadata", rows.collect::<Result<_>>()?)
        }
        ["Tag", "Mnemonic", "Value represented"] => {
            let rows =
                table.rows.iter().map(|row| Ok(vec![one_tag(&cell(row, 0))?, cell(row, 1), cell(row, 2)]));
            ("values", rows.collect::<Result<_>>()?)
        }
        [entry, "Tag"] if entry.ends_with(" entry") => {
            let rows = table.rows.iter().map(|row| Ok(vec![one_tag(&cell(row, 1))?, cell(row, 0)]));
            ("entries", rows.collect::<Result<_>>()?)
        }
        ["Feature", "Feature function", "Layout operation", ..] => ("features", features(table)?),
        [first, ..] if first.starts_with("Registered tags for") => {
            ("languages of scripts", registered(table)?)
        }
        [name, ..] if page.name == "script-hangul" && jamo_kind(name).is_some() => {
            let kind = jamo_kind(name).unwrap_or_default();
            let mut rows = Vec::new();
            for row in &table.rows {
                let words = row.join(" ");
                let codes = code_points(&words)?;
                if !words.contains("Code point") && !codes.is_empty() {
                    rows.push(vec![kind.to_string(), written(&codes)]);
                }
            }
            (if kind == "leading" { "jamos" } else { "more jamos" }, rows)
        }
        ["Class", "Description", "Code points"] => {
            let row = |row: &Vec<String>| {
                Ok(vec![cell(row, 0).replace(' ', ""), written(&code_points(&cell(row, 2))?)])
            };
            ("classes", table.rows.iter().map(row).collect::<Result<_>>()?)
        }
        ["Class", "Subclass", "Member Characters"] | ["Class", "Sub-class", "Members", "Comment"] => {
            let mut class = String::new();
            let mut rows = Vec::new();
            for row in &table.rows {
                // a class that goes on has an empty cell, or a cell less
                let row: Vec<String> = if row.len() < columns.len() {
                    [&[String::new()], &row[..]].concat()
                } else {
                    row.clone()
                };
                if !cell(&row, 0).is_empty() {
                    class = cell(&row, 0);
                }
                rows.push(vec![class.clone(), cell(&row, 1), written(&code_points(&cell(&row, 2))?)]);
            }
            ("classes of two names", rows)
        }
        ["Code point", "Description"] => {
            let row = |row: &Vec<String>| Ok(vec![written(&code_points(&cell(row, 0))?), cell(row, 1)]);
            ("recommended", table.rows.iter().map(row).collect::<Result<_>>()?)
        }
        [first, second]
            if first.trim_matches('_') == "Characters" && second.trim_matches('_') == "Reorder Class" =>
        {
            let row = |row: &Vec<String>| {
                let class = cell(row, 1).replace(['/', ' '], "").replace("BeforeSub", "BeforeSubscript");
                let class = class.replace("Subscriptscript", "Subscript");
                let kind = if cell(row, 0).contains("reph") { "reph" } else { "" };
                Ok(vec![class, written(&code_points(&cell(row, 0))?), kind.to_string()])
            };
            ("reorder", table.rows.iter().map(row).collect::<Result<_>>()?)
        }
        ["Sigla", "USE class" | "USE subclass", "Derivation"] => {
            let mut sigla = String::new();
            let mut rows = Vec::new();
            for row in &table.rows {
                if !cell(row, 0).is_empty() {
                    sigla = cell(row, 0).trim_matches('*').to_string();
                }
                rows.push(vec![sigla.clone(), cell(row, 1), cell(row, 2).replace('|', "/")]);
            }
            (if columns[1] == "USE class" { "derived" } else { "derived by position" }, rows)
        }
        [_, second]
            if is_script
                && second.contains('(')
                && code_points(second).is_ok_and(|codes| !codes.is_empty()) =>
        {
            let mut rows = Vec::new();
            for row in all() {
                let (name, says) = (cell(row, 0), cell(row, 1));
                // `K` and what stands for classes and not for characters
                let codes = says.rsplit_once('(').map_or(Ok(Vec::new()), |(_, codes)| code_points(codes))?;
                if name.chars().all(|c| c.is_ascii_alphanumeric()) && name != "K" && !codes.is_empty() {
                    rows.push(vec![name, written(&codes)]);
                }
            }
            ("classes", rows)
        }
        _ => return Ok(None),
    }))
}

/// The features of a script in the order of its table: the tag, what it does, the table that has it, and whether it is required, on or off.
fn features(table: &Table) -> Result<Vec<Vec<String>>> {
    let states: Vec<&str> = table.columns.iter().skip(3).map(|name| name.trim_matches('*')).collect();
    let mut rows = Vec::new();
    let mut group = String::new();
    for row in &table.rows {
        let cell = |at: usize| row.get(at).map_or("", String::as_str).trim();
        if !["GSUB", "GPOS"].contains(&cell(2)) {
            group = cell(0).trim_matches(['*', ':']).to_string();
            continue;
        }
        let marked =
            (3..row.len()).find(|at| cell(*at).eq_ignore_ascii_case("x")).and_then(|at| states.get(at - 3));
        let state = match marked {
            Some(&"Required" | &"Always applied") => "required",
            Some(&"On by default") => "on",
            Some(&"Off by default") => "off",
            Some(other) => bail!("no feature is `{other}`"),
            None if group.contains("Discretionary") => "on",
            None if states.is_empty() => "required",
            None => "optional",
        };
        rows.push(vec![one_tag(cell(0))?, cell(1).to_string(), cell(2).to_string(), state.to_string()]);
    }
    Ok(rows)
}

/// The languages of the scripts of a page: the tag of the script, that of the language, and its name.
fn registered(table: &Table) -> Result<Vec<Vec<String>>> {
    let mut script = String::new();
    let mut rows = Vec::new();
    for row in &table.rows {
        let cells: Vec<&str> = row.iter().map(|cell| cell.trim()).collect();
        let is_quoted = |cell: &str| cell.starts_with(['"', '“', '\'', '‘']);
        if cells.len() == 2 && cells[0] != "Script" {
            rows.push(vec![
                one_tag(cells[1])?,
                String::new(),
                cells[0].trim_start_matches(['\\', '*']).to_string(),
            ]);
            continue;
        }
        if cells.first().is_some_and(|cell| is_quoted(cell)) {
            script = one_tag(cells[0])?;
        }
        let Some(language) = cells
            .get(2)
            .filter(|cell| !cell.is_empty() && !cell.contains("tag") && !cell.starts_with("languages with"))
        else {
            continue;
        };
        rows.push(vec![
            script.clone(),
            one_tag(language)?,
            cells[3].trim_start_matches(['\\', '*']).to_string(),
        ]);
    }
    Ok(rows)
}

/// The features that a section says are applied, in their order: under which words, and the tag; and the blocks that have them.
fn steps(section: &Section) -> (Vec<Vec<String>>, BTreeSet<usize>) {
    let (mut stage, mut rows, mut blocks) = ((None, String::new()), Vec::new(), BTreeSet::new());
    // a section about one feature has only what that is for
    let is_of_one =
        |block: &Block| matches!(block, Block::Text(words) if words.text().starts_with("Feature Tag:"));
    if section.blocks.iter().any(is_of_one) {
        return (rows, blocks);
    }
    for (at, block) in section.blocks.iter().enumerate() {
        let (Block::Text(words) | Block::Step(words) | Block::Heading(words)) = block else { continue };
        let words = words.text();
        let words = words.trim_start_matches('•');
        if let Some(rest) = words.strip_prefix("Apply feature") {
            let tag = quoted(rest)
                .into_iter()
                .next()
                .or_else(|| rest.split('\'').next().map(|tag| tag.trim().to_string()));
            if let Some(tag) = tag {
                rows.push(vec![stage.1.clone(), tag.trim_matches('_').to_string()]);
                blocks.extend(stage.0.into_iter().chain([at]));
            }
        } else if words.len() < 60 {
            let bare =
                words.split_once(". ").filter(|(mark, _)| mark.len() == 1).map_or(words, |(_, rest)| rest);
            stage = (Some(at), bare.trim_end_matches(':').to_string());
        }
    }
    (rows, blocks)
}

/// Code points that a page does not have as they are meant, each with what is read there: `docs/spec-issues/opentype-gujarati-vowel-sign-e.md`.
const CORRECTIONS: [(&str, &str); 1] = [("0AC5, 0AC, 0AC8", "0AC5, 0AC7, 0AC8")];

/// `U+0E31, U+0E34 - 0E37` or `1A00-1A16`: the first and the last code point of each range. A word that looks like a code point and is none stops it, as it would
/// be lost otherwise.
fn code_points(text: &str) -> Result<Vec<(u32, u32)>> {
    let text = CORRECTIONS.iter().find(|(says, _)| *says == text.trim()).map_or(text, |(_, meant)| meant);
    let clean: String = text
        .replace("U+", " ")
        .replace("u+", " ")
        .replace(['–', '‒'], "-")
        .replace(['(', ')', ',', ';', '+'], " ");
    let mut found: Vec<(u32, u32)> = Vec::new();
    let mut is_range = false;
    for word in clean.replace('-', " - ").split_whitespace() {
        if word == "-" {
            is_range = !found.is_empty();
            continue;
        }
        let is_code = (4..=5).contains(&word.len())
            && word.chars().all(|c| c.is_ascii_digit() || ('A'..='F').contains(&c));
        ensure!(
            is_code
                || word.len() < 3
                || !word.starts_with('0')
                || !word.chars().all(|c| c.is_ascii_hexdigit()),
            "`{word}` in `{text}` is no code point"
        );
        // `0F7A–D` is short for `0F7A–0F7D`
        let is_short = is_range && word.len() == 1 && word.chars().all(|c| c.is_ascii_hexdigit());
        if is_short {
            let (first, _) = found.pop().context("a range begins")?;
            found.push((first, first & !0xF | u32::from_str_radix(word, 16)?));
        } else if is_code {
            let code = u32::from_str_radix(word, 16)?;
            match found.pop() {
                Some((first, _)) if is_range => found.push((first, code)),
                last => found.extend(last.into_iter().chain([(code, code)])),
            }
        }
        is_range = false;
    }
    ensure!(found.iter().all(|(first, last)| first <= last), "`{text}` has a range that goes back");
    Ok(found)
}

fn written(codes: &[(u32, u32)]) -> String {
    let one = |(first, last): &(u32, u32)| {
        if first == last { format!("{first:04X}") } else { format!("{first:04X}-{last:04X}") }
    };
    codes.iter().map(one).collect::<Vec<_>>().join(" ")
}

/// The words of a sentence that turns other features off.
const IS_OFF: [&str; 3] =
    ["mutually exclusive to", "should be disabled", "should be deactivated for that run"];

/// Whether all that a sentence about a registered feature says is in its definition: its name, when it is on, and the features that it turns off.
fn is_of_a_feature(part: &Part) -> bool {
    let words = part.words.as_str();
    let is_off = IS_OFF.iter().any(|say| words.contains(say)) && !words.starts_with("If any of those");
    let has_others = !tags_in(words).is_empty()
        || words.contains("most other features")
        || words.contains("all other substitution");
    words.starts_with("Friendly name:")
        || words.starts_with("UI suggestion:")
            && STATES.iter().any(|(_, all)| all.iter().any(|say| words.contains(say)))
        || is_off && has_others
        || words.starts_with("Exceptions include")
}

/// What a registered feature is: its tag or two tags, its name, when it is on, the types of lookups that it is made with, and the features
/// that are turned off when it is on. Each is a row with its kind in front.
fn feature(section: &Section) -> Result<Vec<Vec<String>>> {
    let own = tags(&section.title);
    ensure!(!own.is_empty(), "no tag in `{}`", section.title);
    let mut rows = vec![vec!["tag".to_string(), own.join(" ")]];
    let words: Vec<String> = section
        .blocks
        .iter()
        .filter_map(|block| match block {
            Block::Text(words) | Block::Step(words) => Some(words.text()),
            _ => None,
        })
        .collect();
    let of = |name: &str| words.iter().find_map(|words| words.strip_prefix(name)).map(str::trim);
    rows.push(vec!["name".into(), of("Friendly name:").context("a feature has a name")?.to_string()]);
    if let Some(says) = of("UI suggestion:") {
        rows.push(vec!["state".into(), state(says)?.to_string()]);
    }
    let made =
        of("Recommended implementation:").or_else(|| of("Required implementation:")).unwrap_or_default();
    for table in ["GSUB", "GPOS"] {
        let types = lookup_types(made, table);
        if !types.is_empty() {
            rows.push(vec![table.to_string(), types.iter().map(u8::to_string).collect::<Vec<_>>().join(" ")]);
        }
    }
    let mut others = BTreeSet::new();
    let mut exceptions = BTreeSet::new();
    // a sentence goes on behind `e.g. `
    let words: Vec<String> = words.iter().map(|words| words.replace("e.g. ", "e.g., ")).collect();
    for sentence in words.iter().flat_map(|words| words.split(". ")) {
        if IS_OFF.iter().any(|say| sentence.contains(say)) && !sentence.starts_with("If any of those") {
            others.extend(tags_in(sentence).into_iter().filter(|tag| !own.contains(tag)));
            if sentence.contains("most other features") {
                others.insert("*".to_string());
            }
            if sentence.contains("all other substitution") {
                others.insert("GSUB".to_string());
            }
        }
        if sentence.starts_with("Exceptions include") {
            exceptions.extend(tags_in(sentence));
        }
    }
    if !others.is_empty() {
        rows.push(vec!["excludes".into(), others.into_iter().collect::<Vec<_>>().join(" ")]);
    }
    if !exceptions.is_empty() {
        rows.push(vec!["exceptions".into(), exceptions.into_iter().collect::<Vec<_>>().join(" ")]);
    }
    Ok(rows)
}

/// The words that say when a feature is on.
const STATES: [(&str, &[&str]); 3] = [
    (
        "hidden",
        &[
            "not generally be exposed",
            "not normally be exposed",
            "direct user control is not required",
            "is mandatory",
        ],
    ),
    ("off", &["off by default", "be inactive by default"]),
    ("on", &["be active by default", "on by default", "enabled by default"]),
];

/// When a feature is on, as its page suggests it: always and not for the user to say, by default, not by default, or as an application likes.
fn state(says: &str) -> Result<&'static str> {
    let has = |words: &[&str]| words.iter().any(|words| says.contains(words));
    if let Some((state, _)) = STATES.iter().find(|(_, words)| has(words)) {
        return Ok(state);
    }
    Ok(match () {
        () if has(&[
            "active or inactive by default",
            "should not be used in combination with",
            "The application should indicate to the user",
            "It would be good to apply this feature",
            "When a user selects text and applies an Italic style",
        ]) =>
        {
            "free"
        }
        () => {
            let known = [
                "None",
                "This feature",
                "The application",
                "Applications",
                "In ",
                "Optimally, the application",
            ];
            ensure!(
                known.iter().any(|start| says.starts_with(start)),
                "a suggestion of another form: `{says}`"
            );
            "free"
        }
    })
}

/// The numbers after `GSUB lookup type` and the like.
fn lookup_types(text: &str, table: &str) -> Vec<u8> {
    let mut found = BTreeSet::new();
    for (at, _) in text.match_indices(table) {
        let rest = text[at + 4..].trim_start().trim_start_matches("lookup").trim_start();
        let Some(rest) = rest.strip_prefix("type") else { continue };
        let numbers: String = rest
            .chars()
            .take_while(|c| c.is_ascii_digit() || " ,s".contains(*c) || "or".contains(*c))
            .collect();
        found.extend(
            numbers.split(|c: char| !c.is_ascii_digit()).filter_map(|number| number.parse::<u8>().ok()),
        );
    }
    found.into_iter().filter(|number| (1..=9).contains(number)).collect()
}

/// `script-khmer` as a name of Lean.
fn script_name(page: &str) -> String {
    let word = page.trim_start_matches("script-");
    word[..1].to_uppercase() + &word[1..]
}

fn string(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

fn strings<'a>(words: impl Iterator<Item = &'a str>) -> String {
    format!("[{}]", words.map(string).collect::<Vec<_>>().join(", "))
}

/// `09B0 09F0-09F3` as `[(0x09B0, 0x09B0), (0x09F0, 0x09F3)]`.
fn ranges(codes: &str) -> String {
    let one = |range: &str| {
        let (first, last) = range.split_once('-').unwrap_or((range, range));
        format!("(0x{first}, 0x{last})")
    };
    format!("[{}]", codes.split_whitespace().map(one).collect::<Vec<_>>().join(", "))
}

/// Rows of a list of Lean, as many on a line as there is room for.
pub fn filled(items: &[String]) -> String {
    let mut out = String::from("[");
    let mut width = 1;
    for (at, item) in items.iter().enumerate() {
        if at > 0 {
            out.push(',');
            width += 1;
            if width + item.len() + 2 > 138 {
                out.push_str("\n  ");
                width = 2;
            } else {
                out.push(' ');
                width += 1;
            }
        }
        out.push_str(item);
        width += item.len();
    }
    out + "]"
}

const REGISTRY: &str = "-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.\n\
    import Fonts.Layout.Registry\n\n/-!\n# The registries of tags\n\nWhat the pages of the OpenType specification register: scripts, languages, \
    baselines, axes, metadata, metrics that change, and\nfeatures with what their pages say of them.\n-/\n\nnamespace Fonts.Registry\n";

const SCRIPTS: &str = "-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.\n\
    import Fonts.Layout.Registry\n\n/-!\n# What the pages about scripts list\n\nFor each script the features in their order, the stages in which they \
    are applied, the classes of characters, where some of them\nare put, its languages, and characters that a font is to have.\n-/\n\n\
    namespace Fonts.Scripts\n";

const INSTRUCTIONS: &str = "\
/-! # The instructions of TrueType

Written by `fonts-tables gen` from what the page `tt_instructions` lists, and not by hand. -/

namespace Fonts.TrueType

/-- The instructions by their names. One with flags has several codes, which count its flags. -/
";

/// The three modules.
pub fn modules(lists: &Lists) -> Result<Vec<(String, String)>> {
    let mut registry = REGISTRY.to_string();
    let mut instructions: Vec<Vec<String>> = Vec::new();
    let mut features: Vec<String> = Vec::new();
    let mut scripts = SCRIPTS.to_string();
    let mut open = String::new();
    let mut given: BTreeSet<String> = BTreeSet::new();
    for (place, what, rows) in lists {
        let cell = |row: &[String], at: usize| row.get(at).cloned().unwrap_or_default();
        let page = place.split('#').next().unwrap_or_default();
        if what == "feature" {
            features.push(registered_feature(place, rows, &mut registry)?);
            continue;
        }
        if what == "instruction" {
            instructions.extend(rows.iter().cloned());
            continue;
        }
        if what == "pairs" {
            let pair = |row: &Vec<String>| format!("(0x{}, 0x{})", cell(row, 0), cell(row, 1));
            let pairs: Vec<String> = rows.iter().map(pair).collect();
            let _ = write!(
                registry,
                "\n/-- The characters whose glyph is the mirror image of that of another character. (`{place}`) -/\ndef mirrored : List (Nat × Nat) :=\n  {}\n",
                filled(&pairs)
            );
            continue;
        }
        if !page.starts_with("script-") {
            let (name, says) = match what.as_str() {
                "scripts" => ("scripts".to_string(), "The tag of each script, and its name."),
                "languages" => (
                    "languages".to_string(),
                    "The tag of each language system, its name, and the languages of ISO 639 that it is for, or what else the page says of it.",
                ),
                "baselines" => ("baselines".to_string(), "The tags of baselines."),
                "axes" => ("axes".to_string(), "The registered axes and their names."),
                "metadata" => {
                    ("metadata".to_string(), "The tags of metadata, with their names and what their data is.")
                }
                "values" if given.insert(format!("{} values", section_of(place))) => (
                    "metrics".to_string(),
                    "The tags of the values that `MVAR` can change, in the order of the values that they stand for.",
                ),
                "values" => ("metricsByTag".to_string(), "The same in the order of the tags."),
                "entries" => (
                    format!("{page}Metrics"),
                    "The fields of the table that `MVAR` can change, each with its tag.",
                ),
                other => bail!("nothing is made of `{other}`"),
            };
            let row = |row: &Vec<String>| {
                format!("({})", row.iter().map(|cell| string(cell)).collect::<Vec<_>>().join(", "))
            };
            let types = vec!["String"; rows.first().map_or(1, Vec::len)].join(" × ");
            let rows: Vec<String> = rows.iter().map(row).collect();
            let _ = write!(
                registry,
                "\n/-- {says} (`{place}`) -/\ndef {name} : List ({types}) :=\n  {}\n",
                filled(&rows)
            );
            continue;
        }
        let script = script_name(page);
        if open != script {
            if !open.is_empty() {
                let _ = writeln!(scripts, "\nend {open}");
            }
            let _ = writeln!(scripts, "\nnamespace {script}");
            open = script;
        }
        let mut places = place.clone();
        let (name, type_, says, items): (&str, &str, &str, Vec<String>) = match what.as_str() {
            "features" => {
                let row = |row: &Vec<String>| {
                    format!("⟨{}, {}, .{}⟩", string(&cell(row, 0)), cell(row, 2) == "GPOS", cell(row, 3))
                };
                (
                    "features",
                    "List ScriptFeature",
                    "The features in the order in which they are applied.",
                    rows.iter().map(row).collect(),
                )
            }
            "steps" => {
                let mut stages: Vec<(String, Vec<String>)> = Vec::new();
                for row in rows {
                    let (stage, tag) = (cell(row, 0), cell(row, 1));
                    match stages.last_mut().filter(|(name, _)| *name == stage) {
                        Some((_, tags)) => tags.push(tag),
                        None => stages.push((stage, vec![tag])),
                    }
                }
                let row = |(name, tags): &(String, Vec<String>)| {
                    format!("({}, {})", string(name), strings(tags.iter().map(String::as_str)))
                };
                let has = |tag: &str| rows.iter().any(|row| cell(row, 1) == tag);
                let name = match () {
                    () if ["kern", "mark", "abvm", "dist", "blwm"].iter().any(|tag| has(tag)) => {
                        "positioning"
                    }
                    () if given.contains(&format!("{page} substitution")) => "presentation",
                    () => "substitution",
                };
                given.insert(format!("{page} {name}"));
                let says = "The stages in which features are applied, each with its features in their order.";
                (name, "List (String × List String)", says, stages.iter().map(row).collect())
            }
            "classes" => {
                let row =
                    |row: &Vec<String>| format!("({}, {})", string(&cell(row, 0)), ranges(&cell(row, 1)));
                ("classes", "NamedClasses", "The classes of its characters.", rows.iter().map(row).collect())
            }
            "classes of two names" => {
                let row = |row: &Vec<String>| {
                    let name = format!("{} {}", cell(row, 0), cell(row, 1));
                    format!("({}, {})", string(name.trim()), ranges(&cell(row, 2)))
                };
                (
                    "classes",
                    "NamedClasses",
                    "The classes of its characters, each with the class inside of it.",
                    rows.iter().map(row).collect(),
                )
            }
            "reorder" => {
                let row = |row: &Vec<String>| {
                    let is_reph = if cell(row, 2) == "reph" { ", true" } else { "" };
                    format!(
                        "⟨.{}, {}{}⟩",
                        cell(row, 0),
                        ranges(&cell(row, 1)),
                        if is_reph.is_empty() { ", false" } else { is_reph }
                    )
                };
                (
                    "reordered",
                    "List Reordered",
                    "Where characters are put in a syllable.",
                    rows.iter().map(row).collect(),
                )
            }
            "languages of scripts" => {
                let row = |row: &Vec<String>| {
                    format!("({})", row.iter().map(|cell| string(cell)).collect::<Vec<_>>().join(", "))
                };
                (
                    "languages",
                    "List (String × String × String)",
                    "The tags of its script and languages, and their names.",
                    rows.iter().map(row).collect(),
                )
            }
            "recommended" => {
                let row = |row: &Vec<String>| format!("(0x{}, {})", cell(row, 0), string(&cell(row, 1)));
                (
                    "recommended",
                    "List (Nat × String)",
                    "Characters that a font is to have.",
                    rows.iter().map(row).collect(),
                )
            }
            "jamos" | "more jamos" => {
                // the page has a table for each kind
                if what == "more jamos" {
                    continue;
                }
                let own: Vec<_> =
                    lists.iter().filter(|(own, ..)| section_of(own) == section_of(place)).collect();
                let own = own.into_iter().filter(|(_, what, _)| what.ends_with("jamos"));
                let rows: Vec<&Vec<String>> = own.clone().flat_map(|(_, _, rows)| rows).collect();
                let numbers: Vec<&str> =
                    own.filter_map(|(place, ..)| Some(place.split_once('/')?.1)).collect();
                places = format!("{}/{}", section_of(place), numbers.join(","));
                let row = |row: &&Vec<String>| {
                    let codes = cell(row, 1)
                        .split(' ')
                        .map(|code| format!("0x{code}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("({}, [{codes}])", string(&cell(row, 0)))
                };
                (
                    "jamos",
                    "List (String × List Nat)",
                    "The letters and the sequences of them that make one jamo.",
                    rows.iter().map(row).collect(),
                )
            }
            "derived" | "derived by position" => {
                let row = |row: &Vec<String>| -> Result<String> {
                    let all: Vec<String> = cell(row, 2)
                        .split("; ")
                        .filter_map(|says| condition(says).transpose())
                        .collect::<Result<_>>()?;
                    Ok(format!("({}, [{}])", string(&cell(row, 0)), all.join(", ")))
                };
                let name = if what == "derived" { "derivations" } else { "positions" };
                let says = "Classes by the properties of Unicode that they follow from: one of the conditions of a row holds.";
                (name, "List (String × List Condition)", says, rows.iter().map(row).collect::<Result<_>>()?)
            }
            other => bail!("nothing is made of `{other}`"),
        };
        ensure!(given.insert(format!("{page} made {name}")), "{page} has `{name}` twice");
        let _ =
            write!(scripts, "\n/-- {says} (`{places}`) -/\ndef {name} : {type_} :=\n  {}\n", filled(&items));
    }
    let _ = write!(
        registry,
        "\n/-- All registered features, in the order of their tags. -/\ndef features : List RegisteredFeature :=\n  {}\n\nend Fonts.Registry\n",
        filled(&features)
    );
    let _ = writeln!(scripts, "\nend {open}\n\nend Fonts.Scripts");
    let names: Vec<String> = instructions.iter().map(|row| format!("| {}", row[2])).collect();
    let codes: Vec<String> =
        instructions.iter().map(|row| format!("({}, {}, .{})", row[0], row[1], row[2])).collect();
    let mut names_of = String::new();
    // one on a line, so that marks can name them
    names.iter().for_each(|name| names_of.push_str(&format!("  {name}\n")));
    let program = format!(
        "{INSTRUCTIONS}inductive Instruction where\n{names_of}deriving DecidableEq, Repr, Inhabited\n\n/-- The first and the last code of each instruction. -/\ndef Instruction.codes : List (Nat × Nat × Instruction) :=\n  {}\n\nend Fonts.TrueType\n",
        filled(&codes)
    );
    Ok(vec![
        ("Registry.lean".to_string(), registry),
        ("Scripts.lean".to_string(), scripts),
        ("Instructions.lean".to_string(), program),
    ])
}

/// A feature as a definition, whose name comes back.
fn registered_feature(place: &str, rows: &[Vec<String>], out: &mut String) -> Result<String> {
    let of = |kind: &str| rows.iter().find(|row| row[0] == kind).map(|row| row[1].as_str());
    let own: Vec<&str> = of("tag").context("a feature has a tag")?.split(' ').collect();
    let name = format!("Feature.{}", own[0]);
    let activation = match of("state") {
        Some("hidden") => "always",
        Some(state) => state,
        None => "free",
    };
    let numbers = |table: &str| of(table).map(|types| format!("[{}]", types.replace(' ', ", ")));
    let mut fields = vec![
        format!("tags := {}", strings(own.iter().copied())),
        format!("name := {}", string(of("name").unwrap_or_default().trim_end_matches('.'))),
        format!("activation := .{activation}"),
    ];
    fields.extend(numbers("GSUB").map(|types| format!("gsub := {types}")));
    fields.extend(numbers("GPOS").map(|types| format!("gpos := {types}")));
    fields.extend(of("excludes").map(|others| format!("excludes := {}", strings(others.split(' ')))));
    fields.extend(of("exceptions").map(|others| format!("exceptions := {}", strings(others.split(' ')))));
    let _ = write!(out, "\n/-- `{place}` -/\ndef {name} : RegisteredFeature where\n");
    for field in fields {
        let _ = writeln!(out, "  {field}");
    }
    Ok(name)
}

/// `UISC = Bindu & UGC != Lo` or `U+2015, U+2022` as a condition of `Fonts.Layout.Registry`. A row that says it in words has none: it is what
/// all others leave.
fn condition(says: &str) -> Result<Option<String>> {
    if says.starts_with("Any ") || says.starts_with("White space") {
        return Ok(None);
    }
    let (says, except) = match says.split_once("except") {
        Some((says, codes)) => (says.trim().trim_end_matches(','), code_points(codes)?),
        None => (says, Vec::new()),
    };
    let mut fields = Vec::new();
    if says.starts_with("U+") {
        fields.push(format!("characters := {}", ranges(&written(&code_points(says)?))));
    } else {
        for part in says.split(" & ") {
            let (name, value) = part.split_once('=').with_context(|| format!("`{says}` is no condition"))?;
            let (name, is_not) =
                name.trim().strip_suffix('!').map_or((name.trim(), false), |name| (name.trim(), true));
            let value = value.split('(').next().unwrap_or_default().replace(", or ", ", ");
            let values = strings(value.split(", ").map(str::trim));
            let field = match (name, is_not) {
                ("UISC" | "ESC", false) => "syllabic",
                ("UIPC", false) => "positional",
                ("AJT", false) => "joining",
                ("UGC", false) => "category",
                ("UGC", true) => "notCategory",
                _ => bail!("`{says}` is about no property that is known"),
            };
            fields.push(format!("{field} := {values}"));
        }
    }
    if !except.is_empty() {
        fields.push(format!("except_ := {}", ranges(&written(&except))));
    }
    Ok(Some(format!("{{ {} }}", fields.join(", "))))
}

/// The files that Microsoft publishes beside the page of its Universal Shaping Engine, as they are: values of two properties of Unicode in
/// the place of its own, and sequences that are no clusters.
pub const OVERRIDES: [(&str, &str); 3] = [
    ("IndicSyllabicCategory-Additional.txt", "syllabic"),
    ("IndicPositionalCategory-Additional.txt", "positional"),
    ("IndicShapingInvalidCluster.txt", "invalid"),
];

/// The module of these files.
pub fn overrides(directory: &Path) -> Result<(String, String)> {
    let mut out = "-- Written by `fonts-tables gen` from the data files of the Universal Shaping Engine, and not by hand.\n\
        import Fonts.Layout.Registry\n\n/-!\n# The data files of the Universal Shaping Engine\n\nWhat takes the place of Unicode's values for \
        two properties, and the sequences that are no clusters\n(`script-use#overrides-to-unicode-categories`,\n\
        `script-use#independent-vowel-iv-plus-dependent-vowel-constraints-dv/3`).\n-/\n\nnamespace Fonts.Scripts.Use\n"
        .to_string();
    for (file, name) in OVERRIDES {
        let path = directory.join(file);
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let mut rows = Vec::new();
        for line in text
            .lines()
            .map(|line| line.split('#').next().unwrap_or_default().trim())
            .filter(|line| !line.is_empty())
        {
            let (codes, value) = line.split_once(';').with_context(|| format!("`{line}` of {file}"))?;
            let code = |code: &str| u32::from_str_radix(code, 16).map(|code| format!("0x{code:04X}"));
            if name == "invalid" {
                let codes = codes.split_whitespace().map(code).collect::<Result<Vec<_>, _>>()?;
                rows.push(format!("[{}]", codes.join(", ")));
            } else {
                let codes = codes.trim();
                let (first, last) = codes.split_once("..").unwrap_or((codes, codes));
                rows.push(format!("({}, {}, {})", code(first)?, code(last)?, string(value.trim())));
            }
        }
        let type_ = if name == "invalid" { "List (List Nat)" } else { "List (Nat × Nat × String)" };
        let _ = write!(out, "\n/-- `{file}` -/\ndef {name} : {type_} :=\n  {}\n", filled(&rows));
    }
    Ok(("Overrides.lean".to_string(), out + "\nend Fonts.Scripts.Use\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: what a page lists comes out row by row, with the tags of a cell apart, comes back from the file, and becomes Lean. What has another form stops it.
    #[test]
    fn lists_come_back() {
        let page = |text: &str| fonts_pages::page("scripttags", text);
        let text = "# Tags\n\n| Script | Script Tag | Note |\n| --- | --- | --- |\n| Arabic | 'arab' |  |\n| Bangla | 'beng', 'bng2' | two |\n| Yi | yi |  |\n\n\
                    | Baseline tag | Used by |\n| --- | --- |\n| 'hang' | all |\n";
        let lists = of_pages(&[page(text)]).unwrap();
        let shown = self::text(&lists);
        assert!(shown.ends_with(
            "scripttags#/1 | scripts\n  arab | Arabic |\n  beng | Bangla | two\n  bng2 | Bangla | two\n  yi   | Yi |\n\nscripttags#/2 | baselines\n  hang\n"
        ), "{shown}");
        assert_eq!(self::lists(&shown).unwrap(), lists);
        let module = modules(&lists).unwrap().swap_remove(0).1;
        assert!(module.contains("def scripts : List (String × String × String) :=\n  [(\"arab\", \"Arabic\", \"\"), (\"beng\", \"Bangla\", \"two\"),"), "{module}");
        assert!(module.contains("def baselines : List (String) :=\n  [(\"hang\")]"), "{module}");
        assert!(of_pages(&[page(&text.replace("'arab'", "'arabic'"))]).is_err());
        assert!(self::lists("  a row\n").is_err() && self::lists("no list\n").is_err());
        assert!(modules(&vec![("page#a".into(), "something".into(), vec![])]).is_err());
    }

    /// spec 064 FR23: a registered feature has its tags, its name, whether it is on, the lookups that make it and the features that it excludes.
    #[test]
    fn features_come_with_what_they_say() {
        let text = "# Features\n\n## Tag: 'halt'\n\n**Friendly name:** Alternate Half Widths\n\n**Recommended implementation:** The font has a GPOS lookup type 1.\n\n\
                    **UI suggestion:** This feature should be off by default.\n\n**Feature interaction:** This feature is mutually exclusive to 'fwid' and 'halt'.\n";
        let page = fonts_pages::page("features_fj", &text.replace("**", ""));
        let lists = of_pages(&[page]).unwrap();
        let module = modules(&lists).unwrap().swap_remove(0).1;
        assert!(module.contains("/-- `features_fj#tag-halt/1,3,4` -/"), "{module}");
        for says in [
            "def Feature.halt : RegisteredFeature where",
            "tags := [\"halt\"]",
            "name := \"Alternate Half Widths\"",
            "activation := .off",
            "gpos := [1]",
            "excludes := [\"fwid\"]",
        ] {
            assert!(module.contains(says), "{says}: {module}");
        }
        assert!(module.contains("def features : List RegisteredFeature :=\n  [Feature.halt]"));
        assert!(state("Something else.").is_err());
    }

    /// spec 064 FR23: code points stand in cells alone, as ranges, and as short ones. A digit too few is a slip of the page, which has to be known here.
    #[test]
    fn code_points_of_a_cell() {
        assert_eq!(
            code_points("U+0901, 0903–0905; (093C)").unwrap(),
            [(0x901, 0x901), (0x903, 0x905), (0x93C, 0x93C)]
        );
        assert_eq!(code_points("0F7A–D").unwrap(), [(0xF7A, 0xF7D)]);
        assert_eq!(code_points("0AC5, 0AC, 0AC8").unwrap(), [(0xAC5, 0xAC5), (0xAC7, 0xAC7), (0xAC8, 0xAC8)]);
        assert!(code_points("0AC5, 0AC").is_err() && code_points("0905-0903").is_err());
    }
}
