//! Compare the tables of entries of ISO 32000-2 with the Arlington PDF Model (spec 070 FR3, FR21, DEC-4).
//!
//! Arlington is a comparison oracle and no source: ISO 32000-2 decides. The report names every table and key that
//! both have, and every discrepancy by kind, so that each can be looked up in the text.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};

use crate::Text;
use crate::entries::{Entry, terms};
use crate::lean;
use crate::text::Table;

/// The twelve columns of an Arlington TSV, in order. The last is `Note` in the files.
const COLUMNS: [&str; 12] = [
    "Key",
    "Type",
    "SinceVersion",
    "DeprecatedIn",
    "Required",
    "IndirectReference",
    "Inheritable",
    "DefaultValue",
    "PossibleValues",
    "SpecialCase",
    "Link",
    "Note",
];

/// One row of an Arlington TSV.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub key: String,
    pub types: String,
    pub since: String,
    pub deprecated: String,
    pub required: String,
    pub indirect: String,
    pub inheritable: String,
    pub default: String,
    pub possible: String,
    pub special: String,
    pub link: String,
    pub note: String,
}

/// One Arlington object: a dictionary TSV, or an array that is skipped for this comparison.
#[derive(Clone, Debug)]
pub struct Object {
    pub name: String,
    pub rows: Vec<Row>,
    pub is_array: bool,
}

/// What ISO 32000-2 says of one key, as the reader of the tables has it.
#[derive(Clone, Debug)]
struct IsoKey {
    names: Vec<String>,
    kinds: BTreeSet<String>,
    required: Required,
    since: Option<(u8, u8)>,
    inheritable: bool,
    values: BTreeSet<String>,
    is_closed: bool,
    is_every: bool,
}

/// Whether a key has to be there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Required {
    Must,
    May,
    Depends,
}

/// One table of entries of ISO 32000-2.
#[derive(Clone, Debug)]
struct IsoTable {
    number: String,
    name: String,
    keys: Vec<IsoKey>,
}

/// A discrepancy, of one kind, for one table and key.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Discrepancy {
    pub kind: Kind,
    pub table: String,
    pub object: String,
    pub key: String,
    pub iso: String,
    pub arlington: String,
}

/// The kinds of discrepancy that FR21 asks to look up in the text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    MissingKey,
    ExtraKey,
    Required,
    Version,
    Type,
    Inheritable,
    Values,
    UnmappedTable,
    UnmappedObject,
}

impl Kind {
    fn as_str(self) -> &'static str {
        match self {
            Kind::MissingKey => "missing-key",
            Kind::ExtraKey => "extra-key",
            Kind::Required => "required-mismatch",
            Kind::Version => "version-mismatch",
            Kind::Type => "type-mismatch",
            Kind::Inheritable => "inheritable-mismatch",
            Kind::Values => "values-mismatch",
            Kind::UnmappedTable => "unmapped-table",
            Kind::UnmappedObject => "unmapped-object",
        }
    }
}

/// The numbers of a comparison.
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub iso_tables: usize,
    pub arlington_objects: usize,
    pub arlington_arrays: usize,
    pub tables_compared: usize,
    pub keys_matched: usize,
    pub keys_agreed: usize,
    pub discrepancies: Vec<Discrepancy>,
}

/// Read ISO 32000-2 and Arlington, compare them, and print the report.
pub fn run(dir: &str) -> Result<bool> {
    let text = Text::read()?;
    let names = lean::names()?;
    let mut tables = Vec::new();
    for (table, entries) in text.of_entries()? {
        let name = names
            .get(table.number.as_str())
            .with_context(|| format!("the table {} has no name", table.number))?;
        tables.push(iso_table(table, name, &entries));
    }
    let objects = read_dir(Path::new(dir))?;
    let report = compare(&tables, &objects);
    print_report(&report);
    Ok(true)
}

/// The tables of a directory of Arlington TSVs, or of a clone that has `tsv/latest`.
pub fn read_dir(dir: &Path) -> Result<Vec<Object>> {
    let root = tsv_root(dir)?;
    let mut objects = Vec::new();
    let mut paths: Vec<PathBuf> = fs::read_dir(&root)
        .with_context(|| format!("reading {}", root.display()))?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<Result<_, _>>()?;
    paths.sort();
    for path in paths {
        if path.extension().and_then(|ext| ext.to_str()) != Some("tsv") {
            continue;
        }
        let name = path.file_stem().and_then(|stem| stem.to_str()).unwrap_or_default().to_string();
        if name.starts_with('_') {
            continue;
        }
        let text = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        objects.push(parse_tsv(&name, &text)?);
    }
    ensure!(!objects.is_empty(), "{} has no Arlington TSV", root.display());
    Ok(objects)
}

fn tsv_root(dir: &Path) -> Result<PathBuf> {
    for candidate in [dir.join("tsv/latest"), dir.join("latest"), dir.to_path_buf()] {
        if candidate.is_dir() && has_tsv(&candidate)? {
            return Ok(candidate);
        }
    }
    bail!("{} has no Arlington TSV", dir.display())
}

fn has_tsv(dir: &Path) -> Result<bool> {
    Ok(fs::read_dir(dir)?
        .filter_map(|entry| entry.ok())
        .any(|entry| entry.path().extension().and_then(|ext| ext.to_str()) == Some("tsv")))
}

/// Parse one TSV. The header has the twelve columns; each row has them too.
pub fn parse_tsv(name: &str, text: &str) -> Result<Object> {
    let mut lines = text.lines().filter(|line| !line.is_empty());
    let header = lines.next().with_context(|| format!("{name}: the TSV is empty"))?;
    let heads: Vec<&str> = header.split('\t').collect();
    ensure!(heads.len() == COLUMNS.len(), "{name}: the header has {} columns", heads.len());
    for (got, want) in heads.iter().zip(COLUMNS) {
        let is_note = want == "Note" && matches!(*got, "Note" | "Notes");
        ensure!(*got == want || is_note, "{name}: the header has `{got}` where `{want}` is");
    }
    let mut rows = Vec::new();
    for (i, line) in lines.enumerate() {
        let fields: Vec<&str> = line.split('\t').collect();
        ensure!(fields.len() == COLUMNS.len(), "{name}: row {} has {} columns", i + 2, fields.len());
        ensure!(!fields[0].is_empty(), "{name}: row {} has no key", i + 2);
        rows.push(Row {
            key: fields[0].to_string(),
            types: fields[1].to_string(),
            since: fields[2].to_string(),
            deprecated: fields[3].to_string(),
            required: fields[4].to_string(),
            indirect: fields[5].to_string(),
            inheritable: fields[6].to_string(),
            default: fields[7].to_string(),
            possible: fields[8].to_string(),
            special: fields[9].to_string(),
            link: fields[10].to_string(),
            note: fields[11].to_string(),
        });
    }
    let is_array = is_array_object(name, &rows);
    Ok(Object { name: name.to_string(), rows, is_array })
}

/// An array TSV has numeric keys, or is named as an array and has only those keys or `*`.
fn is_array_object(name: &str, rows: &[Row]) -> bool {
    if rows.is_empty() || !rows.iter().all(|row| is_array_key(&row.key)) {
        return false;
    }
    rows.iter().any(|row| row.key.starts_with(|c: char| c.is_ascii_digit()))
        || name.to_ascii_lowercase().contains("array")
}

fn is_array_key(key: &str) -> bool {
    key == "*" || key.strip_suffix('*').unwrap_or(key).bytes().all(|b| b.is_ascii_digit())
}

fn iso_table(table: &Table, name: &str, entries: &[Entry]) -> IsoTable {
    IsoTable {
        number: table.number.clone(),
        name: name.to_string(),
        keys: entries.iter().map(iso_key).collect(),
    }
}

fn iso_key(entry: &Entry) -> IsoKey {
    IsoKey {
        names: key_names(&entry.key),
        kinds: iso_kinds(&entry.kinds),
        required: iso_required(&entry.needs),
        since: iso_since(&entry.needs),
        inheritable: entry.needs.iter().any(|need| need.starts_with(".inheritable")),
        values: iso_values(&entry.values),
        is_closed: entry.is_closed,
        is_every: entry.key.starts_with(".every"),
    }
}

fn key_names(term: &str) -> Vec<String> {
    if let Some(name) = term.strip_prefix(".name \"").and_then(|rest| rest.strip_suffix('"')) {
        return vec![name.to_string()];
    }
    if let Some(rest) = term.strip_prefix(".either ") {
        return rest
            .split('"')
            .enumerate()
            .filter(|(i, part)| i % 2 == 1 && !part.is_empty())
            .map(|(_, part)| part.to_string())
            .collect();
    }
    Vec::new()
}

fn iso_kinds(kinds: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for term in terms(kinds) {
        found.extend(arlington_of_kind(&term));
    }
    found
}

fn arlington_of_kind(term: &str) -> BTreeSet<String> {
    let one = |name: &str| BTreeSet::from([name.to_string()]);
    match term {
        ".boolean" => one("boolean"),
        ".integer" => one("integer"),
        ".number" => one("number"),
        ".name" => one("name"),
        ".string" => one("string"),
        ".textString" => one("string-text"),
        ".asciiString" => one("string-ascii"),
        ".byteString" => one("string-byte"),
        ".pdfDocString" => one("string"),
        ".date" => one("date"),
        ".array" => one("array"),
        ".dictionary" => one("dictionary"),
        ".stream" => one("stream"),
        ".rectangle" => one("rectangle"),
        ".nameTree" => one("name-tree"),
        ".numberTree" => one("number-tree"),
        ".function" => BTreeSet::from(["dictionary".into(), "stream".into()]),
        ".fileSpecification" => BTreeSet::from(["dictionary".into(), "string".into()]),
        ".textStream" => one("stream"),
        ".any" => one("any"),
        ".undefined" => one("undefined"),
        ".reference" => one("dictionary"),
        other if other.starts_with("(.arrayOf") => one("array"),
        _ => BTreeSet::from([term.to_string()]),
    }
}

fn iso_required(needs: &[String]) -> Required {
    if needs.iter().any(|need| need == ".optional") {
        Required::May
    } else if needs.iter().any(|need| need == ".required") {
        Required::Must
    } else if needs.iter().any(|need| {
        need.starts_with(".requiredIf")
            || need.starts_with(".optionalIf")
            || need.starts_with(".mayBeRequired")
            || need == ".seeText"
    }) {
        Required::Depends
    } else {
        Required::May
    }
}

fn iso_since(needs: &[String]) -> Option<(u8, u8)> {
    needs.iter().find_map(|need| {
        let rest = need.strip_prefix(".since ")?;
        parse_iso_version(rest)
    })
}

fn parse_iso_version(text: &str) -> Option<(u8, u8)> {
    let inner = text.strip_prefix('⟨')?.strip_suffix('⟩')?;
    let (major, minor) = inner.split_once(", ")?;
    Some((major.parse().ok()?, minor.parse().ok()?))
}

fn iso_values(values: &[String]) -> BTreeSet<String> {
    values.iter().filter_map(|value| iso_value(value).map(|value| normalize_value(&value))).collect()
}

fn iso_value(term: &str) -> Option<String> {
    for (kind, wrap) in [(".name \"", '"'), (".string \"", '"')] {
        if let Some(at) = term.find(kind) {
            let rest = &term[at + kind.len()..];
            return rest.split(wrap).next().map(str::to_string);
        }
    }
    for kind in [".integer ", ".real ", ".boolean "] {
        if let Some(at) = term.find(kind) {
            let rest = &term[at + kind.len()..];
            let end = rest.find([',', ' ', '}', ')']).unwrap_or(rest.len());
            return Some(rest[..end].to_string());
        }
    }
    None
}

/// Compare ISO tables with Arlington objects. ISO 32000-2 is the source; Arlington is the oracle.
fn compare(tables: &[IsoTable], objects: &[Object]) -> Report {
    let dictionaries: Vec<&Object> = objects.iter().filter(|object| !object.is_array).collect();
    let arrays = objects.iter().filter(|object| object.is_array).count();
    let by_number: BTreeMap<&str, &IsoTable> =
        tables.iter().map(|table| (table.number.as_str(), table)).collect();
    let mapping = map_objects(tables, &dictionaries, &by_number);
    let mut report = Report {
        iso_tables: tables.len(),
        arlington_objects: dictionaries.len(),
        arlington_arrays: arrays,
        ..Report::default()
    };
    let mut compared = BTreeSet::new();
    for table in tables {
        let mapped: Vec<&Object> = mapping
            .iter()
            .filter(|(_, numbers)| numbers.contains(&table.number))
            .filter_map(|(name, _)| dictionaries.iter().copied().find(|object| object.name == *name))
            .collect();
        if mapped.is_empty() {
            report.discrepancies.push(Discrepancy {
                kind: Kind::UnmappedTable,
                table: format!("{} {}", table.number, table.name),
                object: String::new(),
                key: String::new(),
                iso: table.name.clone(),
                arlington: String::new(),
            });
            continue;
        }
        compared.insert(table.number.clone());
        compare_table(table, &mapped, &mut report);
    }
    report.tables_compared = compared.len();
    for object in &dictionaries {
        let numbers = mapping.get(&object.name).cloned().unwrap_or_default();
        if numbers.is_empty() {
            report.discrepancies.push(Discrepancy {
                kind: Kind::UnmappedObject,
                table: String::new(),
                object: object.name.clone(),
                key: String::new(),
                iso: String::new(),
                arlington: object.name.clone(),
            });
            continue;
        }
        extra_keys(object, &numbers, &by_number, &mut report);
    }
    report.discrepancies.sort();
    report
}

fn map_objects(
    tables: &[IsoTable],
    objects: &[&Object],
    by_number: &BTreeMap<&str, &IsoTable>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut mapping: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for object in objects {
        let mut numbers = BTreeSet::new();
        for row in &object.rows {
            for number in table_numbers(&row.note) {
                if by_number.contains_key(number.as_str()) {
                    numbers.insert(number);
                }
            }
        }
        let keys: BTreeSet<&str> = object.rows.iter().map(|row| row.key.as_str()).collect();
        if keys.contains("Length") && keys.contains("DecodeParms") && by_number.contains_key("5") {
            numbers.insert("5".into());
        }
        mapping.insert(object.name.clone(), numbers);
    }
    let mut taken: BTreeSet<String> = mapping.values().flatten().cloned().collect();
    for table in tables {
        if taken.contains(&table.number) {
            continue;
        }
        if let Some(object) = objects.iter().find(|object| names_match(&object.name, &table.name)) {
            mapping.entry(object.name.clone()).or_default().insert(table.number.clone());
            taken.insert(table.number.clone());
        }
    }
    mapping
}

fn names_match(object: &str, table: &str) -> bool {
    normalize(object) == normalize(table)
}

fn normalize(name: &str) -> String {
    let mut text = name.to_ascii_lowercase();
    for suffix in ["colorspace", "parameterdict", "parameters", "dict", "stream", "object"] {
        if let Some(stem) = text.strip_suffix(suffix)
            && !stem.is_empty()
        {
            text = stem.to_string();
        }
    }
    text.chars().filter(|c| c.is_ascii_alphanumeric()).collect()
}

fn table_numbers(note: &str) -> Vec<String> {
    if cites_another_standard(note) || note.contains(" cell") {
        return Vec::new();
    }
    let mut found = Vec::new();
    let mut rest = note;
    while let Some(at) = rest.find("Table ") {
        rest = &rest[at + 6..];
        let number: String = rest
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '.')
            .collect::<String>()
            .trim_end_matches('.')
            .to_string();
        let after = rest.get(number.len()..).unwrap_or("");
        if !number.is_empty() && !after.starts_with(" for") {
            found.push(number);
        }
    }
    found
}

/// A note of another ISO text can have a table of the same number.
fn cites_another_standard(note: &str) -> bool {
    note.split("ISO ").skip(1).any(|rest| {
        let id: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        !id.is_empty() && id != "32000"
    })
}

fn compare_table(table: &IsoTable, mapped: &[&Object], report: &mut Report) {
    let union: BTreeMap<&str, Vec<(&Object, &Row)>> = {
        let mut found: BTreeMap<&str, Vec<(&Object, &Row)>> = BTreeMap::new();
        for object in mapped {
            for row in &object.rows {
                if !is_array_key(&row.key) || row.key == "*" {
                    found.entry(row.key.as_str()).or_default().push((object, row));
                }
            }
        }
        found
    };
    for key in &table.keys {
        if key.is_every {
            if union.contains_key("*") {
                report.keys_matched += 1;
                report.keys_agreed += 1;
            }
            continue;
        }
        let hits: Vec<&(&Object, &Row)> =
            key.names.iter().flat_map(|name| union.get(name.as_str()).into_iter().flatten()).collect();
        if hits.is_empty() {
            report.discrepancies.push(Discrepancy {
                kind: Kind::MissingKey,
                table: format!("{} {}", table.number, table.name),
                object: mapped.iter().map(|object| object.name.as_str()).collect::<Vec<_>>().join(","),
                key: key.names.join("/"),
                iso: key.names.join("/"),
                arlington: String::new(),
            });
            continue;
        }
        report.keys_matched += 1;
        let mut agreed = true;
        for (object, row) in &hits {
            agreed &= compare_key(table, key, object, row, report);
        }
        agreed &= compare_values(table, key, &hits, report);
        if agreed {
            report.keys_agreed += 1;
        }
    }
}

fn compare_key(table: &IsoTable, key: &IsoKey, object: &Object, row: &Row, report: &mut Report) -> bool {
    let mut agreed = true;
    let place = |kind, iso: String, arlington: String, report: &mut Report| {
        report.discrepancies.push(Discrepancy {
            kind,
            table: format!("{} {}", table.number, table.name),
            object: object.name.clone(),
            key: row.key.clone(),
            iso,
            arlington,
        });
    };
    let arlington_required = arlington_required(&row.required);
    if !required_agrees(key.required, arlington_required, key) {
        agreed = false;
        place(Kind::Required, format!("{:?}", key.required), row.required.clone(), report);
    }
    if let Some(iso_since) = key.since
        && let Some(other) = arlington_since(&row.since)
        && iso_since != other
        && !since_agrees(iso_since, &row.since)
    {
        agreed = false;
        place(Kind::Version, version_text(iso_since), row.since.clone(), report);
    }
    let arlington_types = arlington_types(&row.types);
    if !key.kinds.contains("any")
        && !key.kinds.contains("undefined")
        && !arlington_types.is_empty()
        && key.kinds != arlington_types
        && !types_agree(&key.kinds, &arlington_types)
    {
        agreed = false;
        place(Kind::Type, join(&key.kinds), join(&arlington_types), report);
    }
    let arlington_inheritable = row.inheritable == "TRUE";
    if key.inheritable != arlington_inheritable && !row.inheritable.is_empty() {
        agreed = false;
        place(
            Kind::Inheritable,
            if key.inheritable { "inheritable" } else { "not inheritable" }.into(),
            row.inheritable.clone(),
            report,
        );
    }
    agreed
}

/// Possible values of a key, from every mapped object that has it: Arlington splits some tables of the text.
fn compare_values(table: &IsoTable, key: &IsoKey, hits: &[&(&Object, &Row)], report: &mut Report) -> bool {
    if key.values.is_empty() {
        return true;
    }
    let mut found = BTreeSet::new();
    for (_, row) in hits.iter().copied() {
        found.extend(arlington_values(&row.possible));
    }
    if found.is_empty() || key.values == found {
        return true;
    }
    let missing: BTreeSet<_> = key.values.difference(&found).cloned().collect();
    let extra: BTreeSet<_> = found.difference(&key.values).cloned().collect();
    if !(key.is_closed || !missing.is_empty()) {
        return true;
    }
    let objects = hits.iter().map(|(object, _)| object.name.as_str()).collect::<Vec<_>>().join(",");
    report.discrepancies.push(Discrepancy {
        kind: Kind::Values,
        table: format!("{} {}", table.number, table.name),
        object: objects,
        key: key.names.join("/"),
        iso: join(&key.values),
        arlington: format!("{} (missing {}, extra {})", join(&found), join(&missing), join(&extra)),
    });
    false
}

fn required_agrees(iso: Required, arlington: Required, key: &IsoKey) -> bool {
    iso == arlington
        || (iso == Required::May && arlington == Required::Depends && key.required == Required::May)
}

fn arlington_required(text: &str) -> Required {
    match text {
        "TRUE" => Required::Must,
        "FALSE" => Required::May,
        _ => Required::Depends,
    }
}

fn arlington_since(text: &str) -> Option<(u8, u8)> {
    if let Some(version) = parse_plain_version(text) {
        return Some(version);
    }
    versions_in(text).into_iter().next()
}

fn since_agrees(iso: (u8, u8), arlington: &str) -> bool {
    versions_in(arlington).contains(&iso) || parse_plain_version(arlington) == Some(iso)
}

fn parse_plain_version(text: &str) -> Option<(u8, u8)> {
    let (major, minor) = text.split_once('.')?;
    if major.bytes().all(|b| b.is_ascii_digit()) && minor.bytes().all(|b| b.is_ascii_digit()) {
        Some((major.parse().ok()?, minor.parse().ok()?))
    } else {
        None
    }
}

fn versions_in(text: &str) -> BTreeSet<(u8, u8)> {
    let mut found = BTreeSet::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i + 2 < bytes.len() {
        if bytes[i].is_ascii_digit() && bytes[i + 1] == b'.' && bytes[i + 2].is_ascii_digit() {
            let major = bytes[i] - b'0';
            let mut j = i + 2;
            let mut minor = 0u8;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                minor = minor.saturating_mul(10).saturating_add(bytes[j] - b'0');
                j += 1;
            }
            found.insert((major, minor));
            i = j;
        } else {
            i += 1;
        }
    }
    found
}

fn version_text(version: (u8, u8)) -> String {
    format!("{}.{}", version.0, version.1)
}

fn arlington_types(text: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for part in split_top(text, ';') {
        if let Some(kind) = innermost_type(&part) {
            found.insert(kind);
        }
    }
    found
}

fn innermost_type(text: &str) -> Option<String> {
    let text = text.trim();
    if text.is_empty() {
        return None;
    }
    if let Some(inner) = text.strip_prefix("fn:") {
        let inside = inner.split_once('(')?.1.strip_suffix(')')?;
        let last = split_top(inside, ',').pop()?;
        return innermost_type(&last);
    }
    Some(text.to_string())
}

fn types_agree(iso: &BTreeSet<String>, arlington: &BTreeSet<String>) -> bool {
    if iso == arlington {
        return true;
    }
    // A string of the text can be a text string or a byte string of the model, and a number of the model can be an integer of the text.
    let widen = |kinds: &BTreeSet<String>| {
        let mut found = kinds.clone();
        if found.contains("string-text") || found.contains("string-byte") || found.contains("string-ascii") {
            found.insert("string".into());
        }
        if found.contains("integer") || found.contains("bitmask") {
            found.insert("integer".into());
            found.insert("number".into());
        }
        if found.contains("array") || found.contains("matrix") || found.contains("rectangle") {
            found.insert("array".into());
        }
        found.remove("bitmask");
        found.remove("matrix");
        found
    };
    let iso_wide = widen(iso);
    let arlington_wide = widen(arlington);
    iso_wide == arlington_wide
        || iso.iter().all(|kind| {
            arlington_wide.contains(kind)
                || kind == "string" && arlington.iter().any(|other| other.starts_with("string"))
        }) && arlington.iter().all(|kind| {
            iso_wide.contains(kind)
                || kind.starts_with("string") && iso.contains("string")
                || kind == "integer" && iso.contains("number")
                || kind == "bitmask" && (iso.contains("integer") || iso.contains("number"))
                || kind == "matrix" && iso.contains("array")
        })
}

fn arlington_values(text: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for group in split_top(text, ';') {
        let inner =
            group.trim().strip_prefix('[').and_then(|rest| rest.strip_suffix(']')).unwrap_or(group.trim());
        if inner.is_empty() {
            continue;
        }
        for part in split_top(inner, ',') {
            if let Some(value) = literal_value(&part)
                && value != "*"
            {
                found.insert(normalize_value(&value));
            }
        }
    }
    found
}

fn normalize_value(value: &str) -> String {
    if let Ok(number) = value.parse::<f64>()
        && number.fract() == 0.0
    {
        return format!("{}", number as i64);
    }
    value.to_string()
}

fn literal_value(text: &str) -> Option<String> {
    let text = text.trim();
    if text.is_empty() {
        return None;
    }
    if let Some(inner) = text.strip_prefix("fn:") {
        let inside = inner.split_once('(')?.1.strip_suffix(')')?;
        return split_top(inside, ',').into_iter().rev().find_map(|part| literal_value(&part));
    }
    if text.starts_with('@') || text.contains('(') {
        return None;
    }
    Some(text.trim_matches('\'').to_string())
}

fn extra_keys(
    object: &Object,
    numbers: &BTreeSet<String>,
    by_number: &BTreeMap<&str, &IsoTable>,
    report: &mut Report,
) {
    let tables: Vec<&IsoTable> =
        numbers.iter().filter_map(|number| by_number.get(number.as_str()).copied()).collect();
    if tables.iter().any(|table| table.keys.iter().any(|key| key.is_every)) {
        return;
    }
    let known: BTreeSet<&str> = tables
        .iter()
        .flat_map(|table| table.keys.iter().flat_map(|key| key.names.iter().map(String::as_str)))
        .collect();
    let cited =
        tables.iter().map(|table| format!("{} {}", table.number, table.name)).collect::<Vec<_>>().join("; ");
    for row in &object.rows {
        if row.key == "*" || is_array_key(&row.key) {
            continue;
        }
        if !known.contains(row.key.as_str()) {
            report.discrepancies.push(Discrepancy {
                kind: Kind::ExtraKey,
                table: cited.clone(),
                object: object.name.clone(),
                key: row.key.clone(),
                iso: String::new(),
                arlington: row.key.clone(),
            });
        }
    }
}

fn split_top(text: &str, sep: char) -> Vec<String> {
    let mut found = vec![String::new()];
    let mut depth: i32 = 0;
    for c in text.chars() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            _ if c == sep && depth == 0 => {
                found.push(String::new());
                continue;
            }
            _ => {}
        }
        if let Some(last) = found.last_mut() {
            last.push(c);
        }
    }
    found.into_iter().map(|part| part.trim().to_string()).filter(|part| !part.is_empty()).collect()
}

fn join(items: &BTreeSet<String>) -> String {
    items.iter().cloned().collect::<Vec<_>>().join(", ")
}

fn print_report(report: &Report) {
    println!("pdf-tables arlington: comparison oracle (ISO 32000-2 decides; Arlington is no source)");
    println!(
        "iso tables: {}; arlington dictionary objects: {}; arlington arrays skipped: {}",
        report.iso_tables, report.arlington_objects, report.arlington_arrays
    );
    println!(
        "tables compared: {}; keys matched: {}; keys agreed: {}; discrepancies: {}",
        report.tables_compared,
        report.keys_matched,
        report.keys_agreed,
        report.discrepancies.len()
    );
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for discrepancy in &report.discrepancies {
        *counts.entry(discrepancy.kind.as_str()).or_default() += 1;
    }
    for kind in [
        Kind::MissingKey,
        Kind::ExtraKey,
        Kind::Required,
        Kind::Version,
        Kind::Type,
        Kind::Inheritable,
        Kind::Values,
        Kind::UnmappedTable,
        Kind::UnmappedObject,
    ] {
        println!("  {}: {}", kind.as_str(), counts.get(kind.as_str()).copied().unwrap_or(0));
    }
    for kind in [
        Kind::UnmappedTable,
        Kind::UnmappedObject,
        Kind::MissingKey,
        Kind::ExtraKey,
        Kind::Required,
        Kind::Version,
        Kind::Type,
        Kind::Inheritable,
        Kind::Values,
    ] {
        let of_kind: Vec<_> = report.discrepancies.iter().filter(|item| item.kind == kind).collect();
        if of_kind.is_empty() {
            continue;
        }
        println!("{}:", kind.as_str());
        for item in of_kind {
            println!(
                "  table={} object={} key={} iso={} arlington={}",
                empty(&item.table),
                empty(&item.object),
                empty(&item.key),
                empty(&item.iso),
                empty(&item.arlington)
            );
        }
    }
}

fn empty(text: &str) -> &str {
    if text.is_empty() { "-" } else { text }
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str = "Key\tType\tSinceVersion\tDeprecatedIn\tRequired\tIndirectReference\tInheritable\tDefaultValue\tPossibleValues\tSpecialCase\tLink\tNote";

    fn row(fields: [&str; 12]) -> String {
        fields.join("\t")
    }

    fn tsv(rows: &[[&str; 12]]) -> String {
        let mut text = String::from(HEADER);
        text.push('\n');
        for fields in rows {
            text.push_str(&row(*fields));
            text.push('\n');
        }
        text
    }

    fn catalog_row(
        key: &'static str,
        types: &'static str,
        since: &'static str,
        required: &'static str,
    ) -> [&'static str; 12] {
        [key, types, since, "", required, "FALSE", "FALSE", "", "", "", "", ""]
    }

    /// spec 070 FR3, FR21: an Arlington TSV is read by its twelve columns, and a header that is not that is refused.
    #[test]
    fn a_tsv_is_read_by_its_columns() {
        let text = tsv(&[
            ["Type", "name", "1.0", "", "TRUE", "FALSE", "FALSE", "", "[Catalog]", "", "", "Table 29"],
            ["Pages", "dictionary", "1.0", "", "TRUE", "TRUE", "FALSE", "", "", "", "[PageTree]", ""],
        ]);
        let object = parse_tsv("Catalog", &text).unwrap();
        assert!(!object.is_array);
        assert_eq!(object.rows.len(), 2);
        assert_eq!(object.rows[0].key, "Type");
        assert_eq!(object.rows[0].note, "Table 29");
        assert_eq!(table_numbers("Table 166 and Table 172 and Table 175"), ["166", "172", "175"]);
        assert_eq!(table_numbers("Table F.1 version"), ["F.1"]);
        assert_eq!(table_numbers("Table 125a"), ["125a"]);
        assert_eq!(table_numbers("Clause 12.5.6.21 and Table 403. NOT markup annot."), ["403"]);
        assert!(table_numbers("ISO 21812-1:2019 Table 11").is_empty());
        assert!(table_numbers("Table 173, ExData cell").is_empty());
        let wrong = text.replace("SinceVersion", "Since");
        assert!(parse_tsv("Catalog", &wrong).unwrap_err().to_string().contains("Since"));
    }

    /// spec 070 FR21: an array TSV is known by its keys, and a dictionary is not.
    #[test]
    fn an_array_is_known_by_its_keys() {
        let array = tsv(&[["0", "number", "1.0", "", "TRUE", "FALSE", "FALSE", "", "", "", "", ""]]);
        assert!(parse_tsv("ArrayOfNumbers", &array).unwrap().is_array);
        let dict = tsv(&[catalog_row("Type", "name", "1.0", "TRUE")]);
        assert!(!parse_tsv("Catalog", &dict).unwrap().is_array);
        let wild =
            tsv(&[["*", "dictionary", "1.3", "", "FALSE", "FALSE", "FALSE", "", "", "", "", "Table 350"]]);
        assert!(!parse_tsv("PagePiece", &wild).unwrap().is_array);
        let named = tsv(&[["*", "number", "1.0", "", "FALSE", "FALSE", "FALSE", "", "", "", "", ""]]);
        assert!(parse_tsv("ArrayOfNumbersGeneral", &named).unwrap().is_array);
    }

    fn sample_table() -> IsoTable {
        IsoTable {
            number: "29".into(),
            name: "Catalog".into(),
            keys: vec![
                IsoKey {
                    names: vec!["Type".into()],
                    kinds: BTreeSet::from(["name".into()]),
                    required: Required::Must,
                    since: None,
                    inheritable: false,
                    values: BTreeSet::from(["Catalog".into()]),
                    is_closed: true,
                    is_every: false,
                },
                IsoKey {
                    names: vec!["Pages".into()],
                    kinds: BTreeSet::from(["dictionary".into()]),
                    required: Required::Must,
                    since: None,
                    inheritable: false,
                    values: BTreeSet::new(),
                    is_closed: false,
                    is_every: false,
                },
                IsoKey {
                    names: vec!["Version".into()],
                    kinds: BTreeSet::from(["name".into()]),
                    required: Required::May,
                    since: Some((1, 4)),
                    inheritable: false,
                    values: BTreeSet::new(),
                    is_closed: false,
                    is_every: false,
                },
            ],
        }
    }

    /// spec 070 FR3, FR21, DEC-4: keys, required flags, types, versions, inheritable flags and possible values are compared, and Arlington is no source.
    #[test]
    fn tables_and_the_model_are_compared() {
        let table = sample_table();
        let text = tsv(&[
            ["Type", "name", "1.0", "", "TRUE", "FALSE", "FALSE", "", "[Catalog]", "", "", "Table 29"],
            ["Pages", "dictionary", "1.0", "", "TRUE", "TRUE", "FALSE", "", "", "", "", ""],
            ["Version", "name", "1.4", "", "FALSE", "FALSE", "FALSE", "", "", "", "", ""],
        ]);
        let object = parse_tsv("Catalog", &text).unwrap();
        let report = compare(std::slice::from_ref(&table), &[object]);
        assert_eq!(report.tables_compared, 1);
        assert_eq!(report.keys_matched, 3);
        assert_eq!(report.keys_agreed, 3);
        assert!(report.discrepancies.is_empty(), "{:?}", report.discrepancies);

        let missing = tsv(&[
            ["Type", "name", "1.0", "", "TRUE", "FALSE", "FALSE", "", "[Catalog]", "", "", "Table 29"],
            ["Pages", "dictionary", "1.0", "", "TRUE", "TRUE", "FALSE", "", "", "", "", ""],
        ]);
        let report = compare(std::slice::from_ref(&table), &[parse_tsv("Catalog", &missing).unwrap()]);
        assert!(
            report.discrepancies.iter().any(|item| item.kind == Kind::MissingKey && item.key == "Version")
        );

        let extra = tsv(&[
            ["Type", "name", "1.0", "", "TRUE", "FALSE", "FALSE", "", "[Catalog]", "", "", "Table 29"],
            ["Pages", "dictionary", "1.0", "", "TRUE", "TRUE", "FALSE", "", "", "", "", ""],
            ["Version", "name", "1.4", "", "FALSE", "FALSE", "FALSE", "", "", "", "", ""],
            ["Lang", "string-text", "1.4", "", "FALSE", "FALSE", "FALSE", "", "", "", "", ""],
        ]);
        let report = compare(std::slice::from_ref(&table), &[parse_tsv("Catalog", &extra).unwrap()]);
        assert!(report.discrepancies.iter().any(|item| item.kind == Kind::ExtraKey && item.key == "Lang"));

        let required = tsv(&[
            ["Type", "name", "1.0", "", "FALSE", "FALSE", "FALSE", "", "[Catalog]", "", "", "Table 29"],
            ["Pages", "dictionary", "1.0", "", "TRUE", "TRUE", "FALSE", "", "", "", "", ""],
            ["Version", "name", "1.4", "", "FALSE", "FALSE", "FALSE", "", "", "", "", ""],
        ]);
        let report = compare(std::slice::from_ref(&table), &[parse_tsv("Catalog", &required).unwrap()]);
        assert!(report.discrepancies.iter().any(|item| item.kind == Kind::Required && item.key == "Type"));

        let version = tsv(&[
            ["Type", "name", "1.0", "", "TRUE", "FALSE", "FALSE", "", "[Catalog]", "", "", "Table 29"],
            ["Pages", "dictionary", "1.0", "", "TRUE", "TRUE", "FALSE", "", "", "", "", ""],
            ["Version", "name", "1.7", "", "FALSE", "FALSE", "FALSE", "", "", "", "", ""],
        ]);
        let report = compare(std::slice::from_ref(&table), &[parse_tsv("Catalog", &version).unwrap()]);
        assert!(report.discrepancies.iter().any(|item| item.kind == Kind::Version && item.key == "Version"));

        let types = tsv(&[
            ["Type", "integer", "1.0", "", "TRUE", "FALSE", "FALSE", "", "[Catalog]", "", "", "Table 29"],
            ["Pages", "dictionary", "1.0", "", "TRUE", "TRUE", "FALSE", "", "", "", "", ""],
            ["Version", "name", "1.4", "", "FALSE", "FALSE", "FALSE", "", "", "", "", ""],
        ]);
        let report = compare(std::slice::from_ref(&table), &[parse_tsv("Catalog", &types).unwrap()]);
        assert!(report.discrepancies.iter().any(|item| item.kind == Kind::Type && item.key == "Type"));

        let values = tsv(&[
            ["Type", "name", "1.0", "", "TRUE", "FALSE", "FALSE", "", "[Catalog,Pages]", "", "", "Table 29"],
            ["Pages", "dictionary", "1.0", "", "TRUE", "TRUE", "FALSE", "", "", "", "", ""],
            ["Version", "name", "1.4", "", "FALSE", "FALSE", "FALSE", "", "", "", "", ""],
        ]);
        let report = compare(&[table], &[parse_tsv("Catalog", &values).unwrap()]);
        assert!(report.discrepancies.iter().any(|item| item.kind == Kind::Values && item.key == "Type"));
    }

    /// spec 070 FR21: a page key that the text says is inherited is compared with Arlington's inheritable flag.
    #[test]
    fn inheritable_flags_are_compared() {
        let table = IsoTable {
            number: "31".into(),
            name: "Page".into(),
            keys: vec![IsoKey {
                names: vec!["Resources".into()],
                kinds: BTreeSet::from(["dictionary".into()]),
                required: Required::Must,
                since: None,
                inheritable: true,
                values: BTreeSet::new(),
                is_closed: false,
                is_every: false,
            }],
        };
        let text = tsv(&[[
            "Resources",
            "dictionary",
            "1.0",
            "",
            "TRUE",
            "FALSE",
            "FALSE",
            "",
            "",
            "",
            "",
            "Table 31",
        ]]);
        let report = compare(&[table], &[parse_tsv("PageObject", &text).unwrap()]);
        assert!(
            report.discrepancies.iter().any(|item| item.kind == Kind::Inheritable && item.key == "Resources")
        );
    }

    /// spec 070 FR21: a table number in a note maps the object, and a name maps one whose notes have none.
    #[test]
    fn objects_are_mapped_to_tables() {
        assert!(names_match("PageObject", "Page"));
        assert!(names_match("CalGrayDict", "CalGray"));
        assert!(names_match("ToUnicodeCMapStream", "ToUnicodeCMap"));
        assert!(!names_match("Catalog", "Page"));
        let table = sample_table();
        let named = tsv(&[
            ["Type", "name", "1.0", "", "TRUE", "FALSE", "FALSE", "", "[Catalog]", "", "", ""],
            ["Pages", "dictionary", "1.0", "", "TRUE", "TRUE", "FALSE", "", "", "", "", ""],
            ["Version", "name", "1.4", "", "FALSE", "FALSE", "FALSE", "", "", "", "", ""],
        ]);
        let report = compare(&[table], &[parse_tsv("Catalog", &named).unwrap()]);
        assert_eq!(report.tables_compared, 1);
        assert!(report.discrepancies.iter().all(|item| item.kind != Kind::UnmappedTable));
    }

    /// spec 070 FR21: a predicate of Arlington still gives the type and the version that PDF 2.0 has.
    #[test]
    fn predicates_give_types_and_versions() {
        assert_eq!(
            arlington_types("array;dictionary"),
            BTreeSet::from(["array".into(), "dictionary".into()])
        );
        assert_eq!(
            arlington_types("fn:SinceVersion(1.6,stream);dictionary"),
            BTreeSet::from(["stream".into(), "dictionary".into()])
        );
        assert!(since_agrees((2, 0), "fn:Eval(fn:Extension(ETSI_PAdES,1.7) || 2.0)"));
        assert_eq!(
            arlington_values("[SinglePage,OneColumn,fn:SinceVersion(1.5,TwoPageLeft)]"),
            BTreeSet::from(["SinglePage".into(), "OneColumn".into(), "TwoPageLeft".into()])
        );
        assert_eq!(
            arlington_values("[0,90,180,270,315];[None]"),
            BTreeSet::from([
                "0".into(),
                "90".into(),
                "180".into(),
                "270".into(),
                "315".into(),
                "None".into()
            ])
        );
        assert_eq!(table_numbers("Table 30 and Table 31 for inheritable keys"), ["30"]);
        assert_eq!(iso_value("{ object := (.name \"Catalog\") }").as_deref(), Some("Catalog"));
        assert_eq!(iso_since(&[".optional".into(), ".since ⟨1, 4⟩".into()]), Some((1, 4)));
        assert_eq!(key_names(".either \"Checked\" \"checked\""), ["Checked", "checked"]);
    }
}
