//! What the files of one version say: the value of each property for each code point (spec 061 FR1).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::files::{ALL, CODE_POINTS, Files, Range, point, points, range};
use crate::rules::Rules;
use crate::sequences::{self, Correction, Idna, Keys};

/// The properties that are left out, by their long names (spec 061 FR18): names, what is deprecated (UAX #44, table 1), and what
/// the Unihan database and the sources of the other ideographic scripts have.
const LEFT_OUT: &[&str] = &[
    "Name",
    "Unicode_1_Name",
    "Name_Alias",
    "Jamo_Short_Name",
    "Grapheme_Link",
    "Hyphen",
    "ISO_Comment",
    "Expands_On_NFC",
    "Expands_On_NFD",
    "Expands_On_NFKC",
    "Expands_On_NFKD",
    "FC_NFKC_Closure",
];

/// Of what kind the values of a property are, as the sections of `PropertyAliases.txt` have it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Numeric,
    /// A code point, or several.
    Mapping,
    /// One of a list that grows with the versions, or that does not.
    Named,
    Binary,
    /// Script_Extensions: some scripts.
    Scripts,
}

/// The names of a property.
#[derive(Clone, Debug)]
pub struct Property {
    pub short: String,
    pub long: String,
    /// All of them, these two first.
    pub names: Vec<String>,
    pub kind: Kind,
}

/// A value of a property, by its names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Value {
    pub short: String,
    pub long: String,
    /// All of them, in the order of the file.
    pub names: Vec<String>,
    /// The short names of the values that it stands for, when it is a group: `gc ; L ; Letter # Ll | Lm | …`.
    pub parts: Vec<String>,
}

/// The values of all code points, by where they change: from each of these on it is this one.
pub type Runs = Vec<(u32, u32)>;

/// A mapping of code points to some code points.
pub type Mapping = BTreeMap<u32, Vec<u32>>;

/// A line of `SpecialCasing.txt` that holds under a condition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conditional {
    pub point: u32,
    pub lower: Vec<u32>,
    pub title: Vec<u32>,
    pub upper: Vec<u32>,
    pub conditions: Vec<String>,
}

/// One version of the database.
pub struct Data {
    pub version: String,
    /// The properties that are generated, in the order of `PropertyAliases.txt`.
    pub properties: Vec<Property>,
    /// The values of the properties with named ones, by the property's short name.
    pub values: BTreeMap<String, Vec<Value>>,
    /// The number of each code point's value, by the property's short name: for named ones their place in `values`, for binary
    /// ones 0 or 1, for the others in `numbers` and `scripts`.
    pub runs: BTreeMap<String, Runs>,
    /// The default of each of them, which what is no code point has.
    pub defaults: BTreeMap<String, u32>,
    /// Numeric values, each as it is written, without a decimal point: `1/2`.
    pub numbers: Vec<String>,
    /// Sets of scripts, by their short names. The first one is that of a character's own script.
    pub scripts: Vec<Vec<String>>,
    pub mappings: BTreeMap<String, Mapping>,
    pub conditional: Vec<Conditional>,
    /// The mappings of `CaseFolding.txt` with the status T.
    pub turkic: Mapping,
    /// The lines of `ArabicShaping.txt`: a character with its Joining_Type and its Joining_Group.
    pub shaping: Vec<(u32, String, String)>,
    /// The characters whose mirroring glyph is only a `[BEST FIT]`.
    pub best_fits: Vec<u32>,
    /// The ranges in which `VerticalOrientation.txt` has U for what is not assigned, by its comments.
    pub upright: Vec<Range>,
    pub corrections: Vec<Correction>,
    pub idna: Idna,
    pub keys: Keys,
    /// The strings that are recommended emoji, and the variation sequences, each with its number.
    pub emoji: BTreeMap<Vec<u32>, u32>,
    pub variants: BTreeMap<Vec<u32>, u32>,
    /// Whether a conjunct of an Indic script begins with a consonant by rule GB9c of the version's UAX #29.
    pub conjuncts_begin_with_a_consonant: bool,
    /// The rules of UAX #14, from the text of the annex.
    pub lines: Option<Rules>,
}

/// The value of every code point of one property while it is read, 0 where there is none yet.
struct Column {
    values: Vec<u32>,
    is_set: Vec<bool>,
}

impl Column {
    fn new(default: u32) -> Column {
        Column { values: vec![default; CODE_POINTS], is_set: vec![false; CODE_POINTS] }
    }

    /// A default value of some code points, which a line of the file overrides.
    fn default(&mut self, (first, last): Range, value: u32) {
        self.values[first as usize..=last as usize].fill(value);
    }

    /// The value that a line of the file says: no code point has two (spec 061 FR1).
    fn set(&mut self, (first, last): Range, value: u32) -> Result<()> {
        for c in first as usize..=last as usize {
            ensure!(!self.is_set[c], "U+{c:04X} has two values");
            (self.is_set[c], self.values[c]) = (true, value);
        }
        Ok(())
    }

    fn runs(&self) -> Runs {
        let mut runs: Runs = Vec::new();
        for (c, value) in self.values.iter().enumerate() {
            if runs.last().is_none_or(|(_, last)| last != value) {
                runs.push((u32::try_from(c).unwrap_or(u32::MAX), *value));
            }
        }
        runs
    }
}

/// A number as it is written, `-1/2` or `10000`: above and below the line.
pub fn fraction(number: &str) -> Result<(i64, i64)> {
    let (above, below) = number.split_once('/').unwrap_or((number, "1"));
    let (above, below): (i64, i64) = (above.parse()?, below.parse()?);
    ensure!(below > 0, "`{number}` is no number");
    Ok((above, below))
}

/// Whether two numbers are the same, however they are written (UAX44-LM1, UAX #44 §5.9.1).
fn is_same_number(one: &str, other: &str) -> Result<bool> {
    let ((a, b), (c, d)) = (fraction(one)?, fraction(other)?);
    Ok(i128::from(a) * i128::from(d) == i128::from(c) * i128::from(b))
}

/// The value of a code point.
pub fn at(runs: &Runs, c: u32) -> u32 {
    let after = runs.partition_point(|(first, _)| *first <= c);
    runs[after - 1].1
}

/// Whether two names are the same by UAX44-LM3 (§5.9.3): in all but white space, `_`, `-`, a first `is`, and whether letters are large.
pub fn is_same_name(one: &str, other: &str) -> bool {
    loose(one) == loose(other)
}

fn loose(name: &str) -> String {
    let name: String = name
        .chars()
        .filter(|c| !c.is_whitespace() && *c != '_' && *c != '-')
        .map(|c| c.to_ascii_lowercase())
        .collect();
    // The name of a value of Line_Break is only `IS`, and keeps it.
    name.strip_prefix("is").filter(|rest| !rest.is_empty()).unwrap_or(&name).to_string()
}

/// The properties of a version, but for those that are left out.
fn properties(files: &Files) -> Result<Vec<Property>> {
    let text = files.text("PropertyAliases.txt")?;
    let mut kind = None;
    let mut found = Vec::new();
    for line in text.lines() {
        let of_section = match line {
            "# Numeric Properties" => Some(Kind::Numeric),
            "# String Properties" | "# Miscellaneous Properties" => Some(Kind::Mapping),
            "# Catalog Properties" | "# Enumerated Properties" => Some(Kind::Named),
            "# Binary Properties" => Some(Kind::Binary),
            _ => None,
        };
        kind = of_section.or(kind);
        let data = line.split('#').next().unwrap_or_default().trim();
        if data.is_empty() {
            continue;
        }
        let names: Vec<String> = data.split(';').map(|name| name.trim().to_string()).collect();
        ensure!(names.len() >= 2, "`{line}` in PropertyAliases.txt has one name");
        let (short, long) = (names[0].clone(), names[1].clone());
        let is_of_ideographs =
            long.strip_prefix('k').is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_uppercase()));
        if LEFT_OUT.contains(&long.as_str()) || is_of_ideographs {
            continue;
        }
        let kind = if short == "scx" { Kind::Scripts } else { kind.context("a property before a section")? };
        found.push(Property { short, long, names, kind });
    }
    let names: Vec<_> = found.iter().map(|property| &property.names[..]).collect();
    are_told_apart("the properties", &names)?;
    let all: Vec<&str> = text.lines().filter_map(|line| line.split(';').nth(1)).map(str::trim).collect();
    for name in LEFT_OUT {
        ensure!(
            all.iter().any(|known| known.split('#').next().is_some_and(|known| known.trim() == *name)),
            "PropertyAliases.txt does not have {name}, which is left out"
        );
    }
    Ok(found)
}

/// No two lists of names have one that is the same by loose matching, so that a name says which one is meant. A name can be there twice in
/// one list.
fn are_told_apart(what: &str, all: &[&[String]]) -> Result<()> {
    let mut known: BTreeMap<String, usize> = BTreeMap::new();
    for (i, names) in all.iter().enumerate() {
        for name in *names {
            let first = *known.entry(loose(name)).or_insert(i);
            ensure!(first == i, "two of {what} have a name like `{name}`: {:?} and {names:?}", all[first]);
        }
    }
    Ok(())
}

/// The values of every property that names them.
fn named_values(files: &Files) -> Result<BTreeMap<String, Vec<Value>>> {
    let mut values: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    for line in files.text("PropertyValueAliases.txt")?.lines() {
        let (data, comment) = line.split_once('#').unwrap_or((line, ""));
        if data.trim().is_empty() {
            continue;
        }
        let fields: Vec<String> = data.split(';').map(|field| field.trim().to_string()).collect();
        // For Canonical_Combining_Class a number comes before the names.
        let first = if fields[0] == "ccc" { 2 } else { 1 };
        ensure!(fields.len() > first + 1, "`{line}` in PropertyValueAliases.txt has too few fields");
        let parts = match comment.contains('|') {
            true => comment.split('|').map(|part| part.trim().to_string()).collect(),
            false => Vec::new(),
        };
        values.entry(fields[0].clone()).or_default().push(Value {
            short: fields[first].clone(),
            long: fields[first + 1].clone(),
            names: fields[1..].to_vec(),
            parts,
        });
    }
    for (property, values) in &values {
        let names: Vec<_> = values.iter().map(|value| &value.names[..]).collect();
        are_told_apart(&format!("the values of {property}"), &names)?;
    }
    Ok(values)
}

/// The files that have the values of properties with names, a line for some code points and one value, by the short names of the
/// properties, and the files that have them once more.
const NAMED: &[(&str, &str, Option<&str>)] = &[
    ("age", "DerivedAge.txt", None),
    ("blk", "Blocks.txt", None),
    ("sc", "Scripts.txt", None),
    ("bc", "DerivedBidiClass.txt", None),
    ("ccc", "DerivedCombiningClass.txt", None),
    ("dt", "DerivedDecompositionType.txt", None),
    ("ea", "DerivedEastAsianWidth.txt", Some("EastAsianWidth.txt")),
    ("gc", "DerivedGeneralCategory.txt", None),
    ("GCB", "GraphemeBreakProperty.txt", None),
    ("hst", "HangulSyllableType.txt", None),
    ("InPC", "IndicPositionalCategory.txt", None),
    ("InSC", "IndicSyllabicCategory.txt", None),
    ("jg", "DerivedJoiningGroup.txt", None),
    ("jt", "DerivedJoiningType.txt", None),
    ("lb", "DerivedLineBreak.txt", Some("LineBreak.txt")),
    ("nt", "DerivedNumericType.txt", None),
    ("SB", "SentenceBreakProperty.txt", None),
    ("vo", "VerticalOrientation.txt", None),
    ("WB", "WordBreakProperty.txt", None),
];

/// The files that have several properties, whose lines name one.
const TOGETHER: &[&str] = &[
    "PropList.txt",
    "DerivedCoreProperties.txt",
    "DerivedNormalizationProps.txt",
    "DerivedBinaryProperties.txt",
    "emoji-data.txt",
];

/// Everything while it is read.
struct Reading<'a> {
    files: &'a Files,
    values: BTreeMap<String, Vec<Value>>,
    columns: BTreeMap<String, (Column, u32)>,
    mappings: BTreeMap<String, Mapping>,
}

impl Reading<'_> {
    /// The place of a value in the list of its property.
    fn value(&self, property: &str, name: &str) -> Result<u32> {
        let values = self.values.get(property).with_context(|| format!("{property} has no named values"))?;
        // A file has one of the names, but for the blocks, whose names there have spaces and hyphens.
        let exact = values.iter().position(|value| value.names.iter().any(|known| known == name));
        let found =
            exact.or_else(|| values.iter().position(|v| v.names.iter().any(|n| is_same_name(n, name))));
        let place = found.with_context(|| format!("{property} has no value `{name}`"))?;
        Ok(u32::try_from(place)?)
    }

    /// The first default of a property, which is for all code points, and the others.
    fn defaults(&self, property: &str, missing: &[(Range, Vec<String>)]) -> Result<Column> {
        let ((all, of_all), others) =
            missing.split_first().with_context(|| format!("no @missing for {property}"))?;
        ensure!(*all == ALL, "the first @missing of {property} is not for all code points");
        let mut column = Column::new(self.value(property, &of_all[0])?);
        for (points, value) in others {
            column.default(*points, self.value(property, &value[0])?);
        }
        Ok(column)
    }

    /// A property whose values one file has.
    fn named(&mut self, property: &str, file: &str) -> Result<Column> {
        let mut missing = self.files.missing(file)?;
        if property == "gc" {
            // Each code point is in the file, and those that are not assigned have a value there.
            missing = vec![(ALL, vec!["Unassigned".to_string()])];
        }
        let mut column = self.defaults(property, &missing)?;
        let mut lines = Vec::new();
        self.files.each(file, |fields| {
            ensure!(fields.len() == 2, "{} fields and not 2", fields.len());
            lines.push((range(fields[0])?, fields[1].to_string()));
            Ok(())
        })?;
        for (points, value) in lines {
            column
                .set(points, self.value(property, &value)?)
                .with_context(|| format!("{property} in {file}"))?;
        }
        Ok(column)
    }

    /// `ucd/extracted/` has the same values (spec 061 FR1). The other file has one default for all code points and tells the rest in
    /// its comments, so only what it lists is compared.
    fn is_said_again(&mut self, property: &str, file: &str, column: &Column, again: &str) -> Result<()> {
        let other = self.named(property, again)?;
        let differs = (0..CODE_POINTS).find(|c| other.is_set[*c] && other.values[*c] != column.values[*c]);
        ensure!(
            differs.is_none(),
            "{property} of U+{:04X} is another one in {again} than in {file}",
            differs.unwrap_or_default()
        );
        Ok(())
    }

    fn keep(&mut self, property: &str, column: Column, default: u32) {
        self.columns.insert(property.to_string(), (column, default));
    }

    /// The properties of files that have several of them.
    fn together(&mut self, wanted: &BTreeMap<String, Property>) -> Result<()> {
        // The values of the properties with two fields, whose defaults the files give.
        for file in TOGETHER {
            for (points, fields) in self.files.missing(file)? {
                let [name, value] = &fields[..] else { continue };
                let Some(property) = wanted.get(name).filter(|property| property.kind == Kind::Named) else {
                    continue;
                };
                ensure!(points == ALL, "a default of {name} for some code points");
                let default = self.value(&property.short, value)?;
                self.keep(&property.short, Column::new(default), default);
            }
            let mut lines: Vec<(Range, Vec<String>)> = Vec::new();
            self.files.each(file, |fields| {
                lines.push((range(fields[0])?, fields[1..].iter().map(ToString::to_string).collect()));
                Ok(())
            })?;
            for (points, fields) in lines {
                self.line_of_several(wanted, points, &fields)
                    .with_context(|| format!("{fields:?} in {file}"))?;
            }
        }
        Ok(())
    }

    fn line_of_several(
        &mut self,
        wanted: &BTreeMap<String, Property>,
        points: Range,
        fields: &[String],
    ) -> Result<()> {
        // `emoji-data.txt` and `PropList.txt` have binary properties by their long names.
        let Some(property) = wanted.get(&fields[0]) else {
            let is_left_out = LEFT_OUT.contains(&fields[0].as_str()) || fields[0] == "FC_NFKC";
            ensure!(is_left_out, "an unknown property");
            return Ok(());
        };
        match (property.kind, &fields[1..]) {
            (Kind::Binary, []) => {
                let own = self.columns.entry(property.short.clone());
                own.or_insert_with(|| (Column::new(0), 0)).0.set(points, 1)
            }
            (Kind::Named, [value]) => {
                let value = self.value(&property.short, value)?;
                let (column, _) = self.columns.get_mut(&property.short).context("no default")?;
                column.set(points, value)
            }
            (Kind::Mapping, [value]) => {
                let to = crate::files::points(value)?;
                let own = self.mappings.entry(property.short.clone()).or_default();
                for c in points.0..=points.1 {
                    ensure!(own.insert(c, to.clone()).is_none(), "U+{c:04X} has two values");
                }
                Ok(())
            }
            _ => bail!("{} fields", fields.len()),
        }
    }
}

/// One line of `UnicodeData.txt`, or two for a range.
struct Character {
    points: Range,
    fields: Vec<String>,
}

fn characters(files: &Files) -> Result<Vec<Character>> {
    let mut found: Vec<Character> = Vec::new();
    let mut open: Option<(u32, String)> = None;
    files.each("UnicodeData.txt", |fields| {
        ensure!(fields.len() == 15, "{} fields and not 15", fields.len());
        let c = point(fields[0])?;
        let own: Vec<String> = fields.iter().map(ToString::to_string).collect();
        if let Some(name) = fields[1].strip_suffix(", First>") {
            ensure!(open.is_none(), "a range in a range");
            open = Some((c, name.to_string()));
        } else if let Some((first, name)) = open.take() {
            ensure!(fields[1].strip_suffix(", Last>") == Some(&name), "the range of {name} has no end");
            found.push(Character { points: (first, c), fields: own });
        } else {
            found.push(Character { points: (c, c), fields: own });
        }
        Ok(())
    })?;
    ensure!(open.is_none(), "a range without its end in UnicodeData.txt");
    Ok(found)
}

/// What a version of the database says.
pub fn read(files: &Files) -> Result<Data> {
    let properties = properties(files)?;
    let mut by_name: BTreeMap<String, Property> = BTreeMap::new();
    for property in &properties {
        by_name.extend(property.names.iter().map(|name| (name.clone(), property.clone())));
    }
    let mut reading =
        Reading { files, values: named_values(files)?, columns: BTreeMap::new(), mappings: BTreeMap::new() };
    for (property, file, again) in NAMED {
        let column = reading.named(property, file)?;
        if let Some(again) = again {
            reading.is_said_again(property, file, &column, again)?;
        }
        let default = match *property {
            "gc" => reading.value("gc", "Unassigned")?,
            _ => reading.value(property, &files.missing(file)?[0].1[0])?,
        };
        reading.keep(property, column, default);
    }
    reading.together(&by_name)?;
    let mut exclusions = Column::new(0);
    files.each("CompositionExclusions.txt", |fields| exclusions.set(range(fields[0])?, 1))?;
    reading.keep("CE", exclusions, 0);
    let numbers = numbers(&mut reading)?;
    let scripts = scripts(&mut reading)?;
    let conditional = mappings(&mut reading)?;
    let turkic = folding(&mut reading)?;
    brackets(&mut reading)?;
    let Reading { values, columns, mappings, .. } = reading;
    let defaults = columns.iter().map(|(name, (_, default))| (name.clone(), *default)).collect();
    let runs: BTreeMap<String, Runs> =
        columns.into_iter().map(|(name, (column, _))| (name, column.runs())).collect();
    let data = Data {
        version: files.version.clone(),
        properties,
        values,
        runs,
        defaults,
        numbers,
        scripts,
        mappings,
        conditional,
        turkic,
        shaping: shaping(files)?,
        best_fits: best_fits(files)?,
        upright: upright(files)?,
        corrections: sequences::corrections(files)?,
        idna: sequences::idna(files)?,
        keys: sequences::keys(files)?,
        emoji: sequences::emoji(files)?,
        variants: sequences::variants(files)?,
        conjuncts_begin_with_a_consonant: false,
        lines: None,
    };
    data.is_whole()?;
    data.is_what_characters_say(&characters(files)?)?;
    Ok(data)
}

/// `ArabicShaping.txt`, whose fields are the code point, a name, the Joining_Type and the Joining_Group.
fn shaping(files: &Files) -> Result<Vec<(u32, String, String)>> {
    let mut found = Vec::new();
    files.each("ArabicShaping.txt", |fields| {
        ensure!(fields.len() == 4, "{} fields and not 4", fields.len());
        found.push((point(fields[0])?, fields[2].to_string(), fields[3].to_string()));
        Ok(())
    })?;
    Ok(found)
}

/// The characters whose line in `BidiMirroring.txt` has the comment `[BEST FIT]`.
fn best_fits(files: &Files) -> Result<Vec<u32>> {
    let lines = files.text("BidiMirroring.txt")?.lines().filter(|line| !line.starts_with('#'));
    let own = lines.filter(|line| line.contains("# [BEST FIT] "));
    own.map(|line| point(line.split(';').next().unwrap_or_default().trim())).collect()
}

/// `#         Number Forms:                       U+2150..U+218F`, in the comments of `VerticalOrientation.txt`.
fn upright(files: &Files) -> Result<Vec<Range>> {
    let comments = files.text("VerticalOrientation.txt")?.lines().map_while(|line| line.strip_prefix('#'));
    let ranges = comments.filter_map(|line| line.rsplit_once(' ')).map(|(_, last)| last.trim());
    ranges.filter(|last| last.starts_with("U+")).map(|last| range(&last.replace("U+", ""))).collect()
}

/// Numeric_Value, of which `DerivedNumericValues.txt` has the exact number in its last field.
fn numbers(reading: &mut Reading) -> Result<Vec<String>> {
    let mut numbers = vec!["NaN".to_string()];
    let mut column = Column::new(0);
    reading.files.each("DerivedNumericValues.txt", |fields| {
        ensure!(fields.len() == 4, "{} fields and not 4", fields.len());
        let number = fields[3].to_string();
        let place = numbers.iter().position(|known| *known == number).unwrap_or_else(|| {
            numbers.push(number);
            numbers.len() - 1
        });
        column.set(range(fields[0])?, u32::try_from(place)?)
    })?;
    reading.keep("nv", column, 0);
    Ok(numbers)
}

/// Script_Extensions: that of Script, `<script>`, where the file says nothing (UAX #44 §4.2.10).
fn scripts(reading: &mut Reading) -> Result<Vec<Vec<String>>> {
    let files = reading.files;
    let missing = files.missing("ScriptExtensions.txt")?;
    ensure!(missing == [(ALL, vec!["<script>".to_string()])], "another default of scx: {missing:?}");
    let mut sets = vec![Vec::new()];
    let mut column = Column::new(0);
    files.each("ScriptExtensions.txt", |fields| {
        ensure!(fields.len() == 2, "{} fields and not 2", fields.len());
        let set: Vec<String> = fields[1].split_whitespace().map(str::to_string).collect();
        for script in &set {
            reading.value("sc", script)?;
        }
        let place = sets.iter().position(|known| *known == set).unwrap_or_else(|| {
            sets.push(set);
            sets.len() - 1
        });
        column.set(range(fields[0])?, u32::try_from(place)?)
    })?;
    reading.keep("scx", column, 0);
    Ok(sets)
}

/// The mappings of `UnicodeData.txt` and `SpecialCasing.txt`, only where they are not the code point itself, as it is where neither
/// file has one.
fn mappings(reading: &mut Reading) -> Result<Vec<Conditional>> {
    let mut own: BTreeMap<&str, Mapping> =
        ["dm", "suc", "slc", "stc", "uc", "lc", "tc"].map(|p| (p, Mapping::new())).into();
    for Character { points: (first, last), fields } in characters(reading.files)? {
        let mut put = |property: &str, to: Vec<u32>| -> Result<()> {
            ensure!(first == last, "a range of characters with a mapping");
            own.entry_mut(property)?.insert(first, to);
            Ok(())
        };
        if !fields[5].is_empty() {
            let mapping = fields[5].rsplit_once('>').map_or(&fields[5][..], |(_, mapping)| mapping);
            put("dm", points(mapping)?)?;
        }
        // Without one for titles, the one for capitals counts (UAX #44 §5.3, table 9).
        let title = if fields[14].is_empty() { &fields[12] } else { &fields[14] };
        for (simple, full, field) in
            [("suc", "uc", &fields[12]), ("slc", "lc", &fields[13]), ("stc", "tc", title)]
        {
            if !field.is_empty() {
                put(simple, vec![point(field)?])?;
                put(full, vec![point(field)?])?;
            }
        }
    }
    let mut conditional = Vec::new();
    reading.files.each("SpecialCasing.txt", |fields| {
        // `<code>; <lower>; <title>; <upper>; (<condition_list>;)?`, and what follows the last semicolon is empty.
        ensure!(fields.len() == 5 || fields.len() == 6 && fields[5].is_empty(), "{} fields", fields.len());
        let c = point(fields[0])?;
        let (lower, title, upper) = (points(fields[1])?, points(fields[2])?, points(fields[3])?);
        let conditions: Vec<String> = fields[4].split_whitespace().map(str::to_string).collect();
        if conditions.is_empty() {
            for (property, to) in [("lc", lower), ("tc", title), ("uc", upper)] {
                own.entry_mut(property)?.insert(c, to);
            }
        } else {
            conditional.push(Conditional { point: c, lower, title, upper, conditions });
        }
        Ok(())
    })?;
    for (property, mapping) in own {
        let mapping = mapping.into_iter().filter(|(c, to)| to[..] != [*c]).collect();
        reading.mappings.insert(property.to_string(), mapping);
    }
    Ok(conditional)
}

/// The mapping of a property that has to be there.
trait EntryMut {
    fn entry_mut(&mut self, property: &str) -> Result<&mut Mapping>;
}

impl EntryMut for BTreeMap<&str, Mapping> {
    fn entry_mut(&mut self, property: &str) -> Result<&mut Mapping> {
        self.get_mut(property).with_context(|| format!("no mapping {property}"))
    }
}

/// `CaseFolding.txt`: the lines with the status C or S are the simple mapping, and those with C or F the full one. Those with the
/// status T, which take the place of others for Turkic languages, are apart.
fn folding(reading: &mut Reading) -> Result<Mapping> {
    let (mut simple, mut full, mut turkic) = (Mapping::new(), Mapping::new(), Mapping::new());
    reading.files.each("CaseFolding.txt", |fields| {
        ensure!(fields.len() == 4 && fields[3].is_empty(), "{} fields", fields.len());
        let (c, to) = (point(fields[0])?, points(fields[2])?);
        let into: Vec<&mut Mapping> = match fields[1] {
            "C" => vec![&mut simple, &mut full],
            "S" => vec![&mut simple],
            "F" => vec![&mut full],
            "T" => vec![&mut turkic],
            status => bail!("the status {status}"),
        };
        for mapping in into {
            ensure!(mapping.insert(c, to.clone()).is_none(), "U+{c:04X} has two mappings");
        }
        Ok(())
    })?;
    reading.mappings.insert("scf".to_string(), simple);
    reading.mappings.insert("cf".to_string(), full);
    Ok(turkic)
}

/// Bidi_Paired_Bracket with its type, Bidi_Mirroring_Glyph and Equivalent_Unified_Ideograph: `<none>` where the files say nothing.
fn brackets(reading: &mut Reading) -> Result<()> {
    let mut pairs = Mapping::new();
    let none = reading.value("bpt", "None")?;
    let mut kinds = Column::new(none);
    let mut lines = Vec::new();
    reading.files.each("BidiBrackets.txt", |fields| {
        ensure!(fields.len() == 3, "{} fields and not 3", fields.len());
        lines.push((point(fields[0])?, point(fields[1])?, fields[2].to_string()));
        Ok(())
    })?;
    for (c, other, kind) in lines {
        kinds.set((c, c), reading.value("bpt", &kind)?)?;
        pairs.insert(c, vec![other]);
    }
    reading.keep("bpt", kinds, none);
    reading.mappings.insert("bpb".to_string(), pairs);
    for (property, file) in [("bmg", "BidiMirroring.txt"), ("EqUIdeo", "EquivalentUnifiedIdeograph.txt")] {
        let mut mapping = Mapping::new();
        reading.files.each(file, |fields| {
            ensure!(fields.len() == 2, "{} fields and not 2", fields.len());
            let (first, last) = range(fields[0])?;
            for c in first..=last {
                ensure!(mapping.insert(c, vec![point(fields[1])?]).is_none(), "U+{c:04X} has two values");
            }
            Ok(())
        })?;
        reading.mappings.insert(property.to_string(), mapping);
    }
    Ok(())
}

impl Data {
    /// The place of a value by one of its names.
    pub fn value(&self, property: &str, name: &str) -> Result<u32> {
        let values = self.values.get(property).with_context(|| format!("{property} has no named values"))?;
        let place = values.iter().position(|value| value.names.iter().any(|known| known == name));
        Ok(u32::try_from(place.with_context(|| format!("{property} has no value {name}"))?)?)
    }

    /// Whether a code point has a value, or a binary property.
    pub fn has(&self, property: &str, value: &str, c: u32) -> Result<bool> {
        let wanted = if value.is_empty() { 1 } else { self.value(property, value)? };
        let runs = self.runs.get(property).with_context(|| format!("{property} is not read"))?;
        Ok(at(runs, c) == wanted)
    }

    /// Every property of `PropertyAliases.txt` that is not left out has been read, and nothing else has.
    fn is_whole(&self) -> Result<()> {
        let wanted: BTreeSet<&str> = self.properties.iter().map(|property| &property.short[..]).collect();
        let read: BTreeSet<&str> = self.runs.keys().chain(self.mappings.keys()).map(String::as_str).collect();
        let missing: Vec<_> = wanted.difference(&read).collect();
        ensure!(missing.is_empty(), "no file has {missing:?}");
        let more: Vec<_> = read.difference(&wanted).collect();
        ensure!(more.is_empty(), "{more:?} are no properties");
        Ok(())
    }

    /// `ucd/extracted/` says of every assigned character what `UnicodeData.txt` says (spec 061 FR1).
    fn is_what_characters_say(&self, characters: &[Character]) -> Result<()> {
        let mut assigned = Column::new(0);
        for Character { points, fields } in characters {
            assigned.set(*points, 1)?;
            let kind = match fields[5].strip_prefix('<').and_then(|rest| rest.split_once('>')) {
                Some((kind, _)) => kind,
                // Hangul syllables have their mappings by arithmetic (chapter 3, §3.12).
                None if !fields[5].is_empty() || fields[1].starts_with("<Hangul Syllable") => "Canonical",
                None => "None",
            };
            let expected = [
                ("gc", &fields[2][..]),
                ("ccc", &fields[3][..]),
                ("bc", &fields[4][..]),
                ("dt", kind),
                ("Bidi_M", if fields[9] == "Y" { "Y" } else { "N" }),
            ];
            for (property, value) in expected {
                let runs = &self.runs[property];
                let place = match property {
                    "Bidi_M" => u32::from(value == "Y"),
                    "dt" => {
                        let same = |known: &Value| known.names.iter().any(|name| is_same_name(name, value));
                        let place = self.values["dt"].iter().position(same);
                        u32::try_from(place.with_context(|| format!("no Decomposition_Type {value}"))?)?
                    }
                    _ => self.value(property, value)?,
                };
                // Its runs go from one value to another one, so what they have at both ends and at each beginning between is all there is.
                let between = runs.iter().map(|(c, _)| *c).filter(|c| points.0 < *c && *c < points.1);
                for c in between.chain([points.0, points.1]) {
                    ensure!(at(runs, c) == place, "{property} of U+{c:04X} is not {value} in ucd/extracted");
                }
            }
            // With Numeric_Type=Decimal the number is in the fields 6, 7 and 8, with Digit in 7 and 8, and else in 8 alone (table 9).
            let kind = match (&fields[6][..], &fields[7][..], &fields[8][..]) {
                ("", "", "") => {
                    // Some have theirs from the files of Unihan (UAX #44 §5.3, table 9).
                    let is_number = [points.0, points.1].map(|c| self.has("nt", "None", c).map(|none| !none));
                    let [first, last] = is_number;
                    ensure!(
                        !(first? || last?) || self.has("Ideo", "", points.0)?,
                        "Numeric_Type of U+{:04X} comes from nowhere",
                        points.0
                    );
                    continue;
                }
                (decimal, digit, number) if !decimal.is_empty() => {
                    ensure!(decimal == digit && digit == number, "three numbers of U+{:04X}", points.0);
                    "Decimal"
                }
                ("", digit, number) if !digit.is_empty() => {
                    ensure!(digit == number, "two numbers of U+{:04X}", points.0);
                    "Digit"
                }
                _ => "Numeric",
            };
            ensure!(self.has("nt", kind, points.0)?, "Numeric_Type of U+{:04X} is not {kind}", points.0);
            let number = &self.numbers[at(&self.runs["nv"], points.0) as usize];
            // One file has some fractions in lowest terms and the other one has not: 1/6 is 2/12. What is none is no number.
            ensure!(
                is_same_number(number, &fields[8]).unwrap_or(false),
                "Numeric_Value of U+{:04X} is {number}, and not {}",
                points.0,
                fields[8]
            );
        }
        for c in 0..u32::try_from(CODE_POINTS)? {
            let is_unassigned = assigned.values[c as usize] == 0;
            ensure!(
                self.has("gc", "Cn", c)? == is_unassigned,
                "U+{c:04X} is not assigned in one of two files"
            );
        }
        Ok(())
    }
}

#[cfg(test)]
impl Data {
    /// A small version, by a line for each property: `gc: Cn | Lu 41 C0..D6 | Mn` has the values of a property with named ones, the
    /// default first, each with its code points; `OMath= 5E` has those with a binary property; `dm> C0 41 300 | AD` is a mapping.
    pub fn of(text: &str) -> Data {
        let mut data = Data {
            version: "2.1.0".to_string(),
            properties: Vec::new(),
            values: BTreeMap::new(),
            runs: BTreeMap::new(),
            defaults: BTreeMap::new(),
            numbers: Vec::new(),
            scripts: vec![Vec::new()],
            mappings: BTreeMap::new(),
            conditional: Vec::new(),
            turkic: Mapping::new(),
            shaping: Vec::new(),
            best_fits: Vec::new(),
            upright: Vec::new(),
            corrections: Vec::new(),
            idna: Idna { runs: Vec::new(), mappings: BTreeMap::new() },
            keys: Keys { elements: BTreeMap::new(), implicit: Vec::new() },
            emoji: BTreeMap::new(),
            variants: BTreeMap::new(),
            conjuncts_begin_with_a_consonant: false,
            lines: None,
        };
        let hex = |digits: &str| u32::from_str_radix(digits, 16).unwrap();
        let ranges = |words: &[&str]| -> Vec<Range> {
            let ends = words.iter().map(|word| word.split_once("..").unwrap_or((word, word)));
            ends.map(|(first, last)| (hex(first), hex(last))).collect()
        };
        for line in text.lines().map(str::trim).filter(|line| !line.is_empty()) {
            let at = line.find([':', '=', '>']).unwrap();
            let (short, given) = (line[..at].to_string(), &line[at + 1..]);
            let items: Vec<Vec<&str>> =
                given.split('|').map(|item| item.split_whitespace().collect()).collect();
            let mut column = Column::new(0);
            match line.as_bytes()[at] {
                b':' => {
                    let value = |name: &str| Value {
                        short: name.to_string(),
                        long: name.to_string(),
                        names: vec![name.to_string()],
                        parts: Vec::new(),
                    };
                    for (place, item) in (0..).zip(&items) {
                        ranges(&item[1..]).into_iter().for_each(|points| column.set(points, place).unwrap());
                    }
                    data.values.insert(short.clone(), items.iter().map(|item| value(item[0])).collect());
                }
                b'=' => ranges(&items[0]).into_iter().for_each(|points| column.set(points, 1).unwrap()),
                _ => {
                    let own = |item: &Vec<&str>| {
                        item.split_first().map(|(c, to)| (hex(c), to.iter().map(|c| hex(c)).collect()))
                    };
                    data.mappings.insert(short, items.iter().filter_map(own).collect());
                    continue;
                }
            }
            data.defaults.insert(short.clone(), 0);
            data.runs.insert(short, column.runs());
        }
        data
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VALUES: &str = "lb ; PO ; Postfix_Numeric\nlb ; PR ; Prefix_Numeric\nlb ; XX ; Unknown\n\
        ccc; 230; A ; Above\nblk; NB ; No_Block\nblk; Latin_1_Sup ; Latin_1_Supplement ; Latin_1\n";

    /// What a file says of a property, and `again` another one.
    fn read(property: &str, text: &str, again: &str) -> Result<Column> {
        let files = [("PropertyValueAliases.txt", VALUES), ("One.txt", text), ("Other.txt", again)];
        let files = Files::of("2.1.0", &files);
        let values = named_values(&files)?;
        let mut reading =
            Reading { files: &files, values, columns: BTreeMap::new(), mappings: BTreeMap::new() };
        let column = reading.named(property, "One.txt")?;
        reading.is_said_again(property, "One.txt", &column, "Other.txt")?;
        Ok(column)
    }

    const LINES: &str = "# @missing: 0000..10FFFF; Unknown\n# @missing: 20A0..20CF; Prefix_Numeric\n\
        20A7 ; PO # Sc PESETA SIGN\n20AA..20AB;XX\n";
    const ALONE: &str = "# @missing: 0000..10FFFF; Unknown\n";

    /// spec 061 FR1: a code point that no line has gets the value of the last `@missing` line that has it, also in the middle of what is
    /// listed; and all of them get one.
    #[test]
    fn missing_values_are_those_of_the_files() {
        let column = read("lb", LINES, &format!("{ALONE}20A7;PO\n")).unwrap();
        let name = |c: usize| ["PO", "PR", "XX"][column.values[c] as usize];
        assert_eq!(
            [0, 0x209F, 0x20A0, 0x20A7, 0x20AA, 0x20CF, 0x20D0, 0x10_FFFF].map(name),
            ["XX", "XX", "PR", "PO", "XX", "PR", "XX", "XX"]
        );
        let runs = column.runs();
        let starts: Vec<u32> = runs.iter().map(|(first, _)| *first).collect();
        assert_eq!(starts, [0, 0x20A0, 0x20A7, 0x20A8, 0x20AA, 0x20AC, 0x20D0]);
        assert!((0..CODE_POINTS).step_by(7).all(|c| at(&runs, c as u32) == column.values[c]));
        // Without a default for all code points some would have no value.
        let without = LINES.replace("0000..10FFFF", "0000..FFFF");
        assert!(read("lb", &without, ALONE).is_err());
        assert!(read("lb", "20A7;PO\n", ALONE).is_err());
    }

    /// spec 061 FR1: no code point has two values, no file has a value that nobody knows, and a file of `ucd/extracted/` does not say
    /// something else than the file that it is from.
    #[test]
    fn values_that_contradict_each_other_are_refused() {
        for (text, again, why) in [
            (format!("{LINES}20A7;PO\n"), ALONE.to_string(), "U+20A7 has two values"),
            (format!("{LINES}20A9..20AA;PR\n"), ALONE.to_string(), "U+20AA has two values"),
            (format!("{LINES}20A8;QQ\n"), ALONE.to_string(), "lb has no value `QQ`"),
            (LINES.to_string(), format!("{ALONE}20A7;PR\n"), "lb of U+20A7 is another one"),
        ] {
            let error = format!("{:#}", read("lb", &text, &again).map(|_| ()).unwrap_err());
            assert!(error.contains(why), "{error}");
        }
    }

    /// spec 061 FR1: a file has a value by any of its names, and blocks by names with spaces and hyphens.
    #[test]
    fn values_are_found_by_their_names() {
        let column = read("blk", "# @missing: 0000..10FFFF; No_Block\n0080..00FF; Latin-1 Supplement\n", &{
            "# @missing: 0000..10FFFF; NB\n0080..00FF; Latin_1\n".to_string()
        });
        assert_eq!(column.unwrap().runs(), [(0, 0), (0x80, 1), (0x100, 0)]);
        assert!(is_same_name("Is_Greek", "greek") && is_same_name("IS", "is") && !is_same_name("IS", ""));
        let read = |lines: &str| named_values(&Files::of("2.1.0", &[("PropertyValueAliases.txt", lines)]));
        assert!(read("blk; Greek; Greek\nblk; NB; No_Block\nsc ; Grek; Greek ; Is_Greek\n").is_ok());
        let two = read("blk; Greek; Greek_And_Coptic\nblk; NB; is-greek\n").unwrap_err().to_string();
        assert!(two.starts_with("two of the values of blk have a name like `is-greek`"), "{two}");
        let properties = "# Binary Properties\nAlpha; Alphabetic\nabc; is alpha\n";
        assert!(super::properties(&Files::of("2.1.0", &[("PropertyAliases.txt", properties)])).is_err());
        assert!(is_same_number("2/12", "1/6").unwrap() && !is_same_number("-1/2", "1/2").unwrap());
        assert!(fraction("1/0").is_err() && fraction("½").is_err());
    }

    /// spec 061 FR1: a character without a title case has its upper case there, which no line of the newest version leaves to this rule;
    /// `SpecialCasing.txt` takes the place of a mapping, and a condition of it leaves the mapping as it is; and a character that a
    /// mapping does not change is not in it.
    #[test]
    fn cases_come_from_both_files() {
        const CHARACTERS: &str = "0041;A;Lu;0;L;;;;;N;;;;0061;\n0061;a;Ll;0;L;;;;;N;;;0041;;\n00DF;ß;Ll;0;L;;;;;N;;;;;\n\
            0130;İ;Lu;0;L;0049 0307;;;;N;;;;0069;\n01C5;ǅ;Lt;0;L;<compat> 0044 017E;;;;N;;;01C4;01C6;01C5\n\
            01C6;ǆ;Ll;0;L;<compat> 0064 017E;;;;N;;;01C4;;01C5\n";
        const SPECIAL: &str = "00DF; 00DF; 0053 0073; 0053 0053; # LATIN SMALL LETTER SHARP S\n0130; 0069 0307; 0130; 0130;\n\
            0130; 0069; 0130; 0130; tr Not_Before_Dot; # a condition\n";
        let files = Files::of("2.1.0", &[("UnicodeData.txt", CHARACTERS), ("SpecialCasing.txt", SPECIAL)]);
        let mut reading = Reading {
            files: &files,
            values: BTreeMap::new(),
            columns: BTreeMap::new(),
            mappings: BTreeMap::new(),
        };
        let conditional = mappings(&mut reading).unwrap();
        for (property, expected) in [
            ("suc", &[(0x61, &[0x41][..]), (0x1C5, &[0x1C4]), (0x1C6, &[0x1C4])][..]),
            ("stc", &[(0x61, &[0x41]), (0x1C6, &[0x1C5])]),
            ("slc", &[(0x41, &[0x61]), (0x130, &[0x69]), (0x1C5, &[0x1C6])]),
            ("uc", &[(0x61, &[0x41]), (0xDF, &[0x53, 0x53]), (0x1C5, &[0x1C4]), (0x1C6, &[0x1C4])]),
            ("tc", &[(0x61, &[0x41]), (0xDF, &[0x53, 0x73]), (0x1C6, &[0x1C5])]),
            ("lc", &[(0x41, &[0x61]), (0x130, &[0x69, 0x307]), (0x1C5, &[0x1C6])]),
            ("dm", &[(0x130, &[0x49, 0x307]), (0x1C5, &[0x44, 0x17E]), (0x1C6, &[0x64, 0x17E])]),
        ] {
            let own: Vec<(u32, &[u32])> =
                reading.mappings[property].iter().map(|(c, to)| (*c, &to[..])).collect();
            assert_eq!(own, expected, "{property}");
        }
        let [Conditional { point: 0x130, lower, conditions, .. }] = &conditional[..] else {
            panic!("{} mappings with a condition", conditional.len())
        };
        assert_eq!(
            (&lower[..], &conditions[..]),
            (&[0x69][..], &["tr".to_string(), "Not_Before_Dot".into()][..])
        );
    }

    /// spec 061 FR1: what `UnicodeData.txt` says of a character is what `ucd/extracted/` says of it.
    #[test]
    fn characters_have_the_extracted_values() {
        const EXTRACTED: &str = "gc: Cn | Lu 41 C0 | Lo 3400..4DBF AC00..D7A3 | No BD\n ccc: 0 | 230 300\n bc: L | ON BD\n\
            dt: None | Canonical C0 AC00..D7A3 | Fraction BD\n Bidi_M=\n nt: None | Decimal | Digit | Numeric BD 3401\n\
            Ideo= 3400..4DBF\n nv: NaN | 1/2 BD";
        const CHARACTERS: &str = "0041;LATIN CAPITAL LETTER A;Lu;0;L;;;;;N;;;;0061;\n\
            00BD;VULGAR FRACTION ONE HALF;No;0;ON;<fraction> 0031 2044 0032;;;1/2;N;;;;;\n\
            00C0;LATIN CAPITAL LETTER A WITH GRAVE;Lu;0;L;0041 0300;;;;N;;;;00E0;\n\
            3400;<CJK Ideograph Extension A, First>;Lo;0;L;;;;;N;;;;;\n\
            4DBF;<CJK Ideograph Extension A, Last>;Lo;0;L;;;;;N;;;;;\n\
            AC00;<Hangul Syllable, First>;Lo;0;L;;;;;N;;;;;\nD7A3;<Hangul Syllable, Last>;Lo;0;L;;;;;N;;;;;\n";
        let check = |extracted: &str, characters_: &str| -> Result<()> {
            let mut data = Data::of(extracted);
            data.numbers = vec!["NaN".into(), "1/2".into()];
            data.is_what_characters_say(&characters(&Files::of(
                "2.1.0",
                &[("UnicodeData.txt", characters_)],
            ))?)
        };
        check(EXTRACTED, CHARACTERS).unwrap();
        for (from, to, why) in [
            ("Lu 41 C0", "Lu 41 C0..C1", "U+00C1 is not assigned in one of two files"),
            ("Lu 41 C0", "Lu 41", "gc of U+00C0 is not Lu"),
            ("| 230 300", "| 230 41", "ccc of U+0041 is not 0"),
            ("ON BD", "ON BD 41", "bc of U+0041 is not L"),
            ("Canonical C0 AC00..D7A3", "Canonical C0", "dt of U+AC00 is not Canonical"),
            ("Fraction BD", "Fraction BD 41", "dt of U+0041 is not None"),
            ("Bidi_M=", "Bidi_M= 41", "Bidi_M of U+0041 is not N"),
            ("Digit | Numeric BD 3401", "Digit BD | Numeric 3401", "Numeric_Type of U+00BD is not Numeric"),
            ("Numeric BD 3401", "Numeric BD 41 3401", "Numeric_Type of U+0041 comes from nowhere"),
            ("1/2 BD", "1/2 41", "Numeric_Value of U+00BD is NaN"),
        ] {
            assert!(EXTRACTED.contains(from), "{from}");
            let error = check(&EXTRACTED.replace(from, to), CHARACTERS).unwrap_err().to_string();
            assert!(error.contains(why), "{error}");
        }
        for wrong in [
            CHARACTERS.replace("Extension A, Last>", "Extension B, Last>"),
            CHARACTERS.replace("4DBF;<CJK Ideograph Extension A, Last>;Lo;0;L;;;;;N;;;;;\n", ""),
            CHARACTERS.replace(";;;1/2;", ";;;"),
        ] {
            assert!(check(EXTRACTED, &wrong).is_err(), "{wrong}");
        }
    }
}
