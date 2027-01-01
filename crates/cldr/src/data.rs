//! The file that a run of Lean reads (spec 017 FR3): every file of the locale data that Intl needs, as a tree of elements, a line for each.
//!
//! A line has fields with a tab between them: how deep the element is, its name, each attribute that distinguishes it as `@name=value` and
//! each other one that is a value as `%name=value`, by their names in alphabetical order, and its text behind a `"`. In a value `\` stands in front of `t`, `n`, `r` or itself.
//! A line `# path` stands in front of each file, and the first line says how many there are; the lines after it say where each begins, so that a run
//! reads only those that it asks for. One document is ours, `parts`: which locales have which parts in a document of their own.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::dtd::{DocumentType, Kind};
use crate::xml::{self, Element};

/// The directories of a release that Intl reads.
const DIRECTORIES: [&str; 7] = ["main", "supplemental", "bcp47", "collation", "segments", "rbnf", "validity"];

/// The files that have no XML and are in the format of the Character Database: a line for each entry, whose fields have a `;` between them.
const TABLES: [&str; 1] = ["properties/scriptMetadata"];

/// Which locales have a part in their own document, such as `numbers/symbols/decimal`: a run that wants to know it of all of them would have to read them all. It is a document of ours beside those of the release.
const PARTS: &str = "parts";

/// How many names the path of a part has.
const DEPTH: usize = 3;

/// How far a value has been confirmed, from the least to the most (UTS #35 Part 1, `#Attribute_draft`).
const DRAFTS: [&str; 4] = ["unconfirmed", "provisional", "contributed", "approved"];

/// Every file, by its path without its ending: `main/en_GB`.
pub fn read(release: &Path) -> Result<BTreeMap<String, String>> {
    let common = release.join("data/common");
    let mut types: BTreeMap<String, DocumentType> = BTreeMap::new();
    let mut found = BTreeMap::new();
    let mut parts = Parts::default();
    for directory in DIRECTORIES {
        let own = common.join(directory);
        let mut count = 0;
        for entry in std::fs::read_dir(&own).with_context(|| format!("reading {}", own.display()))? {
            let path = entry?.path();
            if path.extension().is_none_or(|ending| ending != "xml") {
                continue;
            }
            count += 1;
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file without a name")?;
            let name = format!("{directory}/{name}");
            let source =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let root = xml::read(&source).with_context(|| name.clone())?;
            if let Some(locale) = name.strip_prefix("main/") {
                parts.add(locale, &root).with_context(|| name.clone())?;
            }
            let own_type = match types.get(&root.name) {
                Some(known) => known,
                None => {
                    let read = document_type(&common, &source).with_context(|| name.clone())?;
                    types.entry(root.name.clone()).or_insert(read)
                }
            };
            let mut lines = String::new();
            write_element(&mut lines, &root, 0, own_type).with_context(|| name.clone())?;
            found.insert(name, lines);
        }
        ensure!(count > 0, "{} has no XML", own.display());
    }
    for name in TABLES {
        let path = common.join(format!("{name}.txt"));
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        found.insert(name.to_string(), write_table(&text)?);
    }
    found.insert(PARTS.to_string(), parts.write()?);
    Ok(found)
}

/// The parts of documents, each by how far the most confirmed of its values has been, with the locales whose document has it so.
#[derive(Default)]
struct Parts(BTreeMap<(String, usize), Vec<String>>);

impl Parts {
    fn add(&mut self, locale: &str, root: &Element) -> Result<()> {
        let mut own: BTreeMap<String, usize> = BTreeMap::new();
        for child in &root.children {
            most_confirmed(child, "", DRAFTS.len() - 1, &mut own)?;
        }
        for part in own {
            self.0.entry(part).or_default().push(locale.to_string());
        }
        Ok(())
    }

    fn write(&self) -> Result<String> {
        let mut lines = "0\tparts\n".to_string();
        for ((name, draft), locales) in &self.0 {
            let mut locales = locales.clone();
            locales.sort_unstable();
            writeln!(lines, "1\tpart\t%draft={}\t@name={name}\t\"{}", DRAFTS[*draft], locales.join(" "))?;
        }
        Ok(lines)
    }
}

/// Go through an element, and write down for the path of each that is not too deep how far the most confirmed value in it has been. What is said of an element holds for all that is in it, but for an element that says something
/// else of itself (`Intl.Data.Element.confirmed`).
fn most_confirmed(
    element: &Element,
    above: &str,
    outer: usize,
    found: &mut BTreeMap<String, usize>,
) -> Result<usize> {
    let own = match element.attributes.iter().find(|(name, _)| name == "draft") {
        // `true` is what was written before there were four of them.
        Some((_, draft)) if draft == "true" => 0,
        Some((_, draft)) => DRAFTS
            .iter()
            .position(|known| known == draft)
            .with_context(|| format!("line {}: `{draft}` says nothing of a draft", element.line))?,
        None => outer,
    };
    let path = format!("{above}{}", element.name);
    let below = format!("{path}/");
    let most = match &element.children[..] {
        [] => own,
        children => children.iter().try_fold(0, |most, child| {
            Ok::<_, anyhow::Error>(most.max(most_confirmed(child, &below, own, found)?))
        })?,
    };
    if path.split('/').count() <= DEPTH {
        let known = found.entry(path).or_insert(most);
        *known = most.max(*known);
    }
    Ok(most)
}

/// The entries of a table as elements: the first field tells an entry from the others, and each field has its number for a name.
fn write_table(text: &str) -> Result<String> {
    let mut lines = "0\ttable\n".to_string();
    for line in
        text.lines().map(|line| line.split('#').next().unwrap_or("").trim()).filter(|line| !line.is_empty())
    {
        write!(lines, "1\tentry")?;
        for (i, field) in line.split(';').enumerate() {
            write!(lines, "\t{}{i}={}", if i == 0 { '@' } else { '%' }, escaped(field.trim()))?;
        }
        lines.push('\n');
    }
    Ok(lines)
}

/// The document type that a file names.
fn document_type(common: &Path, source: &str) -> Result<DocumentType> {
    let named = source.split_once("<!DOCTYPE").context("a file without a document type")?.1;
    let path = named.split(['"', '\'']).nth(1).context("a document type without a path")?;
    let name = path.rsplit('/').next().context("a path without a name")?;
    let path = common.join("dtd").join(name);
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    DocumentType::read(&text).with_context(|| name.to_string())
}

fn write_element(lines: &mut String, element: &Element, depth: usize, of: &DocumentType) -> Result<()> {
    write!(lines, "{depth}\t{}", element.name)?;
    let mut attributes: Vec<(Kind, &str, String)> = Vec::new();
    for (name, value) in &element.attributes {
        // How far an element has been confirmed is a remark for its document type, and says all the same whether a program takes it (`Intl.Data.Draft`).
        let kind = if name == "draft" { Some(Kind::Value) } else { of.kind(&element.name, name) };
        let Some(kind) = kind else {
            bail!("line {}: the document type has no `{name}` for <{}>", element.line, element.name);
        };
        attributes.push((kind, name, of.value(&element.name, name, value)));
    }
    for (name, kind, value) in of.defaults(&element.name) {
        if element.attributes.iter().all(|(own, _)| own != name) {
            attributes.push((kind, name, value.to_string()));
        }
    }
    // Two elements are the same when the attributes that distinguish them are, in whatever order a file has them.
    attributes.sort_by_key(|(_, name, _)| *name);
    for (kind, name, value) in attributes {
        let mark = match kind {
            Kind::Key => '@',
            Kind::Value => '%',
            Kind::Remark => continue,
        };
        write!(lines, "\t{mark}{name}={}", escaped(&value))?;
    }
    if !element.text.is_empty() {
        write!(lines, "\t\"{}", escaped(&element.text))?;
    }
    lines.push('\n');
    element.children.iter().try_for_each(|child| write_element(lines, child, depth + 1, of))
}

fn escaped(value: &str) -> String {
    value.replace('\\', "\\\\").replace('\t', "\\t").replace('\n', "\\n").replace('\r', "\\r")
}

/// The file: its index, then every file.
pub fn write(version: &str, files: &BTreeMap<String, String>) -> Result<String> {
    let mut index = format!("cldr\t{version}\t{}\n", files.len());
    let mut at = 0;
    for (name, lines) in files {
        writeln!(index, "{name}\t{at}\t{}", lines.len())?;
        at += lines.len();
    }
    Ok(files.values().fold(index, |all, lines| all + lines))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR3, FR5: a part is as confirmed as the most confirmed value in it, what is said of an element holds for what is in it, and a part is told down to three names.
    #[test]
    fn parts_are_as_confirmed_as_their_best_value() {
        let add = |parts: &mut Parts, locale: &str, text: &str| parts.add(locale, &xml::read(text).unwrap());
        let mut parts = Parts::default();
        let lists = "<listPatterns draft=\"provisional\"><listPattern><listPatternPart type=\"2\">a</listPatternPart><listPatternPart type=\"end\" draft=\"contributed\">b</listPatternPart></listPattern></listPatterns>";
        add(&mut parts, "kl", &format!("<ldml>{lists}<numbers><symbols><decimal><deep draft=\"true\">.</deep></decimal></symbols></numbers></ldml>")).unwrap();
        add(&mut parts, "af", "<ldml><numbers><symbols><decimal>,</decimal></symbols></numbers></ldml>")
            .unwrap();
        add(&mut parts, "kl_GL", "<ldml><identity/></ldml>").unwrap();
        let part = |draft: &str, name: &str, locales: &str| {
            format!("1\tpart\t%draft={draft}\t@name={name}\t\"{locales}\n")
        };
        let expected = [
            part("approved", "identity", "kl_GL"),
            part("contributed", "listPatterns", "kl"),
            part("contributed", "listPatterns/listPattern", "kl"),
            part("contributed", "listPatterns/listPattern/listPatternPart", "kl"),
            part("unconfirmed", "numbers", "kl"),
            part("approved", "numbers", "af"),
            part("unconfirmed", "numbers/symbols", "kl"),
            part("approved", "numbers/symbols", "af"),
            part("unconfirmed", "numbers/symbols/decimal", "kl"),
            part("approved", "numbers/symbols/decimal", "af"),
        ];
        assert_eq!(parts.write().unwrap(), format!("0\tparts\n{}", expected.concat()));
        let why = add(&mut parts, "xx", "<ldml><numbers draft=\"new\"/></ldml>").unwrap_err();
        assert!(format!("{why:#}").contains("`new` says nothing of a draft"));
    }
}
