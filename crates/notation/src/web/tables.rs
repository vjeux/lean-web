//! The tables of a text as entries (`notation::forms` reads them): `tables.notation`, which `web lists` writes from the page and `gen --check` compares with it. So nobody writes a
//! row, and `gen` has them without the page.
//!
//! ```text
//! data properties: what the text says of each in its table
//!
//!   table properties ("Id", "Name", "Value", "Initial", …)
//!     "FillProperty" => "fill" => "<paint>" => "black" => …
//! ```
//!
//! Those of properties, attributes and elements have a fixed form. Any other is there when the phrasebook asks for it under `[tables]`, by the name of its unit and with the columns
//! that are looked at: `InterfaceSVGLength/table-1: 1 2`.

use notation::forms::{Cell, Forms, Table};

use super::*;

/// The file with the entries.
pub const FILE: &str = "tables";

/// What the words of an entry say, after its id.
const WORDS: &str = "what the text says of each in its table";

const HEAD: &str = "\
# The tables of this text, row by row: those of its properties, attributes and elements, and those that its phrasebook asks for (docs/notation.md, \"Tables of a fixed form\").
# `notation web lists` writes them from the page, and `gen --check` compares them with it.
";

/// The tables of a text that has not begun: what stands in a table counts as written, and the order is that of the lanes (spec 006 FR1, DEC-19). Whoever begins with the text takes its line away.
const LATER: &[&str] = &["html-constants"];

/// The grammars that are words of texts whose words may not be here (spec 003 FR14). `cargo xtask words` finds another one.
const QUOTES: &[&str] = &["uts35-productions"];

/// The texts that say in style sheets what a page looks like without one of its own, and the section that has them: a table gets a row for each, with its unit and its text.
const STYLE_SHEETS: &[(&str, &str)] = &[("html", "rendering"), ("svg2", "UAStyleSheet")];

/// What a page says in tables, as far as it is read. The tables of a fixed form have the name of their text in front, `svg2-properties`: several texts have them, and all of these can be
/// parts of one program.
pub fn forms(web: &Web, page: &Standard) -> Result<Forms> {
    let book = &web.book;
    let mut out = page.forms().clone();
    out.name_after(&web.name);
    LATER.iter().for_each(|name| out.leave(name));
    QUOTES.iter().for_each(|name| out.leave(name));
    // Those with all their columns have values in their cells (`values`).
    let asked: Vec<_> = book.tables.iter().filter(|asked| !asked.is_whole()).collect();
    let sheets = STYLE_SHEETS.iter().find(|(text, _)| *text == web.name).map(|(_, under)| *under);
    if asked.is_empty() && sheets.is_none() {
        return Ok(out);
    }
    // The name of a table is that of its unit: the third under a heading. A block of a grammar is one, too: its productions with their definitions.
    let mut counts: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    let mut found: BTreeMap<String, (OtherKind, BTreeSet<usize>)> = BTreeMap::new();
    for other in page.said() {
        let kind = match other.kind {
            OtherKind::Table => "table",
            OtherKind::Production => "production",
            OtherKind::Css | OtherKind::Code if sheets.is_some() => "data",
            _ => continue,
        };
        let n = counts.entry((&other.heading, kind)).or_default();
        *n += 1;
        let unit = format!("{}/{kind}-{n}", other.heading);
        // SVG 2 has one as a block of code without a language, which begins as a style sheet does.
        let is_a_sheet = other.kind == OtherKind::Css
            || other.kind == OtherKind::Code
                && other.text.to_string().trim_start().starts_with("@namespace url(");
        if is_a_sheet
            && sheets
                .is_some_and(|under| other.heading == under || other.under.iter().any(|one| one == under))
        {
            out.add_style_sheet(page, &format!("{}-style-sheets", web.name), &unit, &pieces_of(&other.text))
                .map_err(anyhow::Error::msg)?;
        }
        found.insert(unit, (other.kind, pieces_of(&other.text)));
    }
    for asked in asked {
        let (kind, pieces) =
            found.get(&asked.id).with_context(|| format!("the text has no table `{}`", asked.id))?;
        let read = match kind {
            OtherKind::Production => out.add_grammar(page, &asked.id, pieces),
            _ => out.add_table(page, &asked.id, pieces, &asked.columns),
        };
        read.map_err(anyhow::Error::msg)?;
    }
    Ok(out)
}

/// The pieces of a page that some words are made of.
fn pieces_of(words: &Text) -> BTreeSet<usize> {
    words.runs().iter().flat_map(|run| run.of.from.iter().copied()).collect()
}

fn string(text: &str) -> Term {
    // What stands between quotes in the notation has a `\\` in front of a quote and of itself.
    Term::node("string", vec![Term::word(text.replace('\\', "\\\\").replace('"', "\\\""))])
}

fn cell(cell: &Cell) -> Term {
    match cell {
        Cell::Words(words) => string(words),
        Cell::List(all) => Term::node("list", vec![Term::List(all.iter().map(self::cell).collect())]),
        Cell::Nothing => Term::node("enum", vec![Term::word("empty")]),
    }
}

/// The entries of all tables that a text has.
fn entries(forms: &Forms) -> Vec<Entry> {
    let row = |cells: &Vec<Cell>| Term::Node("row", cells.iter().map(cell).collect());
    let entry = |(name, table): (&String, &Table)| {
        let own = file::Table {
            id: name.clone(),
            columns: table.columns.clone(),
            rows: table.rows.iter().map(row).collect(),
        };
        Entry {
            source: Source::Data,
            clause: Clause { id: name.clone(), of: None, items: vec![Item::Table(own)] },
            words: WORDS.to_string(),
            ignores: vec![],
            why: String::new(),
            chosen: String::new(),
        }
    };
    forms.tables.iter().map(entry).collect()
}

/// The file with them. It is empty when there are none, and then it has to go.
pub fn file(web: &Web, forms: &Forms) -> (PathBuf, String) {
    let entries = entries(forms);
    let text = if entries.is_empty() { String::new() } else { format!("{HEAD}\n{}", show(&entries)) };
    (web.data.join(format!("{FILE}.notation")), text)
}

/// What some words of a page are read as when they are in such a table: the rows of their place, with the columns that are made of them.
pub fn read_as(forms: &Forms, words: &Text) -> Option<String> {
    let pieces = pieces_of(words);
    let (place, columns) = forms.places.iter().find_map(|place| Some((place, place.columns_of(&pieces)?)))?;
    let table = &forms.tables[&place.table];
    let mut out = String::new();
    for at in &place.rows {
        out += &format!("a row of the table `{}`\n", place.table);
        for (column, one) in table.columns.iter().zip(&table.rows[*at]) {
            if column == "Name" || columns.contains(&column.as_str()) {
                out += &format!("  {column}: {}\n", print::expr(&cell(one)));
            }
        }
    }
    Some(out)
}
