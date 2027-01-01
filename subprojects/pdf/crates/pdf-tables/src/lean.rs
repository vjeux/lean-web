//! The tables of entries as Lean: terms of `Pdf.Table`, one definition for each entry and one for each table.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, ensure};

use crate::entries::{Entry, Reference, below, said, terms};
use crate::rows::{Form, Row, Term};
use crate::text::Table;

/// What the tables are called, by their numbers.
const NAMES: &str = include_str!("names.txt");

/// The modules, by the clause that their tables are in.
const MODULES: [(&str, &str); 9] = [
    ("7", "Syntax"),
    ("8", "Graphics"),
    ("9", "Text"),
    ("10", "Rendering"),
    ("11", "Transparency"),
    ("12", "Interactive"),
    ("13", "Multimedia"),
    ("14", "Interchange"),
    ("F", "Linearized"),
];

/// So long is a line at most.
const WIDTH: usize = 140;

/// The names of the tables of entries, by their numbers.
pub fn names() -> Result<BTreeMap<&'static str, &'static str>> {
    let lines = NAMES.lines().filter(|line| !line.is_empty() && !line.starts_with('#'));
    let all: Vec<_> = lines
        .map(|line| line.split_once(' ').with_context(|| format!("names.txt: `{line}`")))
        .collect::<Result<_>>()?;
    let names: BTreeMap<_, _> = all.iter().copied().collect();
    let different: BTreeSet<_> = names.values().collect();
    ensure!(
        names.len() == all.len() && different.len() == all.len(),
        "names.txt has a number or a name twice"
    );
    Ok(names)
}

/// The modules with their names.
pub fn modules(tables: &[(&Table, Vec<Entry>)]) -> Result<Vec<(String, String)>> {
    let names = names()?;
    let mut modules = Vec::new();
    let mut all: Vec<&str> = Vec::new();
    for (clause, module) in MODULES {
        let mut out = String::from("import Pdf.Table\n\nnamespace Pdf.Gen\n");
        let mut is_there = false;
        for (table, entries) in
            tables.iter().filter(|(table, _)| table.clause.split('.').next() == Some(clause))
        {
            let name = names
                .get(table.number.as_str())
                .with_context(|| format!("the table {} has no name", table.number))?;
            self::table(name, table, entries, &mut out)?;
            all.push(name);
            is_there = true;
        }
        ensure!(is_there, "clause {clause} has no tables of entries");
        out.push_str("\nend Pdf.Gen\n");
        modules.push((format!("{module}.lean"), out));
    }
    ensure!(all.len() == tables.len(), "a table is in no module");
    let imports: String = MODULES.iter().map(|(_, module)| format!("import Pdf.Gen.{module}\n")).collect();
    let mut index = format!("{imports}\nnamespace Pdf.Gen\n\n/-- Every table of entries. -/\n");
    index.push_str("def tables : List Table := ");
    list(&all.iter().map(|name| (*name).to_string()).collect::<Vec<_>>(), 2, &mut index);
    index.push_str("\n\nend Pdf.Gen\n");
    modules.push(("Tables.lean".to_string(), index));
    Ok(modules)
}

/// The modules of the other tables, each with a list for every one: the rows as terms.
pub fn lists(tables: &[(Form, Vec<Row>)]) -> Vec<(String, String)> {
    let mut modules: Vec<(String, String)> = Vec::new();
    for (form, rows) in tables {
        let path = format!("Data/{}.lean", form.module);
        if modules.last().is_none_or(|(own, _)| *own != path) {
            modules.push((path, "import Pdf.Data\n\nnamespace Pdf.Gen\n".to_string()));
        }
        if let Some((_, out)) = modules.last_mut() {
            let kind = form.row.unwrap_or_default();
            let _ = write!(out, "\n/-- Table {}. -/\ndef {} : List {kind} := [", form.number, form.name);
            for (i, row) in rows.iter().enumerate() {
                out.push_str(if i > 0 { ",\n  " } else { "\n  " });
                self::row(row, out);
            }
            out.push_str("]\n");
        }
    }
    modules.iter_mut().for_each(|(_, out)| out.push_str("\nend Pdf.Gen\n"));
    modules
}

/// A row on one line, or with a line for each of its fields.
fn row(row: &Row, out: &mut String) {
    let fields = row.terms();
    let short = |(name, term): &(String, Term)| match term {
        Term::One(term) => format!("{name} := {term}"),
        Term::List(items) => format!("{name} := [{}]", items.join(", ")),
    };
    let line = format!("{{ {} }}", fields.iter().map(short).collect::<Vec<_>>().join(", "));
    if line.chars().count() + 4 <= WIDTH {
        out.push_str(&line);
        return;
    }
    for (i, (name, term)) in fields.iter().enumerate() {
        out.push_str(if i > 0 { ",\n    " } else { "{ " });
        let _ = write!(out, "{name} := ");
        match term {
            Term::One(term) => pieces(term, 6, out),
            Term::List(items) => list(items, 6, out),
        }
    }
    out.push_str(" }");
}

/// A term on one line, or on as many as it needs. It goes on in the next one where it has a space outside of a string.
fn pieces(term: &str, indent: usize, out: &mut String) {
    let from = out.rfind('\n').map_or(0, |at| at + 1);
    let mut column = out[from..].chars().count();
    let mut is_string = false;
    let mut piece = String::new();
    let mut found = Vec::new();
    for c in term.chars() {
        is_string ^= c == '"' && !piece.ends_with('\\');
        if c == ' ' && !is_string { found.push(std::mem::take(&mut piece)) } else { piece.push(c) }
    }
    found.push(piece);
    for (i, piece) in found.iter().enumerate() {
        let width = piece.chars().count();
        // A comma can come behind the last one.
        if i > 0 && column + width + 2 > WIDTH {
            let _ = write!(out, "\n{}", " ".repeat(indent));
            column = indent;
        } else if i > 0 {
            out.push(' ');
            column += 1;
        }
        out.push_str(piece);
        column += width;
    }
}

fn table(name: &str, table: &Table, entries: &[Entry], out: &mut String) -> Result<()> {
    let mut own: Vec<String> = Vec::new();
    for entry in entries {
        let identifier = format!("{name}.{}", identifier(&entry.key));
        ensure!(!own.contains(&identifier), "the table {} has {identifier} twice", table.number);
        write!(
            out,
            "\n/-- Table {}. -/\ndef {identifier} : Entry where\n  key := {}\n",
            table.number, entry.key
        )?;
        field("kinds", &terms(&entry.kinds), out);
        field("needs", &entry.needs, out);
        field("values", &entry.values, out);
        if entry.is_closed {
            out.push_str("  isClosed := true\n");
        }
        if let Some(items) = &entry.items {
            writeln!(out, "  items := some {items}")?;
        }
        if let Some(default) = &entry.default {
            writeln!(out, "  default := some ({default})")?;
        }
        field("refers", &entry.refers.iter().map(Reference::term).collect::<Vec<_>>(), out);
        field("prose", &entry.prose.iter().map(|sentence| said(sentence)).collect::<Vec<_>>(), out);
        own.push(identifier);
    }
    write!(out, "\n/-- Table {}. -/\ndef {name} : Table where\n", table.number)?;
    write!(out, "  number := \"{}\"\n  clause := \"{}\"\n", table.number, table.clause)?;
    field("entries", &own, out);
    field("prose", &below(table).iter().map(|sentence| said(sentence)).collect::<Vec<_>>(), out);
    Ok(())
}

/// An entry as a term in one line, for whoever holds it to its row: without the numbers of its sentences.
pub fn in_a_line(entry: &Entry) -> String {
    let some = |name: &str, term: &Option<String>| term.as_ref().map(|term| format!("{name} {term}"));
    let list =
        |name: &str, items: &[String]| (!items.is_empty()).then(|| format!("{name} [{}]", items.join(", ")));
    let refers: Vec<String> = entry.refers.iter().map(Reference::term).collect();
    let parts = [
        Some(entry.key.clone()),
        Some(terms(&entry.kinds).join(" or ")),
        (!entry.needs.is_empty()).then(|| entry.needs.join(", ")),
        list(if entry.is_closed { "only" } else { "values" }, &entry.values),
        some("elements", &entry.items),
        some("without it", &entry.default),
        list("refers", &refers),
    ];
    parts.into_iter().flatten().collect::<Vec<_>>().join("; ")
}

/// The name that a key has in Lean, which is the key where it is one of Lean's names.
fn identifier(key: &str) -> String {
    let name = key.split_once('"').and_then(|(_, rest)| rest.split_once('"')).map(|(name, _)| name);
    let Some(name) = name else { return key.rsplit('.').next().unwrap_or_default().to_string() };
    let begins = name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
    let is_plain = begins && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
    if is_plain { name.to_string() } else { format!("«{name}»") }
}

/// A field with a list, where it is not empty.
fn field(name: &str, items: &[String], out: &mut String) {
    if !items.is_empty() {
        let _ = write!(out, "  {name} := ");
        list(items, 4, out);
        out.push('\n');
    }
}

/// A list on one line, or on as many as it needs.
fn list(items: &[String], indent: usize, out: &mut String) {
    let from = out.rfind('\n').map_or(0, |at| at + 1);
    let mut column = out[from..].chars().count() + 1;
    out.push('[');
    for (i, item) in items.iter().enumerate() {
        let is_last = i + 1 == items.len();
        let width = item.chars().count() + 1;
        if i > 0 {
            if column + 1 + width > WIDTH {
                let _ = write!(out, "\n{}", " ".repeat(indent));
                column = indent;
            } else {
                out.push(' ');
                column += 1;
            }
        }
        out.push_str(item);
        if !is_last {
            out.push(',');
        }
        column += width;
    }
    out.push(']');
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR3: an entry is a definition with only what it has, a table has them all, and a key that is no name of Lean gets its marks.
    #[test]
    fn a_table_is_lean() {
        let entry = |key: &str, needs: &[&str], prose: usize| Entry {
            key: key.to_string(),
            kinds: ".name, .array".to_string(),
            needs: needs.iter().map(|need| (*need).to_string()).collect(),
            prose: vec![Vec::new(); prose],
            ..Entry::default()
        };
        let own = Table { number: "9".to_string(), clause: "7.1".to_string(), ..Table::default() };
        let entries = [
            entry(".name \"Ab\"", &[".optional"], 0),
            entry(".name \"3D\"", &[], 1),
            entry(".every .others", &[], 0),
        ];
        let mut out = String::new();
        table("Small", &own, &entries, &mut out).unwrap();
        let expected = "
/-- Table 9. -/
def Small.Ab : Entry where
  key := .name \"Ab\"
  kinds := [.name, .array]
  needs := [.optional]

/-- Table 9. -/
def Small.«3D» : Entry where
  key := .name \"3D\"
  kinds := [.name, .array]
  prose := [0xcbf29ce4]

/-- Table 9. -/
def Small.others : Entry where
  key := .every .others
  kinds := [.name, .array]

/-- Table 9. -/
def Small : Table where
  number := \"9\"
  clause := \"7.1\"
  entries := [Small.Ab, Small.«3D», Small.others]
";
        assert_eq!(out, expected);
        assert!(table("Small", &own, &[entries[0].clone(), entries[0].clone()], &mut String::new()).is_err());
    }

    /// spec 070 FR3: a list that is longer than a line goes on in the next one.
    #[test]
    fn long_lists_have_several_lines() {
        let items: Vec<String> = (0..40).map(|i| format!(".item{i}")).collect();
        let mut out = String::from("x := ");
        list(&items, 4, &mut out);
        assert!(out.lines().count() == 3 && out.lines().all(|line| line.chars().count() <= WIDTH), "{out}");
        assert_eq!(out.replace("\n    ", " "), format!("x := [{}]", items.join(", ")));
        // And so does a term, but not inside of a string.
        let term = format!("(.of \"a b\" {})", ["(.two .x \"c d\")"; 30].join(" "));
        let mut out = String::from("x := ");
        pieces(&term, 4, &mut out);
        assert!(out.lines().count() == 4 && out.lines().all(|line| line.chars().count() < WIDTH), "{out}");
        assert!(!out.contains("a\n") && !out.contains("c\n"), "{out}");
        assert_eq!(out.replace("\n    ", " "), format!("x := {term}"));
    }

    /// spec 070 FR3: a table of another form is a list, whose rows stand on one line each where they fit.
    #[test]
    fn a_list_is_lean() {
        let row = |name: &str, prose: usize| {
            let mut row = Row::default();
            row.fields.push(("name".to_string(), Term::One(format!("\"{name}\""))));
            row.prose = vec![Vec::new(); prose];
            row
        };
        let forms = crate::rows::forms().unwrap().into_iter().filter(|form| form.module == "Structure");
        let tables: Vec<(Form, Vec<Row>)> =
            forms.take(1).map(|form| (form, vec![row("A", 1), row("B", 20)])).collect();
        let [(path, module)] = lists(&tables).try_into().unwrap();
        assert_eq!(path, "Data/Structure.lean");
        let numbers = ["0xcbf29ce4"; 10].join(", ");
        let expected = format!(
            "import Pdf.Data

namespace Pdf.Gen

/-- Table 346. -/
def procedureSets : List Named := [
  {{ name := \"A\", prose := [0xcbf29ce4] }},
  {{ name := \"B\",
    prose := [{numbers},
      {numbers}] }}]

end Pdf.Gen
"
        );
        assert_eq!(module, expected);
    }
}
