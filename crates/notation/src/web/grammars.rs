//! The grammars of all texts of CSS in one table, `css-grammars`: what matches `<bg-size>` in a property of one text is said by another one, and a step can look something up only in a table that
//! it names. `web lists` writes it beside CSS Values, which says what a grammar matches, from the tables of each text (`tables.notation`), and `gen --check` compares it.
//!
//! A type is there as `<bg-size>`, and the value of a property as `'width'`. Where several texts say it, the newest one counts, and what a text says under “New values” is added to it.

use units::scope::Scope;

use super::*;

/// The text that the table stands beside.
pub const TEXT: &str = "css-values-4";

/// The file, and the name of the table.
pub const FILE: &str = "grammars";
pub const TABLE: &str = "css-grammars";

/// What an older text says, though a newer one says something else, each with the reason.
const NOT: &[(&str, &str, &str)] = &[
    ("'inline-size'", "svg2", "SVG has it for its own text, and CSS Sizing 3 for all boxes"),
    ("'image-rendering'", "svg2", "SVG 2 says that CSS Images 3 takes its place"),
    ("<position>", "css-values-4", "CSS Values 5 writes the same in parts"),
    ("<paint>", "fill-stroke-3", "no engine paints with pictures, and SVG 2 says what each does"),
];

/// A text, its version, and a definition that it has.
struct Said {
    text: String,
    version: String,
    grammar: String,
    is_new: bool,
}

/// The cells of a row as strings. What is nothing is empty.
fn cells(row: &Term) -> Vec<String> {
    let string = |cell: &Term| match cell {
        Term::Node("string", parts) => parts[0].text().replace("\\\"", "\"").replace("\\\\", "\\"),
        _ => String::new(),
    };
    row.parts().iter().map(string).collect()
}

/// What the tables of a text say, by the name.
fn of_text(web: &Web, scope: &Scope, out: &mut BTreeMap<String, Vec<Said>>) -> Result<()> {
    let path = web.data.join(format!("{}.notation", tables::FILE));
    if scope.is_whole(&web.name) || !path.is_file() {
        return Ok(());
    }
    let version = web.data.file_name().unwrap_or_default().to_string_lossy().to_string();
    for entry in parse(&edition::read(&path)?).with_context(|| format!("in {}", path.display()))? {
        for table in entry.clause.items.iter().filter_map(Item::table) {
            let is_of_properties = table.id.ends_with("-properties");
            if !is_of_properties && !table.id.ends_with("-productions") {
                continue;
            }
            for row in &table.rows {
                let row = cells(row);
                let of = |column: &str| {
                    table
                        .columns
                        .iter()
                        .position(|one| one == column)
                        .map(|i| row[i].clone())
                        .unwrap_or_default()
                };
                let (name, is_new) = (of("Name"), !of("New values").is_empty());
                let grammar = match is_of_properties {
                    true if is_new => of("New values"),
                    true => of("Value"),
                    false => of("Definition"),
                };
                // A descriptor is for its rule, and has the name of no property.
                if grammar.is_empty() || !of("For").is_empty() || grammar.contains(" with modifications") {
                    continue;
                }
                let name = if is_of_properties { format!("'{name}'") } else { name };
                let (text, version) = (web.name.clone(), version.clone());
                out.entry(name).or_default().push(Said { text, version, grammar, is_new });
            }
        }
    }
    Ok(())
}

/// The definition that counts, with the text that says it.
fn the_newest(name: &str, all: &[Said]) -> Option<(String, String)> {
    let is_out = |said: &&Said| !NOT.iter().any(|(of, text, _)| *of == name && *text == said.text);
    let whole =
        all.iter().filter(is_out).filter(|said| !said.is_new).max_by_key(|said| (&said.version, &said.text));
    let more: Vec<&Said> = all.iter().filter(|said| said.is_new).collect();
    let (mut grammar, mut text) = whole.map(|said| (said.grammar.clone(), said.text.clone()))?;
    if !more.is_empty() {
        grammar = format!("[ {grammar} ]");
        for said in more {
            grammar.push_str(&format!(" | [ {} ]", said.grammar));
            if !text.split(", ").any(|known| known == said.text) {
                text.push_str(&format!(", {}", said.text));
            }
        }
    }
    Some((grammar, text))
}

/// The file with the table.
pub fn file(library: &Library) -> Result<(PathBuf, String)> {
    let web = library.webs.iter().find(|web| web.name == TEXT).context("CSS Values is not here")?;
    let scope =
        units::scope::of_a_tree(web.data.ancestors().nth(3).context("its directory is below `spec-data`")?)?;
    let mut all = BTreeMap::new();
    for other in &library.webs {
        of_text(other, &scope, &mut all)?;
    }
    let string =
        |text: &str| Term::node("string", vec![Term::word(text.replace('\\', "\\\\").replace('"', "\\\""))]);
    let rows = all.iter().filter_map(|(name, said)| {
        let (grammar, text) = the_newest(name, said)?;
        Some(Term::Node("row", vec![string(name), string(&grammar), string(&text)]))
    });
    let columns = ["Name", "Definition", "Texts"].map(str::to_string).to_vec();
    let table = file::Table { id: TABLE.to_string(), columns, rows: rows.collect() };
    let entry = Entry {
        source: Source::Data,
        clause: Clause { id: TABLE.to_string(), of: None, items: vec![Item::Table(table)] },
        words: "what matches each type and each property, by the newest text that says it".to_string(),
        ignores: vec![],
        why: String::new(),
        chosen: String::new(),
    };
    let head = "# The grammars of all texts of CSS (`crates/notation/src/web/grammars.rs`). `notation web lists` writes them from the tables of these texts, and `gen --check` compares them.\n";
    Ok((web.data.join(format!("{FILE}.notation")), format!("{head}\n{}", show(&[entry]))))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn said(text: &str, version: &str, grammar: &str, is_new: bool) -> Said {
        Said { text: text.into(), version: version.into(), grammar: grammar.into(), is_new }
    }

    /// spec 022 FR1: of several texts the newest one says what matches, what a text says under “New values” is added to that, and a text that is left out never counts.
    #[test]
    fn the_newest_text_says_what_matches() {
        let hats = [
            said("hats-1", "20200101", "wide", false),
            said("hats-2", "20240101", "wide | tall", false),
            said("bows", "20190101", "knotted | flat", true),
            said("bows", "20190101", "loose", true),
        ];
        let whole =
            ("[ wide | tall ] | [ knotted | flat ] | [ loose ]".to_string(), "hats-2, bows".to_string());
        assert_eq!(the_newest("'hat'", &hats), Some(whole));
        assert_eq!(the_newest("'hat'", &hats[..1]), Some(("wide".to_string(), "hats-1".to_string())));
        assert_eq!(the_newest("'hat'", &hats[2..]), None);
        let (name, text, _) = NOT[0];
        assert_eq!(the_newest(name, &[said(text, "20300101", "a", false)]), None);
    }

    /// spec 022 FR1: a row has its cells by their columns, and what is no string is empty.
    #[test]
    fn a_row_is_read_by_its_columns() {
        let table = "data hats: what the text says of each in its table\n\n  table hats-properties (\"Name\", \"For\", \"Value\")\n    \"hat\" => ~empty~ => \"wide \\\"x\\\"\"\n";
        let entries = parse(table).expect("it reads");
        let rows = &entries[0].clause.items[0].table().expect("a table").rows;
        assert_eq!(cells(&rows[0]), ["hat", "", "wide \"x\""]);
    }
}
