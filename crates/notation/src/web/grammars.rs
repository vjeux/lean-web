//! The grammars of all texts of CSS in one table, `css-grammars`: what matches `<bg-size>` in a property of one text is said by another one, and a step can look something up only in a table that
//! it names. `web lists` writes it beside CSS Values, which says what a grammar matches, from the tables of each text (`tables.notation`), and `gen --check` compares it.
//!
//! A type is there as `<bg-size>`, and the value of a property as `'width'`. Where several texts say it, the newest one counts, and what a text says under “New values” is added to it.
//!
//! `css-properties` has the other cells of the properties, beside CSS Cascade: for each the newest text that fills them in, and not one that only says that other properties do.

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
    ("'text-decoration'", "css2", "CSS Text Decoration 3 has made a shorthand of it"),
    ("'property-name'", "css2", "it shows what the definition of a property looks like"),
    ("'text-overflow'", "css-overflow-3", "CSS Overflow 4 has strings, as all three engines have them"),
];

/// What matches where all engines read a grammar otherwise than its text, each with its page in `docs/spec-issues/`.
const INSTEAD: &[(&str, &str, &str)] = &[
    (
        "<single-animation>",
        "<'animation-duration'> || <easing-function> || <'animation-delay'> || <single-animation-iteration-count> || <single-animation-direction> || <single-animation-fill-mode> || <single-animation-play-state> || [ none | <keyframes-name> ]",
        "shorthands-as-engines-read-them",
    ),
    (
        "<single-transition>",
        "<'transition-duration'> || <easing-function> || <'transition-delay'> || <transition-behavior-value> || [ none | <single-transition-property> ]",
        "shorthands-as-engines-read-them",
    ),
    // “Negative values are invalid” (CSS Sizing 3, 3.2), and the two that take no `none` (CSS Transitions 1, 2.1; CSS Animations 1, 3).
    (
        "<box-size>",
        "<length-percentage [0,∞]> | stretch | contain | min-content | max-content | fit-content | fit-content() | calc-size()",
        "grammars-with-their-sentences",
    ),
    ("<single-transition-property>", "all | <custom-ident-but-none>", "grammars-with-their-sentences"),
    ("<keyframes-name>", "<custom-ident-but-none> | <string>", "grammars-with-their-sentences"),
    // “Two <length-percentage> values are invalid” in a circle, and an ellipse has two (CSS Shapes 1, 3.1).
    (
        "<circle()>",
        "circle( <radial-extent-or-length>? [ at <position> ]? )",
        "grammars-with-their-sentences",
    ),
    (
        "<ellipse()>",
        "ellipse( [ <radial-extent-or-length>{2} ]? [ at <position> ]? )",
        "grammars-with-their-sentences",
    ),
    // “User agents must support separation with commas, but may also support separation without commas (but not a combination)” (CSS Masking 1, appendix A), and all do. In a shape `rect()` has percentages.
    (
        "'clip'",
        "rect( [ <length> | auto ] , [ <length> | auto ] , [ <length> | auto ] , [ <length> | auto ] ) | rect( [ <length> | auto ]{4} ) | auto",
        "grammars-with-their-sentences",
    ),
    // What stands in front of the solidus and what behind it, each as one value.
    ("'border-radius'", "<radii> [ / <radii> ]?", "grammars-with-their-sentences"),
    // “The order”, which `||` loses (SVG 2, 13.8).
    (
        "'paint-order'",
        "normal | fill [ stroke [ markers ]? | markers [ stroke ]? ]? | stroke [ fill [ markers ]? | markers [ fill ]? ]? | markers [ fill [ stroke ]? | stroke [ fill ]? ]?",
        "grammars-with-their-sentences",
    ),
    // “A negative value for r is invalid” (SVG 2, 7.3), and the same of the others (7.4, 7.5, 13.5.3, 13.5.5, 13.5.6).
    ("'r'", "<length-percentage [0,∞]>", "grammars-with-their-sentences"),
    ("'rx'", "<length-percentage [0,∞]> | auto", "grammars-with-their-sentences"),
    ("'ry'", "<length-percentage [0,∞]> | auto", "grammars-with-their-sentences"),
    ("'stroke-width'", "<length-percentage [0,∞]> | <number [0,∞]>", "grammars-with-their-sentences"),
    ("'stroke-miterlimit'", "<number [0,∞]>", "grammars-with-their-sentences"),
    ("<dasharray>", "[ [ <length-percentage [0,∞]> | <number [0,∞]> ]+ ]#", "grammars-with-their-sentences"),
    // “SVG1.1 defines some additional values: lr, lr-tb, rl, rl-tb, tb, and tb-rl”, for which there is a table of what they compute to (CSS Writing Modes 4, 3.2.1); “a user agent must accept them as valid values” (CSS Images 3, 5.2).
    (
        "'writing-mode'",
        "horizontal-tb | vertical-rl | vertical-lr | sideways-rl | sideways-lr | lr | lr-tb | rl | rl-tb | tb | tb-rl",
        "grammars-with-their-sentences",
    ),
    (
        "'image-rendering'",
        "auto | smooth | high-quality | pixelated | crisp-edges | optimizeSpeed | optimizeQuality",
        "grammars-with-their-sentences",
    ),
    // A comma behind the first place, and a function in the place of a string.
    (
        "<shape()>",
        "shape( <'fill-rule'>? from <position> , <shape-command># )",
        "grammars-as-engines-read-them",
    ),
    ("'d'", "none | path( <string> )", "grammars-as-engines-read-them"),
    ("'scroll-timeline-name'", "[ none | <dashed-ident> ]#", "shorthands-as-engines-read-them"),
    ("'view-timeline-name'", "[ none | <dashed-ident> ]#", "shorthands-as-engines-read-them"),
    ("<font-family-name>", "<string> | <custom-ident> | <ident> <ident>+", "shorthands-as-engines-read-them"),
    (
        "'view-timeline'",
        "[ <'view-timeline-name'> [ <'view-timeline-axis'> || <'view-timeline-inset'> ]? ]#",
        "shorthands-as-engines-read-them",
    ),
];

/// The text that the table of all properties stands beside, and its name.
const OF_PROPERTIES: &str = "css-cascade-5";
pub const PROPERTIES: &str = "css-properties";

/// The cells that a step looks up.
const CELLS: [&str; 5] = ["Initial", "Inherited", "Computed value", "Percentages", "Animation type"];

/// The last of them: the newest text with one in this column says it, for the newest text of a property can leave it out, as CSS Sizing 4 does for `width`.
const GROUP: &str = "Logical property group";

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
    // SVG 2 writes a property in a grammar with the quotes of its prose: `<‘opacity’>`.
    row.parts().iter().map(string).map(|cell| cell.replace("<‘", "<'").replace("’>", "'>")).collect()
}

/// The entries with the tables of a text, and its version. None of a text that is left out.
fn tables_of(web: &Web, scope: &Scope) -> Result<(Vec<Entry>, String)> {
    let path = web.data.join(format!("{}.notation", tables::FILE));
    let version = web.data.file_name().unwrap_or_default().to_string_lossy().to_string();
    if scope.is_whole(&web.name) || !path.is_file() {
        return Ok((Vec::new(), version));
    }
    let entries = parse(&edition::read(&path)?).with_context(|| format!("in {}", path.display()))?;
    Ok((entries, version))
}

/// What the tables of a text say, by the name.
fn of_text(web: &Web, scope: &Scope, out: &mut BTreeMap<String, Vec<Said>>) -> Result<()> {
    let (entries, version) = tables_of(web, scope)?;
    for entry in entries {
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
                if grammar.is_empty()
                    || !of("For").is_empty()
                    || of("Media") == "aural"
                    || grammar.contains(" with modifications")
                {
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

/// A property as a text has it.
struct Property {
    text: String,
    version: String,
    /// By `CELLS`.
    cells: Vec<String>,
    /// By `GROUP`.
    group: String,
}

/// What the tables of a text say of its properties, by the name.
fn properties_of(web: &Web, scope: &Scope, out: &mut BTreeMap<String, Vec<Property>>) -> Result<()> {
    let (entries, version) = tables_of(web, scope)?;
    for table in entries.iter().flat_map(|entry| &entry.clause.items).filter_map(Item::table) {
        if !table.id.ends_with("-properties") {
            continue;
        }
        for row in &table.rows {
            let row = cells(row);
            let of = |column: &str| {
                table.columns.iter().position(|one| one == column).map(|i| row[i].clone()).unwrap_or_default()
            };
            // CSS 2 has properties for a medium that no engine has.
            if !of("For").is_empty() || of("Initial").is_empty() || of("Media") == "aural" {
                continue;
            }
            let (text, version) = (web.name.clone(), version.clone());
            let cells = CELLS.iter().map(|cell| of(cell)).collect();
            let own = Property { text, version, cells, group: of(GROUP) };
            out.entry(of("Name")).or_default().push(own);
        }
    }
    Ok(())
}

/// Whether a text only says of a cell that other properties have what stands there: “see individual properties”.
fn is_elsewhere(cell: &str) -> bool {
    let cell = cell.to_lowercase();
    cell.contains("individual propert") || cell.starts_with("same as")
}

/// The text whose cells count: the newest one that fills them in, or the newest one.
fn the_newest_property<'a>(name: &str, all: &'a [Property]) -> Option<&'a Property> {
    let property = format!("'{name}'");
    let is_out = |one: &&Property| NOT.iter().any(|(of, text, _)| *of == property && *text == one.text);
    all.iter()
        .filter(|one| !is_out(one))
        .max_by_key(|one| (!is_elsewhere(&one.cells[0]), &one.version, &one.text))
}

/// A string of a table.
fn string(text: &str) -> Term {
    Term::node("string", vec![Term::word(text.replace('\\', "\\\\").replace('"', "\\\""))])
}

/// One of the texts, and what `scope.txt` leaves out of all.
fn beside<'a>(library: &'a Library, name: &str) -> Result<(&'a Web, Scope)> {
    let web =
        library.webs.iter().find(|web| web.name == name).with_context(|| format!("{name} is not here"))?;
    let root = web.data.ancestors().nth(3).context("its directory is below `spec-data`")?;
    Ok((web, units::scope::of_a_tree(root)?))
}

/// The file with what all texts say together that stands beside a text, where there is one.
pub fn beside_a_text(library: &Library, name: &str) -> Result<Option<(PathBuf, String)>> {
    match name {
        TEXT => file(library).map(Some),
        OF_PROPERTIES => file_of_properties(library).map(Some),
        _ => Ok(None),
    }
}

/// The file with the table of all properties.
fn file_of_properties(library: &Library) -> Result<(PathBuf, String)> {
    let (web, scope) = beside(library, OF_PROPERTIES)?;
    let mut all = BTreeMap::new();
    for other in &library.webs {
        properties_of(other, &scope, &mut all)?;
    }
    let rows = all.iter().filter_map(|(name, said)| {
        let one = the_newest_property(name, said)?;
        let group =
            said.iter().filter(|one| !one.group.is_empty()).max_by_key(|one| (&one.version, &one.text));
        let nothing = String::new();
        let group = group.map_or(&nothing, |one| &one.group);
        let cells = [name].into_iter().chain(&one.cells).chain([&one.text, group]);
        Some(Term::Node("row", cells.map(|cell| string(cell)).collect()))
    });
    let columns = ["Name"].iter().chain(&CELLS).chain(&["Text", GROUP]).map(ToString::to_string).collect();
    let table = file::Table { id: PROPERTIES.to_string(), columns, rows: rows.collect() };
    let words = "what each property has in its definition table, by the newest text that fills it in";
    Ok((web.data.join(format!("{PROPERTIES}.notation")), with_its_head(table, words)))
}

/// The file with the table of all grammars.
fn file(library: &Library) -> Result<(PathBuf, String)> {
    let (web, scope) = beside(library, TEXT)?;
    let mut all = BTreeMap::new();
    for other in &library.webs {
        of_text(other, &scope, &mut all)?;
    }
    let rows = all.iter().filter_map(|(name, said)| {
        let (grammar, text) = the_newest(name, said)?;
        let instead = INSTEAD.iter().find(|(of, ..)| of == name);
        let (grammar, text) = match instead {
            Some((_, own, page)) => ((*own).to_string(), format!("{text}, {page}")),
            None => (grammar, text),
        };
        Some(Term::Node("row", vec![string(name), string(&grammar), string(&text)]))
    });
    let columns = ["Name", "Definition", "Texts"].map(str::to_string).to_vec();
    let table = file::Table { id: TABLE.to_string(), columns, rows: rows.collect() };
    let words = "what matches each type and each property, by the newest text that says it";
    Ok((web.data.join(format!("{FILE}.notation")), with_its_head(table, words)))
}

/// A file that has only this table.
fn with_its_head(table: file::Table, words: &str) -> String {
    let entry = Entry {
        source: Source::Data,
        clause: Clause { id: table.id.clone(), of: None, items: vec![Item::Table(table)] },
        words: words.to_string(),
        ignores: vec![],
        why: String::new(),
        chosen: String::new(),
    };
    let head = "# What all texts of CSS say together (`crates/notation/src/web/grammars.rs`). `notation web lists` writes them from the tables of these texts, and `gen --check` compares them.\n";
    format!("{head}\n{}", show(&[entry]))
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
