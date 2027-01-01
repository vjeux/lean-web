//! The FLS by its statements (spec 073 FR2): what each says under its rubric, its productions, tables and examples, and which others it refers to.
//!
//! A statement has a name, `fls_pwut2jbmk66k`, and is a unit by the page and that: `expressions.fls_pwut2jbmk66k`. What has none, syntax and examples, is
//! called by the name of its section and the rubric, and the entries of the glossary and the changes of a release by their titles.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::notation::Production;
use crate::rst::{self, Block, Body, Inline};
use crate::syntax::{self, Syntax};
use crate::text::{self, Example, Is, Part, Text, Unit, files, loaded, slug};

/// The name of the text in `external.toml`.
pub const NAME: &str = "fls";

const PAGES: &str = "src/";

/// The rubrics that the FLS gives its statements, in the order of its chapter on the structure of chapters. Two stand in it once each and are not in that list.
pub const RUBRICS: [&str; 8] = [
    "Syntax",
    "Legality Rules",
    "Dynamic Semantics",
    "Runtime Semantics",
    "Undefined Behavior",
    "Implementation Requirements",
    "Implementation Permissions",
    "Examples",
];

/// What a name of a role can mean, and the unit that it stands in.
#[derive(Default)]
struct Names {
    /// The statements, by their own names.
    statements: BTreeMap<String, String>,
    /// The terms and the names of code that a statement defines, in small letters. The glossary has all of them once more.
    terms: BTreeMap<(Kind, String), String>,
    productions: BTreeMap<String, String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Term,
    Code,
}

const GLOSSARY: &str = "glossary";

/// The page of what has changed, which names statements that are gone.
const CHANGES: &str = "changelog";

/// The names that the text writes in a way in which nothing has them, each with what it means, where there is that (`docs/spec-issues/rust-slips.md`).
const SLIPS: [(&str, &str, Option<&str>); 8] = [
    ("s", "BitXOrExpression", Some("BitXorExpression")),
    ("t", "associated type alias", Some("associated type")),
    ("t", "auto-dereferencing", None),
    ("t", "dynamically-sized type", Some("dynamically sized type")),
    ("t", "floating point type", Some("floating-point type")),
    ("t", "if-let expression", Some("if let expression")),
    ("t", "inline assembly arguments", Some("inline assembly argument")),
    ("t", "main function", None),
];

pub fn read(directory: &Path) -> Result<Text> {
    of(&loaded(directory, files(directory, PAGES, ".rst")?)?)
}

/// The text whose files have these paths and words.
pub fn of(files: &[(String, String)]) -> Result<Text> {
    let mut text =
        Text { name: NAME, files: files.iter().map(|(file, _)| file.clone()).collect(), ..Text::default() };
    let mut names = Names::default();
    for (file, words) in files {
        let page = file.trim_start_matches("src/").trim_end_matches(".rst");
        let mut reader = Reader {
            page,
            file,
            names: &mut names,
            units: vec![],
            productions: vec![],
            in_words: vec![],
            section: page.to_string(),
            rubric: None,
            label: None,
            titles: vec![],
        };
        reader.begin(page.to_string(), false);
        let blocks = rst::page(words).with_context(|| file.clone())?;
        reader.blocks(&blocks, "").with_context(|| file.clone())?;
        reader.units.retain(|unit| !unit.parts.is_empty());
        let Reader { units, productions, in_words, .. } = reader;
        text.units.extend(units);
        text.productions.extend(productions);
        text.in_words.extend(in_words);
    }
    text.check()?;
    names.resolve(&mut text)?;
    Ok(text)
}

impl Names {
    /// Put the units in the place of what a part refers to. Everything that it refers to has to be there.
    fn resolve(&self, text: &mut Text) -> Result<()> {
        let mut wrong = Vec::new();
        for unit in &mut text.units {
            for part in &mut unit.parts {
                let mut uses = Vec::new();
                for own in &part.uses {
                    let (role, name) = own.split_once(' ').context("a role and a name")?;
                    let name = match SLIPS.iter().find(|(of, slip, _)| *of == role && *slip == name) {
                        Some((_, _, Some(meant))) => meant,
                        Some((_, _, None)) => continue,
                        None => name,
                    };
                    let low = name.to_lowercase();
                    let found = match role {
                        "t" => self.terms.get(&(Kind::Term, low)),
                        "c" => match self.terms.get(&(Kind::Code, low)) {
                            // Names of the library that stand in no glossary: `usize`.
                            None => continue,
                            found => found,
                        },
                        "s" => self.productions.get(name),
                        "p" => self.statements.get(name),
                        _ => bail!("nobody knows what `{own}` refers to"),
                    };
                    match found {
                        Some(found) => uses.push(found.clone()),
                        None if unit.file.ends_with(&format!("{CHANGES}.rst")) => {}
                        None => wrong.push(format!("{}: {own}", unit.name)),
                    }
                }
                uses.sort_unstable();
                uses.dedup();
                part.uses = uses;
            }
        }
        wrong.sort_unstable();
        wrong.dedup();
        ensure!(wrong.is_empty(), "{} names that lead nowhere:\n{}", wrong.len(), wrong.join("\n"));
        Ok(())
    }
}

struct Reader<'a> {
    page: &'a str,
    file: &'a str,
    names: &'a mut Names,
    units: Vec<Unit>,
    productions: Vec<(String, Production, String)>,
    in_words: Vec<(String, String, String)>,
    /// What the units of the section are called that have no name of their own.
    section: String,
    rubric: Option<String>,
    /// The name in front of a title.
    label: Option<String>,
    titles: Vec<(char, String)>,
}

impl Reader<'_> {
    fn begin(&mut self, name: String, is_named: bool) {
        let under = self.titles.iter().map(|(_, title)| title.clone()).collect();
        let (file, rubric) = (self.file.to_string(), self.rubric.clone());
        self.units.push(Unit { name, file, under, rubric, is_named, parts: vec![] });
    }

    /// The unit of the section for what has no name: under a rubric, or right under the title.
    fn of_section(&mut self, what: Option<&str>) {
        let name = match what {
            Some(what) => format!("{}.{}", self.section, slug(what)),
            None => self.section.clone(),
        };
        match self.units.iter().position(|unit| unit.name == name) {
            // It goes on.
            Some(at) => {
                let own = self.units.remove(at);
                self.units.push(own);
            }
            None => self.begin(name, false),
        }
    }

    fn add(&mut self, is: Is, words: String, uses: Vec<String>) {
        if let Some(unit) = self.units.last_mut() {
            unit.parts.push(Part { is, note: None, words, uses });
        }
    }

    /// `mark` is what an item begins with, in front of its first words.
    fn blocks(&mut self, blocks: &[Block], mark: &str) -> Result<()> {
        let is_outside = mark.is_empty();
        for (i, block) in blocks.iter().enumerate() {
            let mark = if i == 0 { mark } else { "" };
            match block {
                Block::Blank | Block::Comment(..) | Block::Target { .. } => {}
                Block::Label(name) => self.label = Some(name.clone()),
                Block::Heading { title, sign, .. } => {
                    let level =
                        self.titles.iter().position(|(own, _)| own == sign).unwrap_or(self.titles.len());
                    self.titles.truncate(level);
                    let title = rst::plain(&rst::inlines(title)?);
                    // The title of the page is that of its first unit.
                    let label = self.label.take();
                    self.section = match label.as_ref() {
                        _ if level == 0 => self.page.to_string(),
                        Some(label) => format!("{}.{label}", self.page),
                        None => format!("{}.{}", self.page, slug(&title)),
                    };
                    if let Some(label) = label {
                        self.names.statements.insert(label, self.section.clone());
                    }
                    self.titles.push((*sign, title));
                    self.rubric = None;
                    self.of_section(None);
                }
                Block::Words(words) => {
                    if let Some(name) = &words.name {
                        let unit = format!("{}.{name}", self.page);
                        ensure!(
                            self.names.statements.insert(name.clone(), unit.clone()).is_none(),
                            "{name} is there twice"
                        );
                        self.begin(unit, true);
                    } else if is_outside && self.units.last().is_some_and(|last| last.is_named) {
                        // Words without a name go on with the statement before them only inside of an item.
                        let rubric = self.rubric.clone();
                        self.of_section(rubric.as_deref());
                    }
                    let (shown, uses) = self.words(&words.text())?;
                    if !shown.is_empty() {
                        let mark = if mark.is_empty() { String::new() } else { text::of_mark(mark) };
                        self.add(Is::Prose, mark + &shown, uses);
                    }
                }
                Block::Item { mark, inside, .. } => self.blocks(inside, mark)?,
                Block::Right(_, inside) => self.blocks(inside, "")?,
                Block::Literal(_, lines) => self.add(Is::Shown("text".to_string()), lines.join("\n"), vec![]),
                Block::Directive { name, says, body, .. } => self.directive(name, says.trim(), body)?,
            }
        }
        Ok(())
    }

    fn directive(&mut self, name: &str, says: &str, body: &Body) -> Result<()> {
        match (name, body) {
            ("rubric", Body::Nothing) => {
                ensure!(RUBRICS.contains(&says), "the rubric `{says}` is not known");
                self.rubric = Some(says.to_string());
            }
            ("syntax", Body::Lines(lines)) => {
                let rubric = self.rubric.clone();
                self.syntax(&lines.join("\n"), rubric.as_deref())?;
            }
            ("code-block", Body::Lines(lines)) => {
                if self.rubric.as_deref() == Some("Examples")
                    && self.units.last().is_some_and(|last| last.is_named)
                {
                    self.of_section(Some("Examples"));
                }
                let is = match says {
                    "rust" => Is::Example(Example::default()),
                    _ => Is::Shown(says.to_string()),
                };
                self.add(is, lines.join("\n"), vec![]);
            }
            ("list-table", Body::Blocks(rows)) => self.table(rows)?,
            ("caution", Body::Blocks(inside)) => self.blocks(inside, "")?,
            // What the pages are made with, and lists that are made of them.
            ("appendices" | "toctree", Body::Lines(_)) => {}
            (
                "default-domain" | "informational-page" | "informational-section" | "items-with-rubric",
                Body::Nothing,
            ) => {}
            _ => bail!("the directive `{name}` has something else inside"),
        }
        Ok(())
    }

    fn syntax(&mut self, text: &str, rubric: Option<&str>) -> Result<()> {
        match syntax::read(text)? {
            Syntax::Productions(all) => {
                self.of_section(Some(rubric.unwrap_or("Syntax")));
                let unit = self.units.last().map(|unit| unit.name.clone()).unwrap_or_default();
                for production in all {
                    self.names.productions.insert(production.name.clone(), unit.clone());
                    let uses = production.names().into_iter().map(|name| format!("s {name}")).collect();
                    let words = syntax::print(&Syntax::Productions(vec![production.clone()]))
                        .trim_start()
                        .to_string();
                    self.add(Is::Production(production.name.clone()), words, uses);
                    self.productions.push((self.page.to_string(), production, unit.clone()));
                }
            }
            // The signs that the statement in front of them is about.
            Syntax::Shown(_) => self.add(Is::Signs, text.to_string(), vec![]),
            Syntax::Code => self.add(Is::Shown("rust".to_string()), text.to_string(), vec![]),
        }
        Ok(())
    }

    /// A table is items of items: a row is a statement, whose name stands in its first cell.
    fn table(&mut self, rows: &[Block]) -> Result<()> {
        for row in rows {
            let cells = match row {
                Block::Blank => continue,
                Block::Right(_, rows) => {
                    self.table(rows)?;
                    continue;
                }
                Block::Item { inside, .. } => inside,
                _ => bail!("a table with something else than rows"),
            };
            let (mut shown, mut uses, mut name) = (Vec::new(), Vec::new(), None);
            for cell in cells {
                let Block::Item { inside, .. } = cell else { bail!("a row with something else than cells") };
                let mut words = Vec::new();
                for block in inside {
                    match block {
                        Block::Blank => {}
                        Block::Words(own) => {
                            name = name.or_else(|| own.name.clone());
                            let (text, more) = self.words(&own.text())?;
                            words.push(text);
                            uses.extend(more);
                        }
                        Block::Item { mark, inside, .. } => {
                            for block in inside {
                                let Block::Words(own) = block else {
                                    bail!("a cell with something else than words")
                                };
                                let (text, more) = self.words(&own.text())?;
                                words.push(text::of_mark(mark) + &text);
                                uses.extend(more);
                            }
                        }
                        _ => bail!("a cell with something else than words"),
                    }
                }
                shown.push(words.join(" "));
            }
            if let Some(name) = name {
                let unit = format!("{}.{name}", self.page);
                ensure!(
                    self.names.statements.insert(name.clone(), unit.clone()).is_none(),
                    "{name} is there twice"
                );
                self.begin(unit, true);
                // The first cell has only the name.
                if shown.first().is_some_and(String::is_empty) {
                    shown.remove(0);
                }
            }
            self.add(Is::Table, shown.join(" | "), uses);
        }
        Ok(())
    }

    /// What somebody reads, and what it refers to, each as its role and the name. What it defines is written down.
    fn words(&mut self, text: &str) -> Result<(String, Vec<String>)> {
        let found = rst::inlines(text)?;
        let mut uses = Vec::new();
        let unit = self.units.last().map(|unit| unit.name.clone()).unwrap_or_default();
        for own in &found {
            let Inline::Role(role, name) = own else { continue };
            let name = rst::meant(name);
            let defines = match role.as_str() {
                "dt" => Some(Kind::Term),
                "dc" => Some(Kind::Code),
                "ds" => {
                    self.names.productions.insert(name.clone(), unit.clone());
                    self.in_words.push((name, unit.clone(), on_a_line(&rst::plain(&found))));
                    continue;
                }
                "t" | "c" | "s" | "p" => {
                    uses.push(format!("{role} {name}"));
                    continue;
                }
                _ => continue,
            };
            if let Some(kind) = defines {
                let is_of_glossary = self.page == GLOSSARY;
                let place =
                    self.names.terms.entry((kind, name.to_lowercase())).or_insert_with(|| unit.clone());
                if !is_of_glossary {
                    place.clone_from(&unit);
                }
            }
        }
        Ok((on_a_line(&rst::plain(&found)), uses))
    }
}

/// The production that is meant by a name that nothing has.
pub fn meant_production(name: &str) -> Option<&'static str> {
    SLIPS.iter().find(|(role, slip, _)| *role == "s" && *slip == name).and_then(|(_, _, meant)| *meant)
}

fn on_a_line(words: &str) -> String {
    words.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(words: &str) -> Result<Text> {
        of(&[("src/items.rst".to_string(), words.to_string())])
    }

    const ITEMS: &str = ".. _fls_x:\n\nItems\n=====\n\n.. rubric:: Syntax\n\n.. syntax::\n\n   Item ::=\n       $$fn$$ Name\n\nA :ds:`Name` is a word.\n\n.. rubric:: Legality Rules\n\n:dp:`fls_a`\nAn :dt:`item` has a :s:`Name`.\n\n* :dp:`fls_b`\n  It is :t:`[item]s`, see :p:`fls_a`.\n\n\
                         .. rubric:: Examples\n\n.. code-block:: rust\n\n   fn f() {}\n\n.. _fls_y:\n\nMore\n----\n\n.. list-table::\n\n   * - :dp:`fls_c`\n     - One\n     - Two\n";

    /// spec 073 FR2: a statement has its name, rubric and what it refers to; syntax and examples are called by their section.
    #[test]
    fn statements_are_units() {
        let found = text(ITEMS).unwrap();
        let shown: Vec<String> = found
            .units
            .iter()
            .flat_map(|unit| {
                unit.parts.iter().map(|part| format!("{} {} {:?}", unit.name, part.words, part.uses))
            })
            .collect();
        assert_eq!(
            shown,
            [
                "items.syntax Item ::=\n    $$fn$$ Name [\"items.syntax\"]",
                "items.syntax A `Name` is a word. []",
                "items.fls_a An item has a `Name`. [\"items.syntax\"]",
                "items.fls_b * It is items, see fls_a. [\"items.fls_a\"]",
                "items.examples fn f() {} []",
                "items.fls_c One | Two []",
            ]
        );
        let rubrics: Vec<Option<&str>> = found.units.iter().map(|unit| unit.rubric.as_deref()).collect();
        let legality = Some("Legality Rules");
        assert_eq!(rubrics, [Some("Syntax"), legality, legality, Some("Examples"), None]);
        assert_eq!(found.units[4].under, ["Items", "More"]);
        assert_eq!(
            found.in_words,
            [("Name".to_string(), "items.syntax".to_string(), "A `Name` is a word.".to_string())]
        );
    }

    /// spec 073 FR2: a name that is there twice or that leads nowhere, and a rubric that nobody knows, stop the reader.
    #[test]
    fn what_is_wrong_in_a_page_is_noticed() {
        for (words, why) in [
            (":dp:`fls_a`\nA.\n\n:dp:`fls_a`\nB.\n", "fls_a is there twice"),
            (":dp:`fls_a`\nA :t:`word`.\n", "1 names that lead nowhere:\nitems.fls_a: t word"),
            (".. rubric:: Legality\n\nA.\n", "the rubric `Legality` is not known"),
            (".. syntax::\n\n   A ::= B\n\n.. syntax::\n\n   A ::= C\n", "the production A is in"),
        ] {
            let found = format!("{:#}", text(words).unwrap_err());
            assert!(found.contains(why), "{words:?}: {found}");
        }
    }
}
