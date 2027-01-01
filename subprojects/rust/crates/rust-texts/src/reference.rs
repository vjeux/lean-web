//! The Reference by its rules (spec 073 FR2): what each says, its productions, tables and examples, and where its links lead.
//!
//! A rule begins at its name and ends at the next one. Where a title has no name, what stands under it is a unit that is called by the page and the title,
//! `glossary.alignment`, and what stands before the first title or name by the page.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::grammar;
use crate::inline::{self, Inline, To};
use crate::markdown::{self, Block, Line};
use crate::text::{self, Example, Is, Part, Row, Text, Unit, files, loaded, slug};

/// The name of the text in `external.toml`.
pub const NAME: &str = "rust-reference";

/// Where its pages are.
const PAGES: &str = "src/";

/// The list of its chapters, which says nothing itself.
const CONTENTS: &str = "src/SUMMARY.md";

/// The page of its guide for authors that says what the notation of the grammar means.
const NOTATION: &str = "dev-guide/src/grammar.md";

/// The links that are wrong in the text, by their pages: `../items/enumerations.mdr` is no page.
const SLIPS: [(&str, &str); 1] = [("names/scopes", "[enum]")];

/// The rule whose table has the precedence of operators.
const PRECEDENCE: &str = "expr.precedence";

/// The marks of an example that are no edition and no number of an error.
const MARKS: [&str; 4] = ["compile_fail", "ignore", "no_run", "should_panic"];

/// The words by which a comment in front of an example says why it has one of them.
const WHYS: [&str; 2] = ["ignore", "no_run"];

struct Page {
    /// Its path from the root of the text.
    file: String,
    /// Its path from the pages, without its end: `items/functions`.
    name: String,
    blocks: Vec<Block>,
    /// Where the links lead that the page has names for, in small letters.
    targets: BTreeMap<String, String>,
}

/// Every name that a link can have.
#[derive(Default)]
struct Names {
    rules: BTreeMap<String, ()>,
    /// The unit that a production is in.
    productions: BTreeMap<String, String>,
    /// The unit that a page begins with, and those of its titles, `items/functions#extern-function-qualifier`.
    places: BTreeMap<String, String>,
}

pub fn read(directory: &Path) -> Result<Text> {
    let mut pages = files(directory, PAGES, ".md")?;
    pages.retain(|page| page != CONTENTS);
    pages.push(NOTATION.to_string());
    of(&loaded(directory, pages)?)
}

/// The text whose files have these paths and words.
pub fn of(files: &[(String, String)]) -> Result<Text> {
    let mut names = Names::default();
    let mut read = Vec::new();
    for (file, words) in files {
        read.push(page(file, words).with_context(|| file.clone())?);
    }
    for page in &read {
        names.add(page)?;
    }
    let mut text =
        Text { name: NAME, files: read.iter().map(|page| page.file.clone()).collect(), ..Text::default() };
    for page in &read {
        let mut reader = Reader {
            page,
            names: &names,
            units: vec![],
            productions: vec![],
            precedence: vec![],
            why: None,
            notes: 0,
        };
        reader.read().with_context(|| page.file.clone())?;
        text.units.append(&mut reader.units);
        text.productions.append(&mut reader.productions);
        text.precedence.append(&mut reader.precedence);
    }
    text.check()?;
    Ok(text)
}

fn page(file: &str, words: &str) -> Result<Page> {
    let name = if file == NOTATION {
        "notation-of-the-grammar"
    } else {
        file.trim_start_matches("src/").trim_end_matches(".md")
    };
    let blocks = markdown::page(words)?;
    let mut targets = BTreeMap::new();
    for block in &blocks {
        if let Some((name, to)) = block.target() {
            let other = targets.insert(plain_name(name), to.to_string());
            ensure!(other.as_ref().is_none_or(|other| other == to), "the name `{name}` leads to two places");
        }
    }
    Ok(Page { file: file.to_string(), name: name.to_string(), blocks, targets })
}

/// What stands between the brackets of a name, as names are compared.
fn plain_name(name: &str) -> String {
    name.split_whitespace().collect::<Vec<_>>().join(" ").to_lowercase()
}

/// The titles of a page with the units that begin there: a name in front of a title is the unit's, and else it is called by the page and the title.
fn unit_of_title(page: &Page, rule: Option<&str>, level: usize, title: &str) -> Result<String> {
    Ok(match rule {
        Some(rule) => rule.to_string(),
        None if level == 1 => page.name.clone(),
        None => format!("{}.{}", page.name, slug(&shown(title)?)),
    })
}

fn shown(title: &str) -> Result<String> {
    Ok(inline::plain(&inline::read(title)?, &|_| true))
}

impl Names {
    fn add(&mut self, page: &Page) -> Result<()> {
        let mut rule = None;
        self.places.insert(page.name.clone(), page.name.clone());
        let mut is_first = true;
        let mut unit = page.name.clone();
        let mut numbers: BTreeMap<String, usize> = BTreeMap::new();
        // Addresses that stand in front of what they are for.
        let mut waiting: Vec<String> = Vec::new();
        for block in &page.blocks {
            match block {
                Block::Rule(name) => {
                    ensure!(
                        self.rules.insert(name.clone(), ()).is_none(),
                        "{} has the rule {name} again",
                        page.file
                    );
                    rule = Some(name.as_str());
                    unit.clone_from(name);
                    if std::mem::take(&mut is_first) {
                        self.places.insert(page.name.clone(), unit.clone());
                    }
                }
                Block::Heading(level, title) => {
                    unit = unit_of_title(page, rule, *level, title)?;
                    // Of titles with the same words the second one has the address `…-1`.
                    let own = address(&shown(title)?);
                    let number = numbers.entry(own.clone()).or_default();
                    let own = if *number == 0 { own } else { format!("{own}-{number}") };
                    *number += 1;
                    self.places.insert(format!("{}#{own}", page.name), unit.clone());
                }
                Block::Anchor(tag) => {
                    let id = tag.split('"').nth(1).context("an address without a name")?;
                    waiting.push(format!("{}#{id}", page.name));
                    continue;
                }
                Block::Blank => continue,
                block => {
                    rule = None;
                    // An address can also stand in the middle of words.
                    for id in markdown::print(std::slice::from_ref(block)).split("<span id=\"").skip(1) {
                        let id = id.split('"').next().unwrap_or_default();
                        self.places.insert(format!("{}#{id}", page.name), unit.clone());
                    }
                }
            }
            self.places.extend(waiting.drain(..).map(|place| (place, unit.clone())));
            self.find_productions(block, &unit)?;
        }
        Ok(())
    }

    fn find_productions(&mut self, block: &Block, unit: &str) -> Result<()> {
        match block {
            Block::Code { says, lines, .. } if says.starts_with("grammar,") => {
                for production in grammar::read(&joined(lines))? {
                    self.productions.insert(production.name, unit.to_string());
                }
            }
            Block::Quote(_, inside) => {
                inside.iter().try_for_each(|block| self.find_productions(block, unit))?
            }
            Block::Item(item) => {
                item.inside.iter().try_for_each(|block| self.find_productions(block, unit))?
            }
            _ => {}
        }
        Ok(())
    }
}

fn joined(lines: &[Line]) -> String {
    lines.iter().map(|line| line.text.as_str()).collect::<Vec<_>>().join("\n")
}

/// Where a link leads.
#[derive(Debug, PartialEq, Eq)]
enum Leads {
    /// To a unit of the text.
    Here(String),
    /// To something of the library or of another book, which has no name here.
    Away,
    Nowhere,
}

struct Reader<'a> {
    page: &'a Page,
    names: &'a Names,
    units: Vec<Unit>,
    productions: Vec<(String, crate::notation::Production, String)>,
    precedence: Vec<Row>,
    /// What the comment in front of an example says.
    why: Option<String>,
    /// How many notes there were.
    notes: usize,
}

/// What stands around a part.
#[derive(Clone, Default)]
struct Around {
    note: Option<(String, usize)>,
    /// What an item begins with, in front of its first words.
    mark: String,
}

impl Reader<'_> {
    fn read(&mut self) -> Result<()> {
        let mut titles: Vec<(usize, String)> = Vec::new();
        let first = Unit { name: self.page.name.clone(), file: self.page.file.clone(), ..Unit::default() };
        self.units.push(first);
        let mut rule: Option<&str> = None;
        for block in &self.page.blocks {
            match block {
                Block::Blank => continue,
                Block::Rule(name) => {
                    rule = Some(name);
                    self.begin(name.clone(), true, &titles);
                }
                Block::Heading(level, title) => {
                    titles.retain(|(own, _)| own < level);
                    titles.push((*level, shown(title)?));
                    if rule.is_none() {
                        self.begin(unit_of_title(self.page, rule, *level, title)?, false, &titles);
                    } else if let Some(unit) = self.units.last_mut() {
                        unit.under = titles.iter().map(|(_, title)| title.clone()).collect();
                    }
                }
                _ => {
                    rule = None;
                    self.block(block, &Around::default())?;
                }
            }
        }
        self.units.retain(|unit| unit.is_named || !unit.parts.is_empty());
        Ok(())
    }

    fn begin(&mut self, name: String, is_named: bool, titles: &[(usize, String)]) {
        let under = titles.iter().map(|(_, title)| title.clone()).collect();
        // The title of a page without a name goes on with what stands in front of it.
        if let Some(last) = self.units.last_mut().filter(|last| last.name == name) {
            last.under = under;
            last.is_named |= is_named;
            return;
        }
        self.units.push(Unit { name, file: self.page.file.clone(), under, is_named, ..Unit::default() });
    }

    fn add(&mut self, is: Is, words: String, uses: Vec<String>, around: &Around) {
        if let Some(unit) = self.units.last_mut() {
            unit.parts.push(Part { is, note: around.note.clone(), words, uses });
        }
    }

    fn block(&mut self, block: &Block, around: &Around) -> Result<()> {
        match block {
            Block::Blank | Block::Target { .. } | Block::Anchor(_) => {}
            Block::Comment(lines) => self.comment(&joined(lines)),
            Block::Words(lines) => {
                let (words, uses) = self.words(&joined(lines))?;
                self.add(Is::Prose, format!("{}{words}", around.mark), uses, around);
            }
            Block::Code { says, lines, .. } => self.code(says, &joined(lines), around)?,
            Block::Table { rows, .. } => {
                if self.units.last().is_some_and(|unit| unit.name == PRECEDENCE) {
                    self.precedence =
                        rows[2..].iter().map(|row| row_of_precedence(row)).collect::<Result<_>>()?;
                }
                let mut uses = Vec::new();
                let mut lines = Vec::new();
                for (i, row) in rows.iter().enumerate().filter(|(i, _)| *i != 1) {
                    let mut cells = Vec::new();
                    for cell in row {
                        let (words, own) =
                            self.words(cell.trim()).with_context(|| format!("row {}", i + 1))?;
                        uses.extend(own);
                        cells.push(words);
                    }
                    lines.push(cells.join(" | "));
                }
                self.add(Is::Table, lines.join("\n"), uses, around);
            }
            Block::Quote(kind, inside) => {
                self.notes += 1;
                let kind = kind.clone().map(|kind| (kind, self.notes));
                let around = Around { note: kind.or(around.note.clone()), mark: String::new() };
                inside.iter().try_for_each(|block| self.block(block, &around))?;
            }
            Block::Item(item) => {
                for (i, block) in item.inside.iter().enumerate() {
                    let mark = if i == 0 { text::of_mark(&item.mark) } else { String::new() };
                    self.block(block, &Around { note: around.note.clone(), mark })?;
                }
            }
            Block::Footnote(_, inside) => {
                self.notes += 1;
                let around = Around { note: Some(("FOOTNOTE".to_string(), self.notes)), mark: String::new() };
                inside.iter().try_for_each(|block| self.block(block, &around))?;
            }
            Block::Heading(_, title) => bail!("a title inside of something: `{title}`"),
            Block::Rule(name) => bail!("a rule inside of something: {name}"),
        }
        Ok(())
    }

    fn comment(&mut self, text: &str) {
        let own = text.trim_start_matches("<!--").trim_end_matches("-->").trim();
        if WHYS.iter().any(|word| own.starts_with(word)) {
            self.why = Some(own.split_whitespace().collect::<Vec<_>>().join(" "));
        }
    }

    fn code(&mut self, says: &str, text: &str, around: &Around) -> Result<()> {
        let mut says = says.split(',').map(str::trim).filter(|word| !word.is_empty()).peekable();
        let language = says.next().unwrap_or_default();
        if language == "grammar" {
            let category = says.next().context("a grammar without its part")?;
            for production in grammar::read(text)? {
                let uses = production
                    .names()
                    .into_iter()
                    .filter_map(|name| self.names.productions.get(name).cloned())
                    .collect();
                let words = grammar::print(std::slice::from_ref(&production)).trim_start().to_string();
                let unit = self.units.last().map(|unit| unit.name.clone()).unwrap_or_default();
                self.add(Is::Production(production.name.clone()), words, uses, around);
                self.productions.push((category.to_string(), production, unit));
            }
            return Ok(());
        }
        let is_mark = |mark: &str| {
            let is_edition = mark.strip_prefix("edition").is_some_and(|year| year.len() == 4);
            let is_error =
                mark.len() == 5 && mark.starts_with('E') && mark[1..].bytes().all(|b| b.is_ascii_digit());
            MARKS.contains(&mark) || is_edition || is_error
        };
        let marks: Vec<String> = match language {
            "rust" => says.map(str::to_string).collect(),
            own if is_mark(own) => [own].into_iter().chain(says).map(str::to_string).collect(),
            _ => {
                ensure!(says.peek().is_none(), "`{language}` with marks");
                self.add(Is::Shown(language.to_string()), text.to_string(), vec![], around);
                return Ok(());
            }
        };
        let unknown = marks.iter().find(|mark| !is_mark(mark));
        ensure!(
            unknown.is_none(),
            "the mark `{}` of an example is not known",
            unknown.map_or("", String::as_str)
        );
        let why = self.why.take();
        self.add(Is::Example(Example { marks, why }), text.to_string(), vec![], around);
        Ok(())
    }

    /// What somebody reads, and where the links lead.
    fn words(&self, text: &str) -> Result<(String, Vec<String>)> {
        let found = inline::read(text)?;
        let mut uses = Vec::new();
        self.links(&found, &mut uses)?;
        uses.sort_unstable();
        uses.dedup();
        let is_link = |name: &str| self.leads(name) != Leads::Nowhere;
        Ok((inline::plain(&found, &is_link).split_whitespace().collect::<Vec<_>>().join(" "), uses))
    }

    fn links(&self, all: &[Inline], uses: &mut Vec<String>) -> Result<()> {
        for own in all {
            match own {
                Inline::Emphasis(_, inside) => self.links(inside, uses)?,
                Inline::Link(shown, to) => {
                    self.links(shown, uses)?;
                    let leads = match to {
                        To::Address(address) => self.address(address),
                        To::Name(name) => self.leads(name),
                        To::Same => self.leads(&inline::print(shown)),
                    };
                    match leads {
                        Leads::Here(unit) => uses.push(unit),
                        Leads::Nowhere => {
                            let shown = inline::print(std::slice::from_ref(own));
                            let is_slip = SLIPS.contains(&(self.page.name.as_str(), shown.as_str()));
                            ensure!(
                                is_slip || *to == To::Same && !self.has_target(&shown),
                                "a link that leads nowhere: `{shown}`"
                            );
                        }
                        Leads::Away => {}
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Whether the page says where the name between these brackets leads.
    fn has_target(&self, shown: &str) -> bool {
        self.page.targets.contains_key(&plain_name(shown.trim_start_matches('[').trim_end_matches(']')))
    }

    /// Where a name leads: the page says it, or it is that of a rule, of a production, or of something in the library.
    fn leads(&self, name: &str) -> Leads {
        match self.page.targets.get(&plain_name(name)) {
            Some(to) => self.address(to),
            None => self.by_itself(name),
        }
    }

    fn by_itself(&self, name: &str) -> Leads {
        if self.names.rules.contains_key(name) {
            return Leads::Here(name.to_string());
        }
        if let Some(unit) = self.names.productions.get(name.strip_prefix("grammar-").unwrap_or(name)) {
            return Leads::Here(unit.clone());
        }
        // `std::option::Option`, `macro@PartialEq`, `pointer#method.offset`, `slice::get_unchecked`, `alloc::vec!`, each also as code: something in the library. What is no name
        // of Rust at all is words.
        let path = name.trim_matches('`').split('#').next().unwrap_or_default();
        let path = match path.split_once('@') {
            Some((kind, _)) if !kind.chars().all(|c| c.is_ascii_lowercase()) => return Leads::Nowhere,
            Some((_, path)) => path,
            None => path,
        };
        let is_of_a_path = |c: char| c.is_ascii_alphanumeric() || "_:<>!,' ()&[]*;=".contains(c);
        let is_one = !path.is_empty()
            && path.chars().all(is_of_a_path)
            && (name.starts_with('`') || !path.contains(' '));
        if is_one { Leads::Away } else { Leads::Nowhere }
    }

    fn address(&self, to: &str) -> Leads {
        // A title can stand behind the address: `https://… "…"`.
        let to = to.split(" \"").next().unwrap_or_default().trim();
        if to.starts_with("http://") || to.starts_with("https://") {
            return Leads::Away;
        }
        let (path, title) = to.split_once('#').map_or((to, None), |(path, title)| (path, Some(title)));
        let page = match path.strip_suffix(".md").or_else(|| path.strip_suffix(".html")) {
            Some(own) => within(&self.page.name, own),
            None if path.is_empty() => Some(self.page.name.clone()),
            None => return self.by_itself(to),
        };
        // `../std/…` and `../nomicon/…` are other books.
        let Some(page) = page.filter(|page| self.names.places.contains_key(page)) else {
            return if path.contains("../") || self.page.file == NOTATION {
                Leads::Away
            } else {
                Leads::Nowhere
            };
        };
        // `#r-items.fn` is the address of a rule on its page.
        let place = match title {
            Some(title) if title.starts_with("r-") => return self.by_itself(&title[2..]),
            Some(title) if title.starts_with("grammar-") => return self.by_itself(title),
            Some(title) => format!("{page}#{title}"),
            None => page,
        };
        match self.names.places.get(&place) {
            Some(unit) => Leads::Here(unit.clone()),
            None => Leads::Nowhere,
        }
    }
}

/// A row of the table of precedence: what it is about, and how it associates.
fn row_of_precedence(row: &[String]) -> Result<Row> {
    let [about, how] = row else { bail!("a row of the table of precedence has {} cells", row.len()) };
    let mut found = Vec::new();
    for own in inline::read(about.trim())? {
        let Inline::Link(shown, To::Name(rule)) = own else { continue };
        let sign = match &shown[..] {
            [Inline::Code(_, sign)] => sign.clone(),
            [Inline::Tag(_), ..] => inline::plain(&shown, &|_| false),
            _ => String::new(),
        };
        found.push((sign, rule));
    }
    ensure!(!found.is_empty(), "a row of the table of precedence is about nothing: `{about}`");
    Ok((found, how.trim().to_string()))
}

/// The page that a path leads to from another one: `../types` from `items/functions` is `types`.
fn within(from: &str, path: &str) -> Option<String> {
    let mut parts: Vec<&str> = from.split('/').collect();
    parts.pop();
    for part in path.split('/') {
        match part {
            "." => {}
            ".." => {
                parts.pop()?;
            }
            _ => parts.push(part),
        }
    }
    Some(parts.join("/"))
}

/// The address of a title on its page, as mdBook makes it: letters, digits, `-` and `_` in small letters, a `-` for each space, and nothing for other signs.
fn address(title: &str) -> String {
    let own = title.chars().filter_map(|c| match c {
        c if c.is_whitespace() => Some('-'),
        c if c.is_alphanumeric() || c == '-' || c == '_' => Some(c.to_ascii_lowercase()),
        _ => None,
    });
    own.collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(files: &[(&str, &str)]) -> Result<Text> {
        of(&files.iter().map(|(file, words)| (file.to_string(), words.to_string())).collect::<Vec<_>>())
    }

    const ITEMS: &str = "r[items]\n# Items\n\nr[items.syntax]\n```grammar,items\nItem -> Function\n\nFunction -> `fn`\n```\n\nr[items.fn]\nA [function][fn] is an [item][items]. It has\na [type].\n\n> [!NOTE]\n> One.\n> Two.\n\n\
                         <!-- ignore: needs a crate -->\n```rust,ignore\nf();\n```\n\n## More Words\n\nSee [`fn`] and [above](#items).\n\n[fn]: items.md#r-items.fn\n[type]: ../std/x.html\n";

    /// spec 073 FR2: a rule has what stands behind its name, what has no name is called by its title, and each part has the units that its links lead to.
    #[test]
    fn rules_are_units() {
        let found = text(&[("src/items.md", ITEMS)]).unwrap();
        let shown: Vec<String> = found
            .units
            .iter()
            .flat_map(|unit| {
                unit.parts
                    .iter()
                    .map(|part| format!("{} {:?} {} {:?}", unit.name, part.is, part.words, part.uses))
            })
            .collect();
        assert_eq!(
            shown,
            [
                "items.syntax Production(\"Item\") Item -> Function [\"items.syntax\"]",
                "items.syntax Production(\"Function\") Function -> `fn` []",
                "items.fn Prose A function is an item. It has a type. [\"items\", \"items.fn\"]",
                "items.fn Prose One. Two. []",
                "items.fn Example(Example { marks: [\"ignore\"], why: Some(\"ignore: needs a crate\") }) f(); []",
                "items.more-words Prose See `fn` and above. [\"items\"]",
            ]
        );
        assert_eq!(found.units[0].name, "items");
        assert_eq!(found.units.last().unwrap().under, ["Items", "More Words"]);
        assert_eq!(
            found.sentences()[2],
            ("rust-reference:items.fn/1".to_string(), "A function is an item.".to_string())
        );
        assert_eq!(found.sentences()[4].1, "Note: One.");
    }

    /// spec 073 FR2: a name that is there twice, a link that leads nowhere and a mark that nobody knows stop the reader.
    #[test]
    fn what_is_wrong_in_a_page_is_noticed() {
        for (words, why) in [
            ("r[a]\nA.\n\nr[a]\nB.\n", "has the rule a again"),
            ("# A\n\nSee [b](c.md).\n", "a link that leads nowhere"),
            ("# A\n\nSee [b][zzz z].\n", "a link that leads nowhere"),
            ("# A\n\n```rust,no_rum\nf();\n```\n", "the mark `no_rum`"),
            ("# A\n\n```grammar,x\nA -> B\n\nA -> C\n```\n", "the production A is in a and in a"),
            ("# A\n\n> # B\n", "a title inside of something"),
        ] {
            let found = format!("{:#}", text(&[("src/a.md", words)]).unwrap_err());
            assert!(found.contains(why), "{words:?}: {found}");
        }
    }
}
