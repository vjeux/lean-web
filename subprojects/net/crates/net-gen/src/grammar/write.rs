//! The grammars as Lean: a definition for each rule, behind those that it uses.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::abnf::{Choice, Count, Element, Part, Sequence, Sign};

use super::norm::numbers;
use super::{Lists, Node, Own, Place, SOURCES, Source, World, cited, has_list};
use crate::lean::{self, Files, bracketed, listed};
use crate::whole;

/// The text that has the lists, and its namespace.
const HTTP: (&str, &str) = ("rfc9110", "Http");

/// A name of a text in Lean: `field-name` is `field_name`.
fn named(own: &str) -> String {
    lean::name(&own.replace('-', "_"))
}

fn source(place: &Place) -> Result<&'static Source> {
    World::source(place.0)
}

pub fn files(world: &World, is_shown: bool) -> Result<Files> {
    let mut files = Vec::new();
    for source in SOURCES.iter().filter(|own| own.joins.is_none()) {
        let writer = Writer { world, source, is_shown };
        files.push(writer.module().with_context(|| source.text.to_string())?);
    }
    Ok(files)
}

/// Where a rule stands: by the text, and whether the section says more, each section with how often it has the rule.
type Places<'a> = Vec<((bool, &'a str), Vec<(String, usize)>)>;

struct Writer<'a> {
    world: &'a World<'a>,
    source: &'static Source,
    is_shown: bool,
}

impl Writer<'_> {
    fn module(&self) -> Result<(String, String)> {
        let mut body = String::new();
        let mut imports: BTreeSet<String> = BTreeSet::from(["Net.Grammar.Abnf".to_string()]);
        let mut spaces: BTreeSet<&str> = BTreeSet::new();
        for i in self.order()? {
            let node = &self.world.nodes[i];
            body += "\n";
            body += &self.rule(node)?;
            for used in self.world.needs(i) {
                spaces.insert(source(&self.world.nodes[used].place)?.space);
            }
            if node.whole.iter().any(|own| has_list(own)) {
                spaces.insert(HTTP.1);
            }
            if node.place == (HTTP.0, "ows".to_string()) {
                body += &self.lists()?;
            }
        }
        spaces.remove(self.source.space);
        imports.extend(spaces.iter().map(|space| format!("Net.Gen.Grammar.{space}")));
        let imports: Vec<String> = imports.into_iter().collect();
        let Source { space, about, .. } = self.source;
        Ok(lean::module(
            &format!("Grammar/{space}"),
            &imports,
            about,
            &format!("Net.Grammar.{space}"),
            &[],
            &body,
        ))
    }

    /// The rules of the text, each behind those of its own that it names.
    fn order(&self) -> Result<Vec<usize>> {
        let (mut found, mut open) = (Vec::new(), Vec::new());
        for i in self.world.of(self.source.text) {
            self.place_behind(*i, &mut found, &mut open)?;
        }
        Ok(found)
    }

    fn place_behind(&self, i: usize, found: &mut Vec<usize>, open: &mut Vec<usize>) -> Result<()> {
        let node = &self.world.nodes[i];
        if node.place.0 != self.source.text || found.contains(&i) || open.contains(&i) {
            return Ok(());
        }
        open.push(i);
        if node.whole.iter().any(|own| has_list(own)) {
            self.place_behind(self.world.number(&(HTTP.0, "ows".to_string()))?, found, open)?;
        }
        for used in self.world.needs(i) {
            self.place_behind(used, found, open)?;
        }
        open.pop();
        found.push(i);
        Ok(())
    }

    /// What stands above a rule: how its texts write it, and where. The words of an erratum are the RFC Editor's, so a rule that has some is not
    /// shown, and neither is one of a text whose words may not be here.
    fn doc(&self, node: &Node) -> String {
        // The same lines in another section are only named.
        let mut lines: Vec<String> = Vec::new();
        let mut places: Places = Vec::new();
        for Own { text, section, rule } in &node.own {
            let has_words = World::source(text).is_ok_and(|source| source.has_words);
            if self.is_shown
                && has_words
                && rule.errata.is_empty()
                && (rule.sign == Sign::Adds || lines.is_empty())
            {
                lines.extend(rule.lines.iter().cloned());
            }
            let of = (!whole::has(text, section), *text);
            if !places.iter().any(|(own, _)| *own == of) {
                places.push((of, Vec::new()));
            }
            let errata: Vec<String> = rule.errata.iter().map(|own| format!("erratum {own}")).collect();
            let errata = if errata.is_empty() { String::new() } else { format!(" with {}", listed(&errata)) };
            let section = section.to_string() + &errata;
            for (_, sections) in places.iter_mut().filter(|(own, _)| *own == of) {
                match sections.iter_mut().find(|(own, _)| *own == section) {
                    Some((_, count)) => *count += 1,
                    None => sections.push((section.clone(), 1)),
                }
            }
        }
        places.sort_by_key(|((says_more, _), _)| *says_more);
        let of_section = |(section, count): &(String, usize)| match count {
            1 => section.clone(),
            2 => format!("{section} twice"),
            _ => format!("{section} {count} times"),
        };
        let places = places.iter().map(|((says_more, text), sections)| {
            let see = if *says_more { "see " } else { "" };
            format!("{see}{}, {}", cited(text), listed(&sections.iter().map(of_section).collect::<Vec<_>>()))
        });
        let places = places.collect::<Vec<_>>().join("; ");
        match &lines[..] {
            [] => format!("/-- ({places}) -/\n"),
            [line] if line.len() + places.len() < 110 && !line.contains('`') => {
                format!("/-- `{line}` ({places}) -/\n")
            }
            _ => format!("/-- ({places})\n```\n{}\n``` -/\n", lines.join("\n")),
        }
    }

    /// A rule of one byte is that byte, and one that only names another one is that one.
    fn is_bare(node: &Node) -> bool {
        node.set.is_some() || node.alias.is_some()
    }

    fn rule(&self, node: &Node) -> Result<String> {
        let name = &node.own[0].rule.name;
        let who = if node.has_lists { " (who : Side)" } else { "" };
        let elements = self.whole(node, &mut vec![node.place.clone()])?;
        let elements = if Writer::is_bare(node) {
            elements
        } else {
            format!(".rule \"{}.{name}\" {}", self.source.space, bracketed(&elements))
        };
        Ok(format!("{}def {}{who} : Abnf :=\n{}\n", self.doc(node), named(name), folded(&elements)))
    }

    /// All alternatives of a rule, the one that it adds to first.
    fn whole(&self, node: &Node, path: &mut Vec<Place>) -> Result<String> {
        let mut all = Vec::new();
        if let Some(base) = node.base {
            all.push(self.reference(self.world.nodes[base].place.clone(), path)?);
        }
        self.one_of(&node.place, all, node.whole.iter().copied(), path)
    }

    fn choice(&self, at: &Place, choice: &Choice, path: &mut Vec<Place>) -> Result<String> {
        self.one_of(at, Vec::new(), choice.all.iter(), path)
    }

    fn one_of<'b>(
        &self,
        at: &Place,
        mut all: Vec<String>,
        sequences: impl Iterator<Item = &'b Sequence>,
        path: &mut Vec<Place>,
    ) -> Result<String> {
        for sequence in sequences {
            all.push(self.sequence(at, sequence, path)?);
        }
        Ok(if all.len() == 1 { all.remove(0) } else { format!(".oneOf [{}]", all.join(", ")) })
    }

    fn sequence(&self, at: &Place, sequence: &Sequence, path: &mut Vec<Place>) -> Result<String> {
        let mut all = sequence.iter().map(|part| self.part(at, part, path)).collect::<Result<Vec<_>>>()?;
        Ok(match all.len() {
            0 => ".nothing".to_string(),
            1 => all.remove(0),
            _ => format!(".inOrder [{}]", all.join(", ")),
        })
    }

    fn part(&self, at: &Place, part: &Part, path: &mut Vec<Place>) -> Result<String> {
        let number = |own: u64| format!("{own:#04x}");
        let element = match &part.element {
            // Of the definition of a list.
            Element::Rule(name) if at.1.is_empty() && name == "element" => name.clone(),
            Element::Rule(name) => self.reference(self.world.resolve(at, name)?, path)?,
            Element::Said(words) => self.reference(self.world.said(at, words)?, path)?,
            Element::Group(own) => self.choice(at, own, path)?,
            Element::Optional(own) => format!(".optional {}", bracketed(&self.choice(at, own, path)?)),
            Element::Text(mark, own) => {
                let word = if matches!(mark, Some('s' | 'S')) { ".exactly" } else { ".text" };
                format!("{word} \"{}\"", own.replace('\\', "\\\\"))
            }
            Element::Values(base, own) => match &numbers(*base, own)?[..] {
                [one] => format!(".range {0} {0}", number(*one)),
                all => {
                    format!(".bytes [{}]", all.iter().map(|own| number(*own)).collect::<Vec<_>>().join(", "))
                }
            },
            Element::Range(base, first, last) => {
                format!(".range {} {}", number(base.number(first)?), number(base.number(last)?))
            }
            Element::Letters(first, last) => {
                let all: String = (first.parse::<char>()?..=last.parse::<char>()?).collect();
                format!(
                    ".oneOf [{}]",
                    all.chars().map(|c| format!(".text \"{c}\"")).collect::<Vec<_>>().join(", ")
                )
            }
        };
        let own = bracketed(&element);
        Ok(match part.count {
            None => element,
            Some(Count::Exactly(count)) => format!(".times {count} (some {count}) {own}"),
            Some(Count::Times(least, most)) => {
                let most = most.map_or("none".to_string(), |most| format!("(some {most})"));
                format!(".times {} {most} {own}", least.unwrap_or(0))
            }
            Some(Count::List(least, None)) if least.unwrap_or(0) < 2 => {
                let space = if self.source.text == HTTP.0 { "" } else { "Http." };
                format!("{space}list who {} {own}", least.unwrap_or(0))
            }
            Some(count) => bail!("nobody reads {count:?}"),
        })
    }

    /// A rule by its name, or itself where it stands around this place: `path` are the rules around it, the innermost last.
    fn reference(&self, place: Place, path: &mut Vec<Place>) -> Result<String> {
        if let Some(i) = path.iter().position(|own| *own == place) {
            return Ok(format!(".again {}", path.len() - 1 - i));
        }
        let number = self.world.number(&place)?;
        let node = &self.world.nodes[number];
        let mut is_around = false;
        for own in path.iter() {
            is_around |= self.world.has(number, self.world.number(own)?);
        }
        let name = &node.own[0].rule.name;
        let space = source(&place)?.space;
        if is_around {
            // It has a rule in it that stands around it, so it is written here as a whole.
            path.push(place.clone());
            let elements = self.whole(node, path)?;
            path.pop();
            ensure!(!Writer::is_bare(node), "{place:?} has itself in it");
            return Ok(format!(".rule \"{space}.{name}\" {}", bracketed(&elements)));
        }
        let name = if space == self.source.space { named(name) } else { format!("{space}.{}", named(name)) };
        Ok(if node.has_lists { format!("{name} who") } else { name })
    }

    /// What `#` is for who writes a list and for who reads one.
    fn lists(&self) -> Result<String> {
        let at = &(HTTP.0, String::new());
        let Lists { some, read, .. } = self.world.lists;
        // The text has no grammar for a list that somebody reads and that needs an element: "at least one non-empty element is required by the
        // example-list production". It is one that has the first element behind any number of empty ones.
        ensure!(
            read.print() == "[ element ] *( OWS \",\" OWS [ element ] )",
            "a list is another one: {}",
            read.print()
        );
        let needed = Choice::read("*( OWS \",\" OWS ) element *( OWS \",\" OWS [ element ] )")?;
        let one = |choice: &Choice| Ok::<_, anyhow::Error>(folded(&self.choice(at, choice, &mut vec![])?));
        let see = "RFC 9110, 5.6.1";
        Ok(format!(
            "
/-- `1#element => {}` ({see}.1) -/
def sent (element : Abnf) : Abnf :=
{}

/-- `#element => {}` ({see}.2) -/
def received (element : Abnf) : Abnf :=
{}

/-- The same where \"at least one non-empty element is required\" ({see}.2): the first one stands behind any number of empty ones. -/
def received_some (element : Abnf) : Abnf :=
{}

/-- `#element`, or `1#element` when `least` is 1. \"In any production that uses the list construct, a sender MUST NOT generate empty list
elements\" ({see}.1), and \"A recipient MUST parse and ignore a reasonable number of empty list elements\" ({see}.2). -/
def list (who : Side) (least : Nat) (element : Abnf) : Abnf :=
  match who, least with
  | .sender, 0 => .optional (sent element)
  | .sender, _ => sent element
  | .recipient, 0 => received element
  | .recipient, _ => received_some element
",
            some.print(),
            one(some)?,
            read.print(),
            one(read)?,
            one(&needed)?
        ))
    }
}

/// Lean in lines of at most 128 characters behind two spaces, broken behind commas.
fn folded(text: &str) -> String {
    const WIDTH: usize = 128;
    let mut lines: Vec<String> = vec!["  ".to_string()];
    for piece in text.split_inclusive(", ") {
        let last = lines.last_mut().expect("there is a first line");
        if last.trim().is_empty() || last.chars().count() + piece.trim_end().chars().count() <= WIDTH {
            last.push_str(piece);
        } else {
            lines.push(format!("    {piece}"));
        }
    }
    lines.iter().map(|line| line.trim_end()).collect::<Vec<_>>().join("\n")
}

impl World<'_> {
    /// The rules that a rule names in Lean: those that it uses, but for those that have itself in them. These are written in it, so that it names
    /// what they use.
    fn needs(&self, i: usize) -> Vec<usize> {
        let (mut found, mut known, mut open) = (Vec::new(), vec![false; self.nodes.len()], vec![i]);
        while let Some(own) = open.pop() {
            for used in &self.nodes[own].uses {
                if std::mem::replace(&mut known[*used], true) || *used == i {
                    continue;
                }
                if self.has(*used, i) {
                    open.push(*used);
                } else {
                    found.push(*used);
                }
            }
        }
        found
    }
}
