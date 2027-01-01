//! C++'s final edition from its pages (spec 072 FR2): its clauses by their labels, each with its lines, and the tables and footnotes apart, which stand where a page has room for them.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

use crate::page::{Area, Cell, Line, Page};
use crate::text::{Piece, by_label};

/// A clause with the lines that it has, without those of its heading.
#[derive(Clone, Debug, Default)]
pub struct Section {
    pub label: String,
    pub number: String,
    pub title: String,
    pub page: usize,
    pub is_informative: bool,
    pub lines: Vec<Line>,
}

/// A table or a figure, by what its caption says.
#[derive(Clone, Debug, Default)]
pub struct Shown {
    pub label: String,
    pub number: String,
    pub title: String,
    pub lines: Vec<Line>,
    /// Where it stands, by its pages, where its lines are among those of its clause.
    pub areas: Vec<(usize, Area)>,
}

#[derive(Clone, Debug, Default)]
pub struct Edition {
    pub sections: Vec<Section>,
    pub tables: Vec<Shown>,
    pub figures: Vec<Shown>,
    /// The lines of each footnote, by its number.
    pub footnotes: BTreeMap<u32, Vec<Line>>,
}

/// The label in brackets at the end of a line, and what stands in front of it.
fn labelled(text: &str) -> Option<(&str, &str)> {
    let rest = text.trim_end().strip_suffix(']')?;
    let at = rest.rfind('[')?;
    let label = &rest[at + 1..];
    let is_label = !label.is_empty()
        && label.bytes().all(|b| b.is_ascii_alphanumeric() || b".:-_+".contains(&b))
        && label.starts_with(|c: char| c.is_ascii_lowercase());
    is_label.then(|| (rest[..at].trim_end(), label))
}

/// The number that a heading begins with: `7.6.17`, `A.2`.
fn numbered(text: &str) -> Option<(&str, &str)> {
    let (first, rest) = text.split_once(' ').unwrap_or((text, ""));
    let mut parts = first.split('.');
    let head = parts.next()?;
    let is_letter = head.len() == 1 && head.bytes().all(|b| b.is_ascii_uppercase());
    let is_number =
        |part: &str| !part.is_empty() && part.len() < 4 && part.bytes().all(|b| b.is_ascii_digit());
    let is_one = (is_number(head) || is_letter && first.len() > 1) && parts.all(is_number);
    is_one.then(|| (first, rest.trim_start()))
}

/// Whether a line is set as a heading or a caption is: its first letters are bold.
fn begins_bold(line: &Line) -> bool {
    matches!(line.cells.first().and_then(|cell| cell.pieces.first()), Some(Piece::Words(_, look)) if look.is_bold)
}

/// The number of a footnote that a line begins with, and the line without it.
pub fn footnote(line: &Line) -> Option<(u32, Line)> {
    let text = line.text();
    let digits = text.bytes().take_while(u8::is_ascii_digit).count();
    let number = text[..digits].parse().ok().filter(|_| text[digits..].starts_with(')'))?;
    let mut line = line.clone();
    let mut left = digits + 1;
    for piece in line.cells.iter_mut().flat_map(|cell: &mut Cell| &mut cell.pieces) {
        if let Piece::Words(words, _) = piece {
            let own = left.min(words.len());
            words.drain(..own);
            left -= own;
        }
        if left == 0 {
            break;
        }
    }
    Some((number, line))
}

pub fn read(pages: &[Page]) -> Result<Edition> {
    let mut edition = Edition::default();
    // The lines of a heading or a caption that goes on.
    let mut open: Vec<Line> = Vec::new();
    let mut last_footnote: Option<u32> = None;
    // Whether the annex is one that explains.
    let mut is_informative = false;
    // The table that the next box belongs to.
    let mut table: Option<usize> = None;
    for page in pages {
        let in_box = |line: &Line| {
            page.boxes.iter().position(|area: &Area| line.base > area.top && line.base < area.bottom + 1.0)
        };
        let mut annex: Option<String> = None;
        for line in &page.lines {
            let number = line.page;
            if line.is_footnote {
                if let Some((own, line)) = footnote(line) {
                    let is_next = last_footnote.is_none_or(|last| own == last + 1);
                    ensure!(is_next, "page {number}: footnote {own} behind {last_footnote:?}");
                    last_footnote = Some(own);
                    edition.footnotes.insert(own, vec![line]);
                } else {
                    let own = last_footnote.context("a footnote without a number")?;
                    edition.footnotes.entry(own).or_default().push(line.clone());
                }
                continue;
            }
            let text = line.text();
            if let Some(own) = table.filter(|_| in_box(line).is_some()) {
                edition.tables[own].lines.push(line.clone());
                continue;
            }
            // The title stands once more in front of the first clause.
            if edition.sections.is_empty() && (line.size - 12.0).abs() < 0.1 {
                continue;
            }
            // `Annex A`, `(informative)`, and then the title.
            if line.size > 20.0 && text.starts_with("Annex ") {
                annex = Some(text.trim_start_matches("Annex ").trim().to_string());
                continue;
            }
            if annex.is_some() && text.starts_with('(') {
                is_informative = text.contains("informative");
                continue;
            }
            // The term that a clause is about stands below its number.
            if let Some(section) = edition.sections.last_mut()
                && section.title.is_empty()
                && open.is_empty()
                && begins_bold(line)
            {
                section.title = text;
                continue;
            }
            if open.is_empty() && !begins_bold(line) {
                let section = edition.sections.last_mut();
                section
                    .with_context(|| format!("page {number}: `{text}` in front of the first clause"))?
                    .lines
                    .push(line.clone());
                continue;
            }
            let first = open.first().unwrap_or(line).clone();
            let of_first = first.text();
            let is_caption = of_first.starts_with("Table ") || of_first.starts_with("Figure ");
            let is_heading = is_caption
                || annex.is_some()
                || numbered(&of_first).is_some() && first.left() < 66.0 && first.size > 9.5;
            if !is_heading {
                // Bold words of the text, as the heads of what has changed are.
                let section = edition.sections.last_mut();
                section
                    .with_context(|| format!("page {number}: `{text}` in front of the first clause"))?
                    .lines
                    .push(line.clone());
                continue;
            }
            open.push(line.clone());
            let whole = open.iter().map(Line::text).collect::<Vec<_>>().join(" ");
            if is_caption && whole.ends_with("(continued)") {
                let number = whole.split(' ').nth(1).unwrap_or_default();
                table = edition.tables.iter().position(|own| own.number == number);
                ensure!(table.is_some(), "page {}: `{whole}` of no table", line.page);
                open.clear();
                continue;
            }
            let Some((front, label)) = labelled(&whole) else {
                ensure!(open.len() < 6, "page {}: a heading without a label: `{whole}`", first.page);
                continue;
            };
            if let Some(label) = label.strip_prefix("tab:").or_else(|| label.strip_prefix("fig:")) {
                let (head, title) =
                    front.split_once(" — ").with_context(|| format!("the caption `{front}`"))?;
                let number = head.split(' ').nth(1).unwrap_or_default().to_string();
                let own =
                    Shown { label: label.into(), number, title: title.into(), lines: vec![], areas: vec![] };
                if front.starts_with("Table") {
                    edition.tables.push(own);
                    table = Some(edition.tables.len() - 1);
                } else {
                    edition.figures.push(own);
                }
            } else {
                let (number, title) = match annex.take() {
                    Some(letter) => (letter, front.to_string()),
                    None => {
                        let (number, title) =
                            numbered(front).with_context(|| format!("no number in `{front}`"))?;
                        (number.to_string(), title.to_string())
                    }
                };
                edition.sections.push(Section {
                    label: label.into(),
                    number,
                    title,
                    page: first.page,
                    is_informative,
                    lines: vec![],
                });
            }
            open.clear();
        }
        if !open.is_empty() {
            bail!("a heading that goes on behind its page: `{}`", open[0].text());
        }
    }
    Ok(edition)
}

impl Edition {
    /// The number of a clause, as the text writes it.
    pub fn number(&self, label: &str) -> Option<String> {
        let own = self.sections.iter().find(|section| section.label == label)?;
        Some(match own.number.as_str() {
            number if number.contains('.') => number.to_string(),
            number if number.starts_with(|c: char| c.is_ascii_digit()) => format!("Clause {number}"),
            number => format!("Annex {number}"),
        })
    }

    /// What a reference shows.
    pub fn shows(&self, piece: &Piece) -> String {
        let of = |all: &[Shown], label: &str| {
            all.iter().find(|own| own.label == *label).map(|own| own.number.clone())
        };
        let found = match piece {
            Piece::Clause(label) => self.number(label),
            Piece::Table(label) => of(&self.tables, label).map(|number| format!("Table {number}")),
            Piece::Figure(label) => of(&self.figures, label).map(|number| format!("Figure {number}")),
            _ => None,
        };
        found.unwrap_or_else(|| by_label(piece))
    }
}
