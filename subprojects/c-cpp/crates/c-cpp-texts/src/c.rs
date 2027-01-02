//! C's texts from their pages (spec 072 FR2), the edition and the draft next to it, which are set in the same way: first their clauses by the headings, and then, of the draft, which
//! shows the numbers of its paragraphs, what each line is: a rule of the grammar, a listing, an item of a list, a table.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

use crate::both::{Notes, Stream, pieces_of};
use crate::edition::{Edition, Section, Shown, footnote};
use crate::page::{Area, Cell, Line, Page};
use crate::text::{Beside, Block, Clause, Look, Piece, Rule, Symbol, Table, Text, What, plain, push};

/// The number of Annex A, which stands behind all clauses.
const ANNEX: u32 = 100;

/// The number that a heading begins with, and the rest of it: `6.5.10`, `7.`, `J.3.2`.
fn numbered(text: &str) -> Option<(Vec<u32>, String, &str)> {
    let (first, rest) = text.split_once(' ').unwrap_or((text, ""));
    let first = first.strip_suffix('.').unwrap_or(first);
    let mut parts = Vec::new();
    for (i, part) in first.split('.').enumerate() {
        let letter = part.bytes().next().filter(|b| i == 0 && part.len() == 1 && b.is_ascii_uppercase());
        let is_number = part.len() < 4 && part.bytes().all(|b| b.is_ascii_digit());
        parts.push(match letter {
            Some(letter) => ANNEX + u32::from(letter - b'A'),
            None => part.parse().ok().filter(|_| is_number)?,
        });
    }
    Some((parts, first.to_string(), rest.trim_start()))
}

/// Whether a clause can be the next one behind another: the first one in it, or the one behind it or behind one that it is in.
fn follows(next: &[u32], before: &[u32]) -> bool {
    let is_inside = next.len() == before.len() + 1 && next.starts_with(before) && next.last() == Some(&1);
    let (Some(last), Some(other)) = (next.last(), next.len().checked_sub(1).and_then(|at| before.get(at)))
    else {
        return is_inside;
    };
    let is_first_annex = next == [ANNEX] && before[0] < ANNEX;
    is_inside || is_first_annex || next[..next.len() - 1] == before[..next.len() - 1] && *last == other + 1
}

/// The clauses with their lines.
pub fn read(pages: &[Page]) -> Result<Edition> {
    let mut edition = Edition::default();
    let mut before: Vec<u32> = vec![0];
    let mut last_footnote: Option<u32> = None;
    // The heading that goes on in the next line: its size and its base.
    let mut open: Option<(f64, f64)> = None;
    for page in pages {
        for (i, line) in page.lines.iter().enumerate() {
            let number = line.page;
            if line.is_footnote {
                match footnote(line).filter(|(own, _)| last_footnote.is_none_or(|last| *own == last + 1)) {
                    Some((own, line)) => {
                        last_footnote = Some(own);
                        edition.footnotes.insert(own, vec![line]);
                    }
                    None => {
                        let own = last_footnote
                            .with_context(|| format!("page {number}: a footnote without a number"))?;
                        edition.footnotes.entry(own).or_default().push(line.clone());
                    }
                }
                continue;
            }
            let text = line.text();
            let is_bold =
                line.is_all(|look| look.is_bold || look.is_code) && !line.is_all(|look| look.is_code);
            if let Some((size, base)) = open.take() {
                // The title of an annex stands below its letter, with what kind of annex it is printed over it.
                let section = edition.sections.last_mut().context("a heading")?;
                if section.title.is_empty()
                    && section.number.len() == 1
                    && section.number.as_bytes()[0].is_ascii_uppercase()
                {
                    let (mut title, mut kind) = (String::new(), String::new());
                    for piece in line.pieces() {
                        let Piece::Words(words, look) = piece else { continue };
                        *(if look.script == 0 { &mut title } else { &mut kind }) += &words;
                    }
                    section.title = title.trim().to_string();
                    section.is_informative = kind.contains("informative") && !kind.contains("normative)")
                        || kind.contains("(informative)");
                    continue;
                }
                let goes_on = is_bold
                    && (line.size - size).abs() < 0.2
                    && line.base - base < 1.4 * size
                    && line.base > base;
                if goes_on
                    && numbered(&text).is_none()
                    && line.number.is_none()
                    && !PARTS.contains(&text.trim())
                {
                    section.title += " ";
                    section.title += &text;
                    open = Some((size, line.base));
                    continue;
                }
            }
            let annex = text.strip_prefix("Annex ").filter(|_| is_bold && line.size > 14.0);
            let heading = match annex {
                Some(letter) => numbered(letter),
                None => numbered(&text).filter(|_| {
                    is_bold && line.size > 9.5 && line.indent.abs() < 2.0 && line.number.is_none()
                }),
            };
            if let Some((parts, name, title)) = heading.filter(|(parts, ..)| follows(parts, &before)) {
                before = parts;
                let (label, title) = (name.clone(), title.to_string());
                edition.sections.push(Section {
                    label,
                    number: name,
                    title,
                    page: number,
                    ..Section::default()
                });
                open = Some((line.size, line.base));
                continue;
            }
            let Some(section) = edition.sections.last_mut() else {
                // The title of the text stands in front of its first clause.
                ensure!(line.size > 11.0 || is_bold, "page {number}: `{text}` in front of the first clause");
                continue;
            };
            // `Table 5.1: …` stands above the table.
            let of_caption = |rest| [": ", " — "].iter().find_map(|mark| str::split_once(rest, mark));
            let caption = text.strip_prefix("Table ").and_then(of_caption).filter(|_| line.indent > 15.0);
            if let Some((own, title)) =
                caption.filter(|(own, _)| own.split('.').count() == 2 && own.len() < 6)
            {
                let next = page.lines.get(i + 1).map(|next| next.base);
                let area = page
                    .boxes
                    .iter()
                    .find(|area| next.is_some_and(|next| area.top < next && next < area.bottom));
                let is_new = edition.tables.iter().all(|table| table.number != own);
                if is_new {
                    let own = Shown {
                        label: own.into(),
                        number: own.into(),
                        title: title.into(),
                        lines: vec![],
                        areas: vec![],
                    };
                    edition.tables.push(own);
                }
                let table = edition.tables.iter_mut().find(|table| table.number == own).context("a table")?;
                table.areas.extend(area.map(|area| (number, area.clone())));
                let mut line = line.clone();
                line.is_caption = true;
                section.lines.push(line);
                continue;
            }
            let mut line = line.clone();
            // A head of some paragraphs stands alone in its line. That below a number without a title is the word that the clause is about.
            let is_term = section.title.is_empty();
            if is_term {
                section.title = text.clone();
            }
            line.is_head =
                is_bold && !is_term && line.number.is_none() && line.size > 9.5 && line.indent.abs() < 2.0;
            section.lines.push(line);
        }
    }
    Ok(edition)
}

/// The heads of the parts of a clause, which can stand as near below its title as a second line of that.
const PARTS: [&str; 7] =
    ["Synopsis", "Description", "Returns", "Syntax", "Constraints", "Semantics", "Runtime-constraints"];

/// What a line begins with that makes it an item of a list: a dash, a dot, `(3)`, `3.`.
fn marker(line: &Line) -> Option<(&'static str, Option<u32>)> {
    let text = line.text();
    let text = text.trim_start();
    if text.starts_with('—') {
        return Some(("—", None));
    }
    if text.starts_with('•') {
        return Some(("•", None));
    }
    let (kind, rest) = match text.strip_prefix('(') {
        Some(rest) => ("(", rest),
        None => (".", text),
    };
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    let number = rest[..digits].parse().ok().filter(|_| digits < 4)?;
    let end = if kind == "(" { ") " } else { ". " };
    (rest[digits..].starts_with(end) && (kind == "(" || line.indent > 5.0)).then_some((kind, Some(number)))
}

/// A list that is open: its kind, where its marks stand, and the number of its item.
type List = (&'static str, f64, u32);

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Words,
    Code,
    Grammar,
    Formula,
    /// By its page and its place among the boxes of that.
    Table(usize, usize),
}

struct Builder<'a, K> {
    knows: &'a K,
    footnotes: &'a BTreeMap<u32, Vec<Line>>,
    clause: Clause,
    paragraph: u32,
    lists: Vec<List>,
    beside: Option<Beside>,
    notes: u32,
    examples: u32,
    element: Option<String>,
    open: Vec<&'a Line>,
    kind: Kind,
    area: Option<&'a Area>,
    /// The page where the last table ends, and whether a caption stands behind it.
    last_of_table: Option<(usize, bool)>,
}

/// What the lines of each clause are.
pub fn structure(edition: &Edition, pages: &[Page], knows: &impl Fn(&str) -> bool) -> Result<Text> {
    let mut text = Text::default();
    let first = pages.first().and_then(|page| page.lines.first()).map_or(0, |line| line.page);
    let boxes = |page: usize| pages.get(page - first).map_or(&[][..], |page| &page.boxes[..]);
    for section in &edition.sections {
        let clause = Clause {
            label: section.label.clone(),
            number: section.number.clone(),
            depth: section.number.matches('.').count(),
            title: vec![Piece::Words(section.title.clone(), Look::PLAIN)],
            is_informative: section.is_informative,
            at: section.page,
            ..Clause::default()
        };
        let mut builder = Builder {
            knows,
            footnotes: &edition.footnotes,
            clause,
            paragraph: 0,
            lists: vec![],
            beside: None,
            notes: 0,
            examples: 0,
            element: None,
            open: vec![],
            kind: Kind::Words,
            area: None,
            last_of_table: None,
        };
        builder
            .lines(&section.lines, &boxes)
            .with_context(|| format!("in {}, page {}", section.number, section.page))?;
        text.clauses.push(builder.clause);
    }
    // A footnote with two marks stands behind the first one.
    let mut seen = std::collections::BTreeSet::new();
    for clause in &mut text.clauses {
        clause.blocks.retain(|block| match block.beside {
            Some(Beside::Footnote(number)) => seen.insert(number),
            _ => true,
        });
    }
    // What stands below an annex is as informative as it is.
    let mut is_informative = false;
    for clause in &mut text.clauses {
        if clause.depth == 0 {
            is_informative = clause.is_informative;
        }
        clause.is_informative = is_informative;
    }
    text.tables = edition.tables.iter().map(|own| (own.label.clone(), own.number.clone())).collect();
    Ok(text)
}

impl<'a, K: Fn(&str) -> bool> Builder<'a, K> {
    fn lines(&mut self, lines: &'a [Line], boxes: &impl Fn(usize) -> &'a [Area]) -> Result<()> {
        // Which box a line is in, and whether all that stands in that one is code.
        let in_box = |line: &Line| {
            let is_in = |area: &Area| line.base > area.top && line.base < area.bottom + 2.0;
            boxes(line.page).iter().position(is_in).map(|at| (line.page, at))
        };
        let areas: Vec<Option<(usize, usize)>> = lines.iter().map(&in_box).collect();
        let is_code =
            |line: &Line| line.is_all(|look| look.is_code) || line.size < 9.5 && starts_as_code(line);
        let is_listing = |area: (usize, usize)| {
            let mut own =
                lines.iter().zip(&areas).filter(|(_, other)| **other == Some(area)).map(|(line, _)| line);
            boxes(area.0)[area.1].columns.is_empty() && own.all(is_code)
        };
        let mut area_before: Option<(usize, usize)> = None;
        for (i, line) in lines.iter().enumerate() {
            let next = lines.get(i + 1);
            if line.is_head || line.is_caption {
                self.flush()?;
                if line.is_head {
                    self.element = Some(line.text());
                }
                (self.beside, self.lists) = (None, vec![]);
                self.last_of_table = self.last_of_table.map(|(page, _)| (page, true));
                continue;
            }
            let area = areas[i];
            let is_in_rule = self.kind == Kind::Grammar && !self.open.is_empty();
            let kind = match area {
                Some(own) if is_listing(own) => Kind::Code,
                Some((page, own)) => Kind::Table(page, own),
                None if is_rule(line, next) => Kind::Grammar,
                None if is_in_rule && line.indent > 30.0 && line.number.is_none() => Kind::Grammar,
                None if is_code(line) && (line.indent > 5.0 || line.cells.len() > 1) => Kind::Code,
                None if is_formula(line) => Kind::Formula,
                None => Kind::Words,
            };
            let is_small = line.size < 9.5;
            let was_small = self.open.last().is_some_and(|before| before.size < 9.5);
            let is_new = self.open.is_empty()
                || kind != self.kind
                || line.number.is_some()
                || match kind {
                    Kind::Words => self.is_new(line) || is_small != was_small || says_beside(line).is_some(),
                    // A second listing right behind the first one is one of its own.
                    Kind::Code => {
                        area.is_some()
                            && area_before.is_some_and(|own| Some(own) != area && own.0 == line.page)
                    }
                    Kind::Grammar | Kind::Formula | Kind::Table(..) => false,
                };
            area_before = area;
            if is_new {
                self.flush()?;
                self.kind = kind;
                if let Some(number) = line.number {
                    self.paragraph = number;
                    self.lists.clear();
                }
                if kind == Kind::Words {
                    self.beside_of(line);
                    self.item_of(line);
                }
                self.area = match kind {
                    Kind::Table(page, own) => Some(&boxes(page)[own]),
                    _ => None,
                };
            }
            self.open.push(line);
        }
        self.flush()
    }

    /// Notes and examples say by their first word what they are, and go on as long as their letters are small.
    fn beside_of(&mut self, line: &Line) {
        let is_bold = matches!(line.cells.first().and_then(|cell| cell.pieces.first()), Some(Piece::Words(_, look)) if look.is_bold);
        if line.size > 9.5 && is_bold && line.text().starts_with("Forward references") {
            self.beside = Some(Beside::References);
            return;
        }
        if line.size > 9.5 {
            self.beside = None;
            return;
        }
        match says_beside(line) {
            Some(true) => {
                self.notes += 1;
                self.beside = Some(Beside::Note(self.notes));
            }
            Some(false) => {
                self.examples += 1;
                self.beside = Some(Beside::Example(self.examples));
            }
            None => {}
        }
    }

    /// Whether a paragraph or an item begins with a line behind those that are open.
    fn is_new(&self, line: &Line) -> bool {
        let Some(before) = self.open.last() else { return true };
        if marker(line).is_some() && line.indent < 45.0 && !self.goes_on_over(line) {
            return true;
        }
        let gap = line.base - before.base;
        line.page == before.page && gap > 1.28 * 1.2 * line.size.max(before.size)
    }

    /// Whether what looks like the mark of an item is a part of a sentence: it stands where the lines of its paragraph do.
    fn goes_on_over(&self, line: &Line) -> bool {
        let Some(second) = self.open.get(1) else { return false };
        let is_same = (second.indent - line.indent).abs() < 1.0;
        is_same && marker(line).is_some_and(|(kind, _)| kind == "(" || kind == ".")
    }

    /// The place in the lists of a paragraph that begins with a line.
    fn item_of(&mut self, line: &Line) {
        let x = line.indent;
        let Some((kind, number)) = marker(line).filter(|_| x < 45.0) else {
            while self.lists.last().is_some_and(|(_, at, _)| x < at + 6.0) {
                self.lists.pop();
            }
            return;
        };
        while let Some((own, at, _)) = self.lists.last() {
            let is_same = *own == kind && (at - x).abs() < 9.0;
            if is_same || x > at + 9.0 {
                break;
            }
            self.lists.pop();
        }
        match self.lists.last_mut() {
            Some((own, at, last)) if *own == kind && (*at - x).abs() < 9.0 => {
                *last = number.unwrap_or(*last + 1)
            }
            _ => self.lists.push((kind, x, number.unwrap_or(1))),
        }
    }

    fn flush(&mut self) -> Result<()> {
        let lines = std::mem::take(&mut self.open);
        let Some(first) = lines.first() else { return Ok(()) };
        let mut front = String::new();
        let what = match self.kind {
            Kind::Words => {
                let (own, line) = with_front(Stream::of(&lines, self.footnotes, self.knows).whole(false));
                front = own;
                What::Words(line)
            }
            Kind::Formula => What::Formula(Stream::of(&lines, self.footnotes, self.knows).whole(false)),
            Kind::Code => {
                let code = listing(&lines, self.footnotes);
                let is_synopsis = self.element.as_deref() == Some("Synopsis") && self.beside.is_none();
                if is_synopsis { What::Declaration(code) } else { What::Code(code) }
            }
            Kind::Grammar => What::Grammar(rules(&lines)?),
            Kind::Table(..) => {
                let mut table = table(&lines, self.area.context("a table without strokes")?);
                table.shown = Stream::of(&lines, self.footnotes, self.knows).whole(false);
                // One that goes on at the top of the next page shows its heads again, and then its caption, too, or has a row there at once. Another one has a caption, or heads
                // that begin as those before.
                let is_next = self.last_of_table.is_some_and(|(page, _)| page + 1 == first.page);
                let has_caption = self.last_of_table.is_some_and(|(_, has_caption)| has_caption);
                self.last_of_table = lines.last().map(|line| (line.page, false));
                let begins = |own: &Table| own.heads.first().and_then(|row| row.first()).cloned();
                let before = self.clause.blocks.last_mut().filter(|_| is_next);
                if let Some(Block { what: What::Table(own), .. }) = before
                    && (own.heads == table.heads || !has_caption && begins(own) != begins(&table))
                {
                    if own.heads != table.heads {
                        own.rows.append(&mut table.heads);
                    }
                    own.rows.extend(table.rows);
                    push(&mut own.shown, " ", Look::PLAIN);
                    own.shown.extend(table.shown);
                    return Ok(());
                }
                What::Table(table)
            }
        };
        let mark = self.lists.last().map_or("", |(kind, ..)| *kind);
        let is_at_margin = self.lists.is_empty() && first.indent.abs() < 2.0 && self.kind == Kind::Words;
        let begins_big = first.text().chars().next().is_some_and(|c| !c.is_lowercase());
        let is_first = self.clause.blocks.last().is_none_or(|before| before.element != self.element);
        let marks = footnotes_of(&what);
        self.clause.blocks.push(Block {
            paragraph: self.paragraph,
            extra: 0,
            begins: first.number.is_some()
                || is_at_margin && begins_big
                || is_first && self.kind != Kind::Words,
            item: self.lists.iter().map(|(.., number)| *number).collect(),
            mark,
            beside: self.beside,
            front,
            element: self.element.clone(),
            of: None,
            what,
            shown: vec![],
            at: first.page,
        });
        for number in marks {
            let lines = self.footnotes.get(&number).with_context(|| format!("no footnote {number}"))?;
            let lines: Vec<&Line> = lines.iter().collect();
            self.clause.blocks.push(Block {
                paragraph: self.paragraph,
                extra: 0,
                begins: false,
                item: vec![],
                mark: "",
                beside: Some(Beside::Footnote(number)),
                front: String::new(),
                element: self.element.clone(),
                of: None,
                what: What::Words(Stream::of(&lines, self.footnotes, self.knows).whole(false)),
                shown: vec![],
                at: lines.first().map_or(first.page, |line| line.page),
            });
        }
        Ok(())
    }
}

/// The footnotes whose marks stand in a block.
fn footnotes_of(what: &What) -> Vec<u32> {
    let line = match what {
        What::Words(line) | What::Formula(line) | What::Code(line) | What::Declaration(line) => line,
        What::Table(table) => &table.shown,
        _ => return vec![],
    };
    line.iter()
        .filter_map(|piece| if let Piece::Footnote(number) = piece { Some(*number) } else { None })
        .collect()
}

/// Whether a line begins a note, or an example.
fn says_beside(line: &Line) -> Option<bool> {
    if line.size > 9.5 {
        return None;
    }
    let text = line.text();
    let begins =
        |word: &str| text.strip_prefix(word).is_some_and(|rest| rest.is_empty() || rest.starts_with(' '));
    if begins("NOTE") || begins("Note") && text.contains("to entry") {
        return Some(true);
    }
    begins("EXAMPLE").then_some(false)
}

/// Whether a line names a rule of the grammar: one word in italics with a colon, and `one of` behind it where each sign is a way.
fn is_name_of_rule(line: &Line) -> bool {
    let text = line.text();
    let name = text.strip_suffix("one of").unwrap_or(&text).trim_end();
    // `(6.4) token:` in the annex that has all of them once more.
    let name = name.strip_prefix('(').and_then(|rest| rest.split_once(") ")).map_or(name, |(_, name)| name);
    let is_italic = line.cells.iter().flat_map(|cell| &cell.pieces).any(
        |piece| matches!(piece, Piece::Words(words, look) if look.is_italic && !look.is_code && words.contains(':')),
    );
    line.size > 9.5 && is_italic && name.ends_with(':') && !name.contains(' ')
}

/// Whether a rule begins: below its name, further to the right, stands what it can be.
fn is_rule(line: &Line, next: Option<&Line>) -> bool {
    is_name_of_rule(line)
        && next.is_some_and(|next| next.indent > line.indent + 25.0 && next.number.is_none())
}

/// Whether the first letters of a line are code.
fn starts_as_code(line: &Line) -> bool {
    matches!(line.cells.first().and_then(|cell| cell.pieces.first()), Some(Piece::Words(_, look)) if look.is_code)
}

/// Whether a line is a part of a formula on lines of its own.
fn is_formula(line: &Line) -> bool {
    line.indent > 20.0 && line.is_all(|look| look.is_formula) || line.size < 7.9
}

/// The words of a paragraph, and in front of them what says what it is: the mark of its item, `NOTE 1`, `EXAMPLE`.
fn with_front(line: Vec<Piece>) -> (String, Vec<Piece>) {
    let text = plain(&line, &|_| String::new());
    let digits = |text: &str| text.bytes().take_while(u8::is_ascii_digit).count();
    let of_mark = |text: &str| {
        if let Some(mark) = ["—", "•"].iter().find(|mark| text.starts_with(**mark)) {
            return mark.len();
        }
        let (front, rest) = text.strip_prefix('(').map_or((0, text), |rest| (1, rest));
        let count = digits(rest);
        let end = if front == 1 { ") " } else { ". " };
        if (1..4).contains(&count) && rest[count..].starts_with(end) { front + count + 1 } else { 0 }
    };
    let of_beside = |text: &str| {
        let Some(word) = ["NOTE", "EXAMPLE", "Note"].iter().find(|word| text.starts_with(**word)) else {
            return 0;
        };
        let rest = text[word.len()..].trim_start();
        let rest = rest[digits(rest)..].trim_start();
        let rest = if *word == "Note" { rest.strip_prefix("to entry:") } else { Some(rest) };
        rest.map_or(0, |rest| text.len() - rest.len())
    };
    let length = match of_mark(&text) {
        0 => of_beside(&text),
        length => length,
    };
    let mut left = length;
    let mut line = line;
    for piece in &mut line {
        if let Piece::Words(words, _) = piece {
            let own = left.min(words.len());
            words.drain(..own);
            left -= own;
        }
        if left == 0 {
            break;
        }
    }
    line.retain(|piece| !matches!(piece, Piece::Words(words, _) if words.is_empty()));
    (format!("{} ", text[..length].trim_end()).trim_start().to_string(), crate::text::trimmed(line))
}

/// A listing, with the indentation that it shows.
fn listing(lines: &[&Line], notes: &Notes) -> Vec<Piece> {
    let left = lines.iter().map(|line| line.indent).fold(f64::INFINITY, f64::min);
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        if i > 0 {
            push(&mut out, "\n", Look::CODE);
        }
        // A letter of a typewriter is six tenths as wide as it is high.
        let spaces = ((line.indent - left) / (0.6 * line.size)).round().max(0.0) as usize;
        push_code(&mut out, &" ".repeat(spaces));
        for piece in pieces_of(line, notes) {
            match piece {
                Piece::Words(words, look) => push(&mut out, &words, look),
                other => out.push(other),
            }
        }
    }
    out
}

/// Spaces at the beginning of a line of code, which `push` would leave out.
fn push_code(line: &mut Vec<Piece>, spaces: &str) {
    if spaces.is_empty() {
        return;
    }
    match line.last_mut() {
        Some(Piece::Words(own, look)) if look.is_code => own.push_str(spaces),
        _ => line.push(Piece::Words(spaces.to_string(), Look::CODE)),
    }
}

/// The rules of some lines of the grammar.
fn rules(lines: &[&Line]) -> Result<Vec<Rule>> {
    let mut rules: Vec<Rule> = Vec::new();
    // Where the ways of a rule begin.
    let mut left = f64::INFINITY;
    for line in lines {
        let text = line.text();
        if is_name_of_rule(line) {
            let is_one_of = text.ends_with("one of");
            let name = text.trim_end_matches("one of").trim_end().trim_end_matches(':');
            // `(6.4) token` in the annex that has all of them once more.
            let of_annex = name.strip_prefix('(').and_then(|rest| rest.split_once(") "));
            let (place, name) = of_annex.unwrap_or(("", name));
            ensure!(!name.contains(' '), "`{text}` is no rule");
            rules.push(Rule { name: name.trim().into(), is_one_of, place: place.into(), ways: vec![] });
            left = f64::INFINITY;
            continue;
        }
        let rule = rules.last_mut().with_context(|| format!("`{text}` in front of its rule"))?;
        let way = symbols(line)?;
        if rule.is_one_of {
            for symbol in way {
                match symbol {
                    Symbol::Terminal(all) => {
                        rule.ways
                            .extend(all.split_whitespace().map(|one| vec![Symbol::Terminal(one.into())]));
                    }
                    other => rule.ways.push(vec![other]),
                }
            }
            continue;
        }
        if line.indent > left + 30.0 {
            let last = rule.ways.last_mut().context("a way that goes on")?;
            last.extend(way);
            // Words that go on are the same words.
            continue;
        }
        left = left.min(line.indent);
        rule.ways.push(way);
    }
    for way in rules.iter_mut().flat_map(|rule| &mut rule.ways) {
        let mut own: Vec<Symbol> = Vec::new();
        for symbol in way.drain(..) {
            match (own.last_mut(), &symbol) {
                (Some(Symbol::Words(words)), Symbol::Words(next)) => *words += &format!(" {next}"),
                _ => own.push(symbol),
            }
        }
        *way = own;
    }
    Ok(rules)
}

/// The signs of a way: names of rules in italics, signs of the language as code, and words. Where the text begins in words, signs and names between them are a part of what it says.
fn symbols(line: &Line) -> Result<Vec<Symbol>> {
    let mut found: Vec<Symbol> = Vec::new();
    // `AND-expression` isn't set as the other names are.
    let is_name = |words: &str| words.contains('-') && !words.contains(' ');
    let pieces = line.pieces();
    let first = pieces.iter().find_map(|piece| match piece {
        Piece::Words(words, look) if !words.trim().is_empty() => Some((words.trim(), *look)),
        _ => None,
    });
    let in_words = first.is_some_and(|(words, look)| !look.is_code && !look.is_italic && !is_name(words));
    if in_words {
        return Ok(vec![Symbol::Words(line.text())]);
    }
    for piece in pieces {
        let Piece::Words(words, look) = piece else { bail!("something else than words in a rule") };
        let words = words.trim();
        if words.is_empty() {
            continue;
        }
        if look.script < 0 {
            ensure!(words == "opt", "`{words}` below a rule");
            // What is optional is the last name of several.
            let last = found.pop().context("`opt` behind nothing")?;
            found.push(Symbol::Optional(Box::new(last)));
        } else if look.is_code {
            found.push(Symbol::Terminal(words.to_string()));
        } else if look.is_italic || is_name(words) {
            found.extend(words.split_whitespace().map(|name| Symbol::Rule(name.to_string())));
        } else {
            found.push(Symbol::Words(words.to_string()));
        }
    }
    Ok(found)
}

/// A table by its columns and its rows, where the strokes between them say which these are. Without strokes between its rows, a line that begins in the first column
/// begins one.
fn table(lines: &[&Line], area: &Area) -> Table {
    let mut columns: Vec<f64> = area.columns.clone();
    if columns.is_empty() {
        // What begins near each other is in one column.
        let mut lefts: Vec<f64> =
            lines.iter().flat_map(|line| line.cells.iter().map(|cell| cell.left)).collect();
        lefts.sort_by(f64::total_cmp);
        for left in lefts.into_iter().skip(1) {
            if left - columns.last().copied().unwrap_or(area.left + 8.0) > 12.0 {
                columns.push(left - 1.0);
            }
        }
    }
    let count = columns.len() + 1;
    let column = |cell: &Cell| columns.partition_point(|at| *at < cell.left);
    let is_ruled = area.strokes.len() > 1;
    let mut rows: Vec<Vec<Vec<Piece>>> = Vec::new();
    let mut last: Option<(usize, usize)> = None;
    for line in lines {
        let of_strokes = (line.page, area.strokes.partition_point(|at| *at < line.base - 2.0));
        let is_row = last.is_none_or(|last| last != of_strokes)
            || !is_ruled && line.cells.first().is_some_and(|cell| column(cell) == 0);
        last = Some(of_strokes);
        if is_row {
            rows.push(vec![vec![]; count]);
        }
        let Some(row) = rows.last_mut() else { continue };
        for cell in &line.cells {
            let own = &mut row[column(cell)];
            if !own.is_empty() {
                push(own, " ", Look::PLAIN);
            }
            own.extend(cell.pieces.iter().cloned());
        }
    }
    let heads = if area.strokes.is_empty() || rows.len() < 2 { vec![] } else { vec![rows.remove(0)] };
    Table { heads, rows, ..Table::default() }
}
