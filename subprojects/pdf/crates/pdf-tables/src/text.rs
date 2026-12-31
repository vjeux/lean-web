//! The text of ISO 32000-2 as its structure has it, with the corrections made: its clauses with their paragraphs, and its tables with their
//! captions, their rows and cells, and the paragraphs of a cell (spec 070 FR3). Every letter of the file is in one of them.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::structure::{Element, Letter, Part, Script, Tagged};

use crate::errata::{Change, Remarks};
use crate::words::{Word, print, words};

/// A table with all of its parts, for one that goes on over several pages is several in the file.
#[derive(Clone, Debug, Default)]
pub struct Table {
    /// `29` or `D.2`. One without a caption is named by its clause, as `B.2-1` for the first of B.2.
    pub number: String,
    pub caption: String,
    /// The clause that it is in: `7.7.2`.
    pub clause: String,
    pub head: Vec<Cell>,
    pub rows: Vec<Vec<Cell>>,
    /// The page that it begins on, by its number in the file, from 1.
    pub page: usize,
    /// The version that all of its rows came with, where a remark says so and no row.
    pub since: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Cell {
    pub paragraphs: Vec<Paragraph>,
}

#[derive(Clone, Debug, Default)]
pub struct Paragraph {
    pub letters: Vec<Letter>,
    pub form: Form,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Form {
    #[default]
    Text,
    /// An item of a list, or a paragraph of one.
    Item,
    /// What a figure has of letters.
    Figure,
}

impl Paragraph {
    /// Its words, with one space between them.
    pub fn text(&self) -> String {
        text(&self.letters)
    }

    /// Cut it before a word, counted from 1, and give what begins with that.
    fn cut(&mut self, word: usize) -> Option<Paragraph> {
        let count = words(&self.letters).len();
        let is_before = |at: &usize| {
            let (before, rest) = self.letters.split_at(*at);
            words(before).len() + 1 == word && words(rest).len() + word == count + 1
        };
        let at = (1..self.letters.len()).find(is_before)?;
        Some(Paragraph { letters: self.letters.split_off(at), form: self.form })
    }

    /// Whether the next paragraph is the rest of this one, which a page cuts in two: nothing ends here, and nothing begins there.
    fn goes_on(&self, next: &Paragraph) -> bool {
        // Behind these a sentence goes on, whatever comes.
        const LINKS: [&str; 18] = [
            "a", "an", "and", "by", "for", "from", "in", "is", "of", "or", "see", "shall", "the", "to",
            "with", "The", "Table", "Figure",
        ];
        let is_apart = |letter: &&Letter| letter.text.trim().is_empty();
        let last = self.letters.iter().rev().find(|letter| !is_apart(letter));
        let first = next.letters.iter().find(|letter| !is_apart(letter));
        let Some((last, first)) = last.zip(first) else { return false };
        let is_prose = self.form == next.form && self.form != Form::Figure && !last.is_fixed;
        if !is_prose || first.page != last.page + 1 {
            return false;
        }
        let words = words(&self.letters);
        let is_link = |word: &Word| LINKS.contains(&word.text.as_str()) || word.text.ends_with('-');
        let is_in_quotes = words.iter().filter(|word| word.text == "\"").count() % 2 == 1;
        let begins =
            first.text.starts_with(|c: char| c.is_lowercase() || c == '(') && first.is_bold == last.is_bold;
        let is_end = matches!(last.text.as_str(), "." | ":" | ";" | "!" | "?");
        words.last().is_some_and(is_link)
            || is_in_quotes
            || last.text == ","
            || begins && !is_end && !first.is_fixed
    }
}

/// Put paragraphs behind others, the rest of one that a page cuts in two into that. A few pages are named where no word says that one goes on.
fn append(before: &mut Vec<Paragraph>, more: impl IntoIterator<Item = Paragraph>, pages: &BTreeSet<usize>) {
    let is_cut = |last: &Paragraph, next: &Paragraph| {
        let page = |paragraph: &Paragraph| paragraph.letters.first().map(|letter| letter.page + 1);
        let end = last.letters.last().map(|letter| letter.page + 1);
        end.is_some_and(|end| pages.contains(&end) && page(next) == Some(end + 1))
    };
    for next in more {
        match before.last_mut().filter(|last| last.goes_on(&next) || is_cut(last, &next)) {
            Some(last) => last.letters.extend(next.letters),
            None => before.push(next),
        }
    }
}

impl Cell {
    pub fn text(&self) -> String {
        self.paragraphs.iter().map(Paragraph::text).collect::<Vec<_>>().join("\n")
    }

    /// One with these words, which a remark says.
    fn of(words: &str, object: u32) -> Cell {
        let letter = |c: char| Letter {
            text: c.to_string(),
            page: 0,
            glyph: 0,
            is_bold: false,
            is_italic: false,
            is_fixed: false,
            script: Script::No,
            is_first: false,
            edit: Some(object),
        };
        let paragraph = Paragraph { letters: words.chars().map(letter).collect(), form: Form::Text };
        Cell { paragraphs: vec![paragraph] }
    }
}

fn text(letters: &[Letter]) -> String {
    print(&words(letters))
}

/// What stands between two headings, but for its tables.
#[derive(Clone, Debug, Default)]
pub struct Section {
    /// `7.7.2`; nothing for one without a number, such as the foreword, and for a page of corrections.
    pub clause: String,
    pub title: Vec<Letter>,
    pub paragraphs: Vec<Paragraph>,
}

/// All of the text.
#[derive(Clone, Debug, Default)]
pub struct Whole {
    /// In the order of their numbers.
    pub tables: Vec<Table>,
    /// In the order of the text.
    pub sections: Vec<Section>,
    /// The pages behind the text, each under its heading. Of what they say of tables, the tables have it.
    pub corrections: Vec<Section>,
}

/// What a page behind the text says of the table that comes next.
#[derive(Clone, Debug, PartialEq)]
enum Order {
    New,
    Replaces(String),
    Appends(String),
}

struct Reader<'a> {
    tagged: &'a Tagged,
    remarks: &'a Remarks,
    clause: String,
    whole: Whole,
    /// The table that the next part belongs to, and the one before it that has a caption.
    at: Option<usize>,
    named: Option<usize>,
    /// Only on the pages behind the text, which have corrections: what comes next, and the clause that it is for.
    order: Option<Order>,
    of_order: Option<String>,
    /// The letters that are read and that nothing of the text has: captions, the head that a table has again on its next page, and rows in
    /// whose place others stand.
    aside: BTreeSet<Place>,
    /// The tables that have another head where they go on.
    other_heads: BTreeSet<String>,
}

/// Where a letter stands: its page, the glyph there, and the correction that it is from.
type Place = (usize, usize, Option<u32>);

/// Read the whole of the text.
pub fn read(tagged: &Tagged, remarks: &Remarks) -> Result<Whole> {
    let mut reader = Reader {
        tagged,
        remarks,
        clause: String::new(),
        whole: Whole { sections: vec![Section::default()], ..Whole::default() },
        at: None,
        named: None,
        order: None,
        of_order: None,
        aside: BTreeSet::new(),
        other_heads: BTreeSet::new(),
    };
    reader.parts_of(&tagged.root, Form::Text)?;
    reader.has_every_letter()?;
    let (own, listed) = (&reader.other_heads, &remarks.heads);
    ensure!(
        own == listed,
        "the tables {own:?} have another head where they go on, and errata.txt has {listed:?}"
    );
    let mut whole = reader.whole;
    let found = &mut whole.tables;
    ensure!(!found.is_empty(), "no tables");
    for change in &remarks.changes {
        let of = |found: &[Table], number: &str| {
            found
                .iter()
                .position(|table| table.number == number)
                .with_context(|| format!("there is no table {number}"))
        };
        match change {
            Change::Row { table, behind, cells, object } => {
                let table = of(found, table)?;
                let rows = &mut found[table].rows;
                let at = match behind {
                    Some(key) => {
                        let is = |row: &Vec<Cell>| row.first().is_some_and(|cell| cell.text() == *key);
                        1 + rows.iter().position(is).with_context(|| format!("there is no row {key}"))?
                    }
                    None => rows.len(),
                };
                rows.insert(at, cells.iter().map(|words| Cell::of(words, *object)).collect());
            }
            Change::Since { table, version } => {
                let table = of(found, table)?;
                found[table].since = Some(version.clone());
            }
            Change::Clause { table, clause } => {
                let table = of(found, table)?;
                found[table].clause.clone_from(clause);
            }
            Change::Cut { table, at: [row, cell, paragraph, word] } => {
                let table = of(found, table)?;
                let cell = cell_at(&mut found[table], *row, *cell)?;
                let own = cell.paragraphs.get_mut(paragraph.wrapping_sub(1)).context("no such paragraph")?;
                let rest = own.cut(*word).context("no such word")?;
                cell.paragraphs.insert(*paragraph, rest);
            }
            Change::Rest { table, from, of: whole } => {
                let table = of(found, table)?;
                let own = &mut cell_at(&mut found[table], from[0], from[1])?.paragraphs;
                let mut rest = std::mem::take(own).into_iter();
                let first = rest.next().context("the rest of a cell is empty")?;
                let whole = &mut cell_at(&mut found[table], whole[0], whole[1])?.paragraphs;
                whole
                    .last_mut()
                    .context("nothing stands in front of the rest")?
                    .letters
                    .extend(first.letters);
                whole.extend(rest);
            }
            Change::Torn { table, row, rows } => {
                let at = of(found, table)?;
                let why = || format!("table {table} has no such row {row}");
                let whole = &found[at].rows.get(row.wrapping_sub(1)).with_context(why)?;
                let count: usize = whole.iter().map(|cell| cell.paragraphs.len()).sum();
                let used: BTreeSet<_> = rows.iter().flatten().flatten().collect();
                ensure!(used.len() == count, "row {row} of table {table} has {count} paragraphs");
                let of_a_cell = |place: &Option<(usize, usize)>| {
                    let Some((cell, paragraph)) = place else { return Ok(Cell::default()) };
                    let cell = whole.get(cell.wrapping_sub(1)).with_context(why)?;
                    let paragraph = cell.paragraphs.get(paragraph.wrapping_sub(1)).with_context(why)?;
                    Ok(Cell { paragraphs: vec![paragraph.clone()] })
                };
                let rows = rows.iter().map(|row| row.iter().map(of_a_cell).collect());
                let rows = rows.collect::<Result<Vec<Vec<Cell>>>>()?;
                found[at].rows.splice(row - 1..*row, rows);
            }
        }
    }
    // One without a caption is named by its clause. Those of the pages behind the text are in none.
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    for table in found.iter_mut().filter(|table| table.number.is_empty() && table.page > 0) {
        let count = count.entry(table.clause.clone()).or_default();
        *count += 1;
        table.number = format!("{}-{count}", table.clause);
    }
    found.sort_by_key(|table| order(&table.number));
    Ok(whole)
}

/// What stands in one line with others and is no paragraph of its own.
fn is_inline(part: &Part) -> bool {
    !matches!(part, Part::Element(one) if !matches!(one.kind.as_str(), "Span" | "Link" | "Annot"))
}

/// `125a` comes behind `125`, and those of the annexes behind all others. One without a number comes first.
fn order(number: &str) -> (String, u32, String) {
    let (annex, number) = number.rsplit_once('.').unwrap_or(("", number));
    let digits = number.len() - number.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    (annex.to_string(), number[..digits].parse().unwrap_or(0), number[digits..].to_string())
}

impl Reader<'_> {
    /// Read the parts of an element, one after the other. Some have a table or a list in the middle of a paragraph.
    fn parts_of(&mut self, element: &Element, form: Form) -> Result<()> {
        for run in element.parts.chunk_by(|a, b| is_inline(a) && is_inline(b)) {
            match run {
                [Part::Element(one)] if !is_inline(&run[0]) => match one.kind.as_str() {
                    "Table" => self.table(one)?,
                    "LI" => self.parts_of(one, Form::Item)?,
                    "Figure" => self.parts_of(one, Form::Figure)?,
                    _ => self.parts_of(one, form)?,
                },
                _ => self.block(&element.kind, self.tagged.letters_of(run, true), form)?,
            }
        }
        Ok(())
    }

    /// Whether every letter of the file is in what was read of it, and every correction.
    fn has_every_letter(&self) -> Result<()> {
        let Whole { tables, sections, corrections } = &self.whole;
        let cells = tables.iter().flat_map(|table| table.head.iter().chain(table.rows.iter().flatten()));
        let sections = || sections.iter().chain(corrections);
        let own = sections().flat_map(|section| &section.paragraphs);
        let paragraphs = cells.flat_map(|cell| &cell.paragraphs).chain(own);
        let letters = paragraphs.flat_map(|paragraph| &paragraph.letters);
        let mut known = self.aside.clone();
        known.extend(letters.chain(sections().flat_map(|section| &section.title)).map(place));
        let mut lost = BTreeSet::new();
        for letter in self.tagged.letters(&self.tagged.root, true) {
            if !known.contains(&place(&letter)) && !letter.text.trim().is_empty() {
                lost.insert((letter.page + 1, letter.edit));
            }
        }
        ensure!(lost.is_empty(), "letters of these pages are in nothing that was read: {lost:?}");
        let is_there =
            |edit: &&pdf_text::edits::Edit| known.iter().any(|(.., own)| *own == Some(edit.object));
        let edits = self.tagged.edits.iter().filter(|edit| !edit.words().trim().is_empty());
        let lost: Vec<u32> = edits.filter(|edit| !is_there(edit)).map(|edit| edit.object).collect();
        ensure!(lost.is_empty(), "these corrections are in nothing that was read: {lost:?}");
        Ok(())
    }

    /// Letters that nothing of the text has, and why is said at `aside`.
    fn leave(&mut self, letters: &[Letter]) {
        self.aside.extend(letters.iter().map(place));
    }

    fn leave_cells(&mut self, cells: &[Cell]) {
        cells.iter().flat_map(|cell| &cell.paragraphs).for_each(|paragraph| self.leave(&paragraph.letters));
    }

    fn block(&mut self, kind: &str, letters: Vec<Letter>, form: Form) -> Result<()> {
        let text = text(&letters);
        if matches!(kind, "H1" | "H2" | "H3" | "H4" | "H5" | "H6") {
            let is_correction = text.starts_with("Issue #");
            let clause = clause(&text);
            if is_correction {
                self.order = Some(Order::New);
                (self.at, self.named) = (None, None);
            } else if let Some(clause) = &clause {
                self.clause.clone_from(clause);
            }
            let is_behind = self.order.is_some();
            let Whole { sections, corrections, .. } = &mut self.whole;
            // A heading that a page of corrections puts into the text is a part of what it says.
            match corrections.last_mut().filter(|_| is_behind && !is_correction) {
                Some(section) => section.paragraphs.push(Paragraph { letters, form }),
                None => {
                    let clause = clause.unwrap_or_default();
                    let section = Section { clause, title: letters, paragraphs: Vec::new() };
                    if is_behind { corrections } else { sections }.push(section);
                }
            }
            return Ok(());
        }
        if self.order.is_some()
            && let Some(order) = said(&text)
        {
            let clause = text.split_once("subclause ").and_then(|(_, rest)| rest.split(' ').next());
            self.of_order = clause.map(str::to_string);
            self.order = Some(order);
        }
        let Some((number, caption)) = caption(&text) else {
            let pages = &self.remarks.goes_on;
            let Whole { sections, corrections, .. } = &mut self.whole;
            let own = if self.order.is_some() { corrections } else { sections };
            if let Some(section) = own.last_mut() {
                let all = paragraphs(letters).into_iter();
                append(&mut section.paragraphs, all.map(|letters| Paragraph { letters, form }), pages);
            }
            return Ok(());
        };
        self.leave(&letters);
        let old = self.whole.tables.iter().position(|table| table.number == number);
        let is = |own: &str| *own == number;
        let at = match (old, &self.order) {
            (None, None | Some(Order::New)) => {
                // One of a page behind the text is in the clause that the page names, or in that of the table that it comes behind.
                let before = number.trim_end_matches(|c: char| c.is_ascii_lowercase());
                let before =
                    self.whole.tables.iter().find(|table| table.number == before && self.order.is_some());
                let named = self.of_order.take().or_else(|| before.map(|table| table.clause.clone()));
                let clause = named.unwrap_or_else(|| self.clause.clone());
                let page = letters.first().map_or(0, |letter| letter.page + 1);
                self.whole.tables.push(Table { number, caption, clause, page, ..Table::default() });
                self.whole.tables.len() - 1
            }
            (Some(old), Some(Order::Replaces(own))) if is(own) => {
                let head = std::mem::take(&mut self.whole.tables[old].head);
                let rows = std::mem::take(&mut self.whole.tables[old].rows);
                self.leave_cells(&head);
                rows.iter().for_each(|row| self.leave_cells(row));
                old
            }
            (Some(old), Some(Order::Appends(own))) if is(own) => old,
            _ => bail!("the table {number} is there twice"),
        };
        (self.at, self.named) = (Some(at), Some(at));
        Ok(())
    }

    fn table(&mut self, element: &Element) -> Result<()> {
        let (head, rows) = self.parts(element);
        let begins = |cells: &[Cell]| cells.iter().take(2).map(Cell::text).collect::<Vec<_>>();
        ensure!(self.at.is_some() || self.order.is_some(), "a table stands in front of every caption");
        let is_new = |table: &Table| table.head.is_empty() && table.rows.is_empty();
        let is_same = |table: &Table| table.head.len() == head.len() && begins(&table.head) == begins(&head);
        let of = [self.at, self.named]
            .into_iter()
            .flatten()
            .find(|at| is_new(&self.whole.tables[*at]) || is_same(&self.whole.tables[*at]));
        let at = match of {
            Some(at) if is_new(&self.whole.tables[at]) => {
                (self.whole.tables[at].head, self.whole.tables[at].rows) = (head, rows);
                at
            }
            Some(at) => {
                let (own, number) =
                    (texts(&self.whole.tables[at].head), self.whole.tables[at].number.clone());
                if own != texts(&head) {
                    self.other_heads.insert(number);
                }
                self.leave_cells(&head);
                go_on(&mut self.whole.tables[at], rows, &self.remarks.goes_on);
                at
            }
            None if self.rest(&head, &rows) => return Ok(()),
            None => {
                let page = self.at.map_or(0, |at| self.whole.tables[at].page);
                self.whole.tables.push(Table {
                    head,
                    rows,
                    page,
                    clause: self.clause.clone(),
                    ..Table::default()
                });
                self.whole.tables.len() - 1
            }
        };
        // A table that is a part of a cell in the file has its own rows, and the outer one goes on behind it.
        for cell in element.below(&["TD", "TH"]).into_iter().filter(|cell| has_table(cell)) {
            self.tables_of(cell)?;
        }
        // One that the file has as a single paragraph, without its cells.
        for cell in element.below(&["TD", "TH"]).into_iter().filter(|cell| !has_table(cell)) {
            let letters = self.tagged.letters(cell, true);
            if is_whole_table(&text(&letters)) {
                let table = self.by_places(&letters)?;
                self.leave(&letters);
                self.whole.tables.push(table);
            }
        }
        self.at = Some(at);
        if !self.whole.tables[at].number.is_empty() {
            self.named = Some(at);
        }
        Ok(())
    }

    /// The tables in a cell, with their captions.
    fn tables_of(&mut self, element: &Element) -> Result<()> {
        for run in element.parts.chunk_by(|a, b| is_inline(a) && is_inline(b)) {
            match run {
                [Part::Element(one)] if one.kind == "Table" => self.table(one)?,
                [Part::Element(one)] if !is_inline(&run[0]) => self.tables_of(one)?,
                _ => {
                    let letters = self.tagged.letters_of(run, true);
                    if caption(&text(&letters)).is_some() {
                        self.block(&element.kind, letters, Form::Text)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether this is no table and only what a cell has on the next page, and the cell has that now.
    fn rest(&mut self, head: &[Cell], rows: &[Vec<Cell>]) -> bool {
        let ([], [row], Some(named)) = (head, rows, self.named) else { return false };
        let [cell] = row.as_slice() else { return false };
        let last = self.whole.tables[named]
            .rows
            .iter_mut()
            .rev()
            .filter_map(|row| row.last_mut())
            .find(|cell| cell.paragraphs.is_empty());
        let Some(last) = last else { return false };
        last.paragraphs.clone_from(&cell.paragraphs);
        true
    }

    /// A table by where its letters stand: the columns begin where the words of its head do, and a row where something is in the first one.
    fn by_places(&self, letters: &[Letter]) -> Result<Table> {
        let mut lines: Vec<Vec<Letter>> = Vec::new();
        let mut base = f64::MIN;
        for letter in letters {
            let glyph = self.tagged.glyph(letter);
            if (glyph.base - base).abs() > 0.7 * glyph.size {
                lines.push(Vec::new());
                base = glyph.base;
            }
            if let Some(line) = lines.last_mut() {
                line.push(letter.clone());
            }
        }
        let head =
            lines.iter().position(|line| text(line).starts_with("Key ")).context("a table without a head")?;
        let (number, caption) =
            caption(&text(&lines[..head].concat())).context("a table without a caption")?;
        let left = |letter: &Letter| self.tagged.glyph(letter).left;
        let mut columns: Vec<f64> = Vec::new();
        let mut is_word = false;
        for letter in &lines[head] {
            let is_space = letter.text.trim().is_empty();
            if !is_space && !is_word {
                columns.push(left(letter));
            }
            is_word = !is_space;
        }
        let mut rows: Vec<Vec<Vec<Letter>>> = Vec::new();
        for line in &lines[head..] {
            let mut cells = vec![Vec::new(); columns.len()];
            for letter in line {
                let column = columns.iter().rposition(|from| left(letter) > from - 1.0).unwrap_or(0);
                cells[column].push(letter.clone());
            }
            match rows.last_mut().filter(|_| text(&cells[0]).is_empty()) {
                Some(row) => row.iter_mut().zip(cells).for_each(|(cell, more)| cell.extend(more)),
                None => rows.push(cells),
            }
        }
        let cell = |letters| Cell { paragraphs: vec![Paragraph { letters, form: Form::Text }] };
        let mut rows = rows.into_iter().map(|row| row.into_iter().map(cell).collect());
        let page = letters.first().map_or(0, |letter| letter.page + 1);
        let head = rows.next().context("a table without a head")?;
        Ok(Table {
            number,
            caption,
            clause: self.clause.clone(),
            head,
            rows: rows.collect(),
            page,
            since: None,
        })
    }

    /// The cells of the head and the rows.
    fn parts(&self, table: &Element) -> (Vec<Cell>, Vec<Vec<Cell>>) {
        let mut head = Vec::new();
        let mut rows = Vec::new();
        let mut row = |element: &Element, is_head: bool| {
            let cells = element.elements().filter(|cell| matches!(cell.kind.as_str(), "TH" | "TD"));
            let cells: Vec<Cell> = cells.map(|one| self.cell(one)).collect();
            if is_head && head.is_empty() { head = cells } else { rows.push(cells) }
        };
        for part in table.elements() {
            match part.kind.as_str() {
                "TR" => row(part, false),
                "THead" => part.elements().for_each(|one| row(one, true)),
                _ => part.elements().filter(|one| one.kind == "TR").for_each(|one| row(one, false)),
            }
        }
        (head, rows)
    }

    fn cell(&self, element: &Element) -> Cell {
        let mut cell = Cell::default();
        self.paragraphs(element, Form::Text, &mut cell.paragraphs);
        let has_table = has_table(element);
        cell.paragraphs.retain(|paragraph| {
            let text = paragraph.text();
            !(has_table && caption(&text).is_some() || is_whole_table(&text))
        });
        cell
    }

    /// The paragraphs of a cell. The rows of a table in it are not its words.
    fn paragraphs(&self, element: &Element, form: Form, found: &mut Vec<Paragraph>) {
        for run in element.parts.chunk_by(|a, b| is_inline(a) && is_inline(b)) {
            match run {
                [Part::Element(one)] if !is_inline(&run[0]) => match one.kind.as_str() {
                    "Table" => {}
                    "LI" => self.paragraphs(one, Form::Item, found),
                    "Figure" => self.paragraphs(one, Form::Figure, found),
                    _ => self.paragraphs(one, form, found),
                },
                _ => {
                    let all = paragraphs(self.tagged.letters_of(run, true)).into_iter();
                    found.extend(all.map(|letters| Paragraph { letters, form }));
                }
            }
        }
    }
}

fn place(letter: &Letter) -> Place {
    (letter.page, letter.glyph, letter.edit)
}

fn texts(cells: &[Cell]) -> Vec<String> {
    cells.iter().map(Cell::text).collect()
}

/// Whether a paragraph is a table of entries with its caption and its head.
fn is_whole_table(text: &str) -> bool {
    caption(text).is_some_and(|(_, caption)| caption.contains("Key Type Value"))
}

/// Whether an element has a table in it.
fn has_table(element: &Element) -> bool {
    !element.below(&["Table"]).is_empty()
}

/// A cell by its row and its place in that, both from 1.
fn cell_at(table: &mut Table, row: usize, cell: usize) -> Result<&mut Cell> {
    let cells = table.rows.get_mut(row.wrapping_sub(1));
    cells.and_then(|cells| cells.get_mut(cell.wrapping_sub(1))).context("no such cell")
}

/// The next rows of a table. The rest of a row that began on the page before has no key.
fn go_on(table: &mut Table, rows: Vec<Vec<Cell>>, pages: &BTreeSet<usize>) {
    for mut row in rows {
        let is_rest = row.len() > 1
            && row.len() == table.head.len()
            && row.iter().take(2).all(|cell| cell.text().is_empty());
        match table.rows.last_mut().filter(|before| is_rest && before.len() == row.len()) {
            Some(before) => {
                for (cell, more) in before.iter_mut().zip(&mut row) {
                    append(&mut cell.paragraphs, std::mem::take(&mut more.paragraphs), pages);
                }
            }
            None => table.rows.push(row),
        }
    }
}

/// The paragraphs of some letters: a correction can have several, with an empty line between them.
fn paragraphs(letters: Vec<Letter>) -> Vec<Vec<Letter>> {
    let mut found: Vec<Vec<Letter>> = vec![Vec::new()];
    let mut gap = 0;
    for letter in letters {
        let is_space = letter.text.trim().is_empty();
        gap = if letter.text == "\n" {
            gap + 1
        } else if is_space {
            gap
        } else {
            0
        };
        if gap == 2 && found.last().is_some_and(|last| !last.is_empty()) {
            found.push(Vec::new());
        }
        if let Some(last) = found.last_mut().filter(|last| !(is_space && last.is_empty())) {
            last.push(letter);
        }
    }
    found.retain(|one| one.iter().any(|letter| !letter.text.trim().is_empty()));
    found
}

/// `7.7.2 …` or `Annex A …`: the number of a clause.
fn clause(heading: &str) -> Option<String> {
    let mut words = heading.split(' ');
    let first = words.next()?;
    if first == "Annex" {
        return Some(words.next()?.to_string());
    }
    let mut parts = first.split('.');
    let is_annex = |part: &str| part.len() == 1 && part.starts_with(|c: char| c.is_ascii_uppercase());
    let is_number = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    let begins = parts.next().is_some_and(|part| is_number(part) || is_annex(part) && first.contains('.'));
    (begins && parts.all(is_number)).then(|| first.to_string())
}

/// `Table 29 — …`, `Table Annex L.1 — …`: the number and what is behind it.
fn caption(text: &str) -> Option<(String, String)> {
    let rest = text.strip_prefix("Table ")?;
    let rest = rest.strip_prefix("Annex ").unwrap_or(rest);
    let (number, rest) = rest.split_once(' ')?;
    let caption = rest.strip_prefix(['—', '–', '-'])?;
    let digits = number.trim_start_matches(|c: char| c.is_ascii_uppercase()).trim_start_matches('.');
    let is_number =
        digits.trim_end_matches(|c: char| c.is_ascii_lowercase()).bytes().all(|b| b.is_ascii_digit());
    (is_number && digits.starts_with(|c: char| c.is_ascii_digit()))
        .then(|| (number.to_string(), caption.trim().to_string()))
}

/// `Replace Table 377 …`, or `Append` or `Add` new rows to one.
fn said(text: &str) -> Option<Order> {
    let number = |text: &str| Some(text.split_once("Table ")?.1.split([' ', ':']).next()?.to_string());
    let rows = |text: &str| text.split_once("Table ").is_some_and(|(before, _)| before.contains(" new row"));
    match text.split(' ').next()? {
        "Replace" if text.starts_with("Replace Table ") => Some(Order::Replaces(number(text)?)),
        "Append" | "Add" if rows(text) => Some(Order::Appends(number(text)?)),
        "Append" | "Add" | "Insert" | "Replace" | "Change" | "Move" | "Update" => Some(Order::New),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR3: captions and headings are known by their numbers, and a sentence that names a table is none.
    #[test]
    fn captions_and_headings_have_numbers() {
        let of = |text: &str| caption(text).map(|(number, _)| number);
        assert_eq!(of("Table 29 — Keys").as_deref(), Some("29"));
        assert_eq!(of("Table 125a - More keys").as_deref(), Some("125a"));
        assert_eq!(of("Table D.2 – Letters").as_deref(), Some("D.2"));
        assert_eq!(of("Table Annex D.2 — Letters").as_deref(), Some("D.2"));
        assert_eq!(of("Table 29 shows the keys."), None);
        assert_eq!(clause("7.7.2 Keys").as_deref(), Some("7.7.2"));
        assert_eq!(clause("Annex D More").as_deref(), Some("D"));
        assert_eq!(clause("D.2 Letters").as_deref(), Some("D.2"));
        assert_eq!(clause("Keys and values"), None);
        assert_eq!(clause("A key"), None);
    }

    /// spec 070 FR3: a page behind the text says whether its table takes the place of another, or has more rows of it.
    #[test]
    fn pages_of_corrections_say_what_they_do() {
        assert_eq!(said("Replace Table 377 by this:"), Some(Order::Replaces("377".into())));
        assert_eq!(said("Append a new row to Table 24:"), Some(Order::Appends("24".into())));
        assert_eq!(said("Insert this table below Table 323:"), Some(Order::New));
        assert_eq!(said("A page has these."), None);
    }

    /// spec 070 FR3: tables stand in the order of their numbers, those of the annexes behind them.
    #[test]
    fn tables_are_in_order() {
        let mut numbers = ["D.10", "126", "125a", "D.2", "125", "9"];
        numbers.sort_by_key(|number| order(number));
        assert_eq!(numbers, ["9", "125", "125a", "126", "D.2", "D.10"]);
    }

    /// spec 070 FR3: the rest of a row that a page cuts in two belongs to it, and an empty line in a correction ends a paragraph.
    #[test]
    fn rows_go_on_over_pages() {
        let row = |cells: [&str; 3]| {
            cells.map(|words| if words.is_empty() { Cell::default() } else { Cell::of(words, 1) }).to_vec()
        };
        let mut table = Table {
            head: row(["Key", "Type", "Value"]),
            rows: vec![row(["A", "name", "one"])],
            ..Table::default()
        };
        go_on(&mut table, vec![row(["", "", "two"]), row(["B", "name", "three"])], &BTreeSet::new());
        assert_eq!(table.rows.len(), 2);
        assert_eq!(table.rows[0][2].text(), "one\ntwo");
        let letters = Cell::of("one\n\ntwo\nthree", 1).paragraphs.remove(0).letters;
        assert_eq!(
            paragraphs(letters).iter().map(|letters| text(letters)).collect::<Vec<_>>(),
            ["one", "two three"]
        );
    }
}
