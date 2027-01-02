//! The tables of a page: their lines as the page has them, and the words of their cells.

use std::fmt;

use crate::line::Line;

/// A table of a page.
#[derive(Clone, Debug)]
pub struct Table {
    /// The line in italics before the table, or without one the heading it stands under: nothing for the title of the
    /// page.
    pub caption: String,
    /// The words of the cells of its first line.
    pub columns: Vec<String>,
    /// Those of the others, without the lines of `---` between them.
    pub rows: Vec<Vec<String>>,
    lines: Vec<Row>,
    /// Words in its first line, before it: `Figure 1| Address | Value |`.
    before: Option<Line>,
    /// Whether it stands in a cell of the table before it.
    pub(crate) is_inside: bool,
}

/// The first column of an example that says where its numbers are, `4/2`, and not what bytes they have.
pub const PLACES: &str = "Offset/length";

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Row {
    /// `| --- | --- |`, most often the second line.
    Rule(String),
    Cells(Vec<Cell>),
}

/// What a cell has, one after the other with `<br>` between them: words, and on one page lines of another table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Cell(Vec<Part>);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Part {
    Words(Line),
    Rows(Vec<Row>),
}

impl Table {
    pub(crate) fn new(caption: String, lines: Vec<Row>) -> Table {
        let words = |row: &Row| match row {
            Row::Cells(cells) => Some(cells.iter().map(Cell::text).collect()),
            Row::Rule(_) => None,
        };
        let mut rows = lines.iter().filter_map(words);
        let columns = rows.next().unwrap_or_default();
        Table { caption, columns, rows: rows.collect(), lines, before: None, is_inside: false }
    }

    /// The same table with words in its first line, which are its caption.
    pub(crate) fn after(self, words: Line) -> Table {
        Table { caption: words.text(), before: Some(words), ..self }
    }

    /// The tables that stand in its cells.
    pub(crate) fn inside(&self) -> Vec<Table> {
        let rows = self.cells().flat_map(|cell| &cell.0).filter_map(|part| match part {
            Part::Rows(rows) => Some(rows.clone()),
            Part::Words(_) => None,
        });
        rows.map(|rows| Table { is_inside: true, ..Table::new(self.caption.clone(), rows) }).collect()
    }

    /// The words of its rows as `rows` has them, without those that stand for a picture.
    pub(crate) fn said(&self) -> Vec<Vec<String>> {
        let rows = self.lines.iter().filter_map(|row| match row {
            Row::Cells(cells) => Some(cells.iter().map(|cell| cell.said()).collect()),
            Row::Rule(_) => None,
        });
        rows.skip(1).collect()
    }

    fn cells(&self) -> impl Iterator<Item = &Cell> {
        self.lines.iter().flat_map(|row| match row {
            Row::Cells(cells) => cells.as_slice(),
            Row::Rule(_) => &[],
        })
    }

    /// Where the links of its cells lead, each with its words.
    pub(crate) fn links(&self) -> Vec<(String, String)> {
        let words = self.cells().flat_map(|cell| &cell.0).filter_map(|part| match part {
            Part::Words(words) => Some(words.links()),
            Part::Rows(_) => None,
        });
        words.flatten().collect()
    }

    /// Its lines, as the page has them.
    pub(crate) fn lines(&self) -> impl Iterator<Item = String> {
        let before = self.before.iter().map(Line::to_string).chain(std::iter::repeat(String::new()));
        self.lines.iter().zip(before).map(|(row, before)| format!("{before}{row}"))
    }

    /// Where a column is, by one of its names.
    pub fn column(&self, names: &[&str]) -> Option<usize> {
        names.iter().find_map(|name| self.columns.iter().position(|column| column == name))
    }
}

impl Row {
    /// The row that a line has: nothing for a line of words. Cells have ` | ` between them, so `X || Y` and `|a|` are words.
    pub fn read(line: &str) -> Option<Row> {
        if Row::is_rule(line) {
            return Some(Row::Rule(line.to_string()));
        }
        let parts: Vec<&str> = line.split("<br>").collect();
        let is_row = |part: &&str| part.starts_with('|');
        let Some(first) = parts[1..].iter().position(is_row).map(|n| n + 1) else {
            let cells = line.strip_prefix("| ")?.strip_suffix(" |")?.split(" | ");
            return Some(Row::Cells(cells.map(|cell| Cell(vec![Part::Words(Line::read(cell))])).collect()));
        };
        // `| a | words<br>| b | c |<br>| --- | --- |<br>| 1 | 2 | |`: a table of two columns in the second cell.
        let last = parts.iter().rposition(is_row).unwrap_or(first);
        let end = line.strip_suffix(" |")?;
        let end: Vec<&str> = end.split("<br>").collect();
        let mut cells: Vec<Cell> = parts[..first]
            .join("<br>")
            .strip_prefix("| ")?
            .split(" | ")
            .map(|cell| Cell(vec![Part::Words(Line::read(cell))]))
            .collect();
        let own = &mut cells.last_mut()?.0;
        own.push(Part::Rows(end[first..=last].iter().map(|line| Row::read(line)).collect::<Option<_>>()?));
        if last + 1 < end.len() {
            own.push(Part::Words(Line::read(&end[last + 1..].join("<br>"))));
        }
        Some(Row::Cells(cells))
    }

    /// `|---|---|`
    pub fn is_rule(line: &str) -> bool {
        line.starts_with('|')
            && line.contains('-')
            && line.bytes().all(|b| matches!(b, b'|' | b'-' | b':' | b' '))
    }
}

impl Cell {
    fn text(&self) -> String {
        self.words(Line::text)
    }

    fn said(&self) -> String {
        self.words(Line::said)
    }

    fn words(&self, of: impl Fn(&Line) -> String) -> String {
        let words = self.0.iter().filter_map(|part| match part {
            Part::Words(words) => Some(of(words)).filter(|words| !words.is_empty()),
            Part::Rows(_) => None,
        });
        words.collect::<Vec<_>>().join(" ")
    }
}

impl fmt::Display for Row {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Row::Rule(line) => f.write_str(line),
            Row::Cells(cells) => {
                let cells: Vec<_> = cells.iter().map(Cell::to_string).collect();
                write!(f, "| {} |", cells.join(" | "))
            }
        }
    }
}

impl fmt::Display for Cell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let parts = self.0.iter().map(|part| match part {
            Part::Words(words) => words.to_string(),
            Part::Rows(rows) => rows.iter().map(Row::to_string).collect::<Vec<_>>().join("<br>"),
        });
        f.write_str(&parts.collect::<Vec<_>>().join("<br>"))
    }
}
