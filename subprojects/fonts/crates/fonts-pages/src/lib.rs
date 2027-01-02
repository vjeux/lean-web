#![forbid(unsafe_code)]
//! The pages of the OpenType specification, `external/opentype/<version>/`, read for their sections and their tables. The pages are not in
//! the repository: `fonts-tables take` writes the rows of their tables into `spec-data/`, and the suites read the pages each time.
//!
//! A page is read whole. What is made of it here is printed back and compared with the file each time, so nothing of a page is lost on
//! the way, no line and no cell. What a reader does not see of the words, `Line::text` leaves out.

mod line;
mod parts;
mod rows;
mod table;

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};

pub use line::Line;
pub use parts::{Part, Said, of_cells, parts, tables_of_their_own};
pub use rows::{descriptions, digits, is_of_tags, structures, values, with_bytes};
pub use table::{PLACES, Table};

use table::Row;

/// A page, by the name of its file.
pub struct Page {
    pub name: String,
    /// Its first heading.
    pub title: String,
    pub sections: Vec<Section>,
    pub tables: Vec<Table>,
    /// The lines between `---` that say where the page is from.
    header: String,
    /// What each line after these ends with: `\r\n` or `\n`, and the last one with nothing.
    ends: Vec<&'static str>,
}

/// What stands between two headings of a page.
#[derive(Default)]
pub struct Section {
    /// Its address in the page, as links have it: nothing for what stands before the first heading.
    pub address: String,
    pub title: String,
    pub blocks: Vec<Block>,
    /// Where its links lead, `gvar`, `chapter2#lookup-table` or `#overview`, each with its words.
    pub links: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Block {
    /// The heading of the section, or of the page.
    Heading(Paragraph),
    /// A paragraph, or an item of a list.
    Text(Paragraph),
    /// An item of a list with numbers.
    Step(Paragraph),
    /// Lines of code, between the two that say so. At the end of a page the second one can be missing.
    Code {
        start: String,
        lines: Vec<String>,
        end: Option<String>,
    },
    Figure(Paragraph),
    /// The line in italics that says what the table after it is.
    Caption(Paragraph),
    /// A table, by its number on the page. One that stands in a cell comes after the one with the cell.
    Table(usize),
    /// A line without words, with the spaces that it has.
    Empty(String),
}

/// The words of a line, and what stands before and after them: `- ` for an item of a list, `3. ` for one with a number, `## ` for a
/// heading, `> ` for a note, and spaces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Paragraph {
    before: String,
    words: Line,
    after: String,
}

impl Paragraph {
    /// What is seen of the words.
    pub fn text(&self) -> String {
        self.words.text()
    }

    fn line(&self) -> String {
        format!("{}{}{}", self.before, self.words, self.after)
    }
}

/// All pages of a version, by their names.
pub fn pages(directory: &Path) -> Result<Vec<Page>> {
    let mut pages = Vec::new();
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    for entry in entries {
        let path = entry?.path();
        let Some(name) = path.file_stem().filter(|_| path.extension().is_some_and(|e| e == "md")) else {
            continue;
        };
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let page = page(&name.to_string_lossy(), &text);
        page.is(&text).with_context(|| format!("{} is not read as it is", path.display()))?;
        pages.push(page);
    }
    pages.sort_by(|a, b| a.name.cmp(&b.name));
    ensure!(!pages.is_empty(), "no pages in {}", directory.display());
    Ok(pages)
}

/// The version of the pages in a directory: its name.
pub fn version(directory: &Path) -> Result<String> {
    Ok(directory.file_name().context("a version has a name")?.to_string_lossy().into_owned())
}

impl Page {
    /// The page printed from what is known of it here.
    pub fn text(&self) -> String {
        let lines = self.sections.iter().flat_map(|section| &section.blocks).flat_map(|block| match block {
            Block::Heading(line)
            | Block::Text(line)
            | Block::Step(line)
            | Block::Figure(line)
            | Block::Caption(line) => vec![line.line()],
            Block::Code { start, lines, end } => {
                [start].into_iter().chain(lines).chain(end).cloned().collect()
            }
            Block::Table(at) if self.tables[*at].is_inside => Vec::new(),
            Block::Table(at) => self.tables[*at].lines().collect(),
            Block::Empty(spaces) => vec![spaces.clone()],
        });
        // A line more than there are would be seen, too.
        let ends = self.ends.iter().copied().chain(std::iter::repeat("\n"));
        lines.zip(ends).fold(self.header.clone(), |text, (line, end)| text + &line + end)
    }

    /// Whether this is all of a page, and exactly as it is there.
    fn is(&self, text: &str) -> Result<()> {
        let printed = self.text();
        let (mut own, mut theirs) = (printed.split_inclusive('\n'), text.split_inclusive('\n'));
        for number in 1.. {
            let lines = (own.next(), theirs.next());
            ensure!(lines.0 == lines.1, "line {number} is {:?}, and printed {:?}", lines.1, lines.0);
            if lines.0.is_none() {
                break;
            }
        }
        Ok(())
    }
}

/// A page from its Markdown.
pub fn page(name: &str, text: &str) -> Page {
    let (header, text) = without_header(text);
    let (lines, ends): (Vec<&str>, Vec<_>) = text.split_inclusive('\n').map(without_end).unzip();
    let mut page = Page {
        name: name.to_string(),
        title: String::new(),
        sections: vec![Section::default()],
        tables: Vec::new(),
        header: header.to_string(),
        ends,
    };
    let mut addresses: BTreeMap<String, usize> = BTreeMap::new();
    // Where a line in italics stands that a table can follow.
    let mut caption: Option<usize> = None;
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        i += 1;
        let own = page.sections.last_mut().expect("there is one from the start");
        if line.trim().is_empty() {
            own.blocks.push(Block::Empty(line.to_string()));
            continue;
        }
        let after_words = after_words(line).filter(|_| lines.get(i).is_some_and(|next| Row::is_rule(next)));
        let start = after_words.map_or(0, |(words, _)| words.len());
        let rows: Vec<Row> =
            std::iter::once(&line[start..]).chain(lines[i..].iter().copied()).map_while(Row::read).collect();
        // A caption that no table follows is a paragraph.
        let said = caption.take();
        if let Some(at) = said.filter(|_| rows.is_empty())
            && let Block::Caption(words) = own.blocks[at].clone()
        {
            own.blocks[at] = Block::Text(words);
        }
        if !rows.is_empty() {
            i += rows.len() - 1;
            let caption = said.and_then(|at| match &own.blocks[at] {
                Block::Caption(words) => words.words.italic(),
                _ => None,
            });
            let table = Table::new(caption.unwrap_or_else(|| own.title.clone()), rows);
            let table = match after_words {
                Some((words, _)) => table.after(Line::read(words)),
                None => table,
            };
            let inside = table.inside();
            for table in std::iter::once(table).chain(inside) {
                own.blocks.push(Block::Table(page.tables.len()));
                own.links.extend(table.links());
                page.tables.push(table);
            }
        } else if line.trim_start().starts_with("```") {
            let start = i;
            i += lines[start..].iter().take_while(|line| !line.trim_start().starts_with("```")).count();
            let code = lines[start..i].iter().map(|line| line.to_string()).collect();
            let end = lines.get(i).map(|line| line.to_string());
            own.blocks.push(Block::Code { start: line.to_string(), lines: code, end });
            i += 1;
        } else {
            let (kind, paragraph) = paragraph(line);
            own.links.extend(paragraph.words.links());
            match kind {
                Kind::Heading(marks) => {
                    let title = paragraph.text();
                    if page.title.is_empty() && marks == 1 {
                        page.title = title;
                        own.blocks.push(Block::Heading(paragraph));
                        continue;
                    }
                    let address = address(&title);
                    let times = addresses.entry(address.clone()).or_default();
                    let address = if *times == 0 { address } else { format!("{address}-{times}") };
                    *times += 1;
                    let blocks = vec![Block::Heading(paragraph)];
                    page.sections.push(Section { address, title, blocks, links: Vec::new() });
                }
                Kind::Step => own.blocks.push(Block::Step(paragraph)),
                Kind::Text if paragraph.words.is_figure() => own.blocks.push(Block::Figure(paragraph)),
                Kind::Text if paragraph.words.italic().is_some() => {
                    caption = Some(own.blocks.len());
                    own.blocks.push(Block::Caption(paragraph));
                }
                Kind::Text => own.blocks.push(Block::Text(paragraph)),
            }
        }
    }
    let own = page.sections.last_mut().expect("there is one from the start");
    if let Some(at) = caption
        && let Block::Caption(words) = own.blocks[at].clone()
    {
        own.blocks[at] = Block::Text(words);
    }
    page
}

/// The words that stand before a table in its first line, and that line of the table: `Figure 1| Address | Value |`.
fn after_words(line: &str) -> Option<(&str, &str)> {
    let start = line.find("| ").filter(|start| *start > 0 && line.ends_with(" |"))?;
    Some(line.split_at(start))
}

/// A line without its end, and that.
fn without_end(line: &str) -> (&str, &'static str) {
    let ends = ["\r\n", "\n"];
    ends.into_iter().find_map(|end| Some((line.strip_suffix(end)?, end))).unwrap_or((line, ""))
}

/// The lines about the page that stand between `---`, and the page.
fn without_header(text: &str) -> (&str, &str) {
    let mut length = 0;
    for (i, line) in text.split_inclusive('\n').enumerate() {
        length += line.len();
        match (i, line.trim_end() == "---") {
            (0, false) => break,
            (1.., true) => return text.split_at(length),
            _ => {}
        }
    }
    ("", text)
}

enum Kind {
    /// With how many `#`.
    Heading(usize),
    /// `3. Apply …`
    Step,
    Text,
}

/// What a line of words is, and its words without the marks before them.
fn paragraph(line: &str) -> (Kind, Paragraph) {
    let end = line.trim_end();
    let marks = end.bytes().take_while(|byte| *byte == b'#').count();
    let (kind, start) = if marks > 0 && end[marks..].starts_with(' ') {
        (Kind::Heading(marks), marks)
    } else {
        // `> ` stands before each line of a note.
        let start = end.len() - end.trim_start_matches([' ', '>']).len();
        let digits = end[start..].bytes().take_while(u8::is_ascii_digit).count();
        match end[start + digits..].starts_with(". ") && digits > 0 {
            true => (Kind::Step, start + digits + 1),
            false => (Kind::Text, end.len() - end[start..].trim_start_matches("- ").len()),
        }
    };
    let start = end.len() - end[start..].trim_start().len();
    let words = Line::read(&end[start..]);
    (kind, Paragraph { before: end[..start].to_string(), words, after: line[end.len()..].to_string() })
}

/// The address that a heading with these words has.
pub fn address(heading: &str) -> String {
    let kept = heading.to_lowercase();
    kept.chars()
        .filter_map(|c| match c {
            ' ' => Some('-'),
            '-' | '_' => Some(c),
            c => c.is_alphanumeric().then_some(c),
        })
        .collect()
}

/// A caption as a part of a case's name.
pub fn words(caption: &str) -> String {
    let word = |c: char| if c.is_whitespace() || c == '/' { '-' } else { c };
    if caption.is_empty() { "table".to_string() } else { caption.chars().map(word).collect() }
}

/// Tables of one kind with their captions, all of which are different: a second one with the same caption has ` (2)`
/// after it, unless its rows are the same.
pub struct Named<R>(pub Vec<Entry<R>>);

pub struct Entry<R> {
    pub name: String,
    pub rows: Vec<R>,
    /// The tables of the page that have it.
    pub tables: Vec<usize>,
}

impl<R> Default for Named<R> {
    fn default() -> Named<R> {
        Named(Vec::new())
    }
}

impl<R: PartialEq> Named<R> {
    /// Add the table number `at` of a page.
    pub fn add(&mut self, name: &str, rows: Vec<R>, at: usize) {
        let mut same = self.0.iter_mut().filter(|known| base(&known.name) == name);
        if let Some(known) = same.by_ref().find(|known| known.rows == rows) {
            known.tables.push(at);
            return;
        }
        let name = match self.0.iter().filter(|known| base(&known.name) == name).count() {
            0 => name.to_string(),
            n => format!("{name} ({})", n + 1).trim_start().to_string(),
        };
        self.0.push(Entry { name, rows, tables: vec![at] });
    }
}

/// A caption without the number of a repetition.
fn base(caption: &str) -> &str {
    let number = caption.rsplit_once(" (").filter(|(_, n)| {
        n.strip_suffix(')').is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    });
    match number {
        Some((base, _)) => base,
        None if caption.starts_with('(') => "",
        None => caption,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: the tables of a page with their captions, and the one that is inside of a cell.
    #[test]
    fn a_page_gives_its_tables() {
        let text = "---\ntitle: x\n---\n# head - Font header table\n\n| Type | Name |\n| --- | --- |\n| uint16 | a |\n\n\
            ## Records\n\n*TableRecord:*\n\n| Type | Name |\n|---|---|\n| Tag | a \\| b |\n\n\
            Another one:\n\n| Mask | Name |\n| :--- | --- |\n| 0x01 | BOLD\u{200b}\\_1 ^a^ |\n\n\
            ### fsType\n\n| Format: | uint16 |\n| --- | --- |\n\
            | Description: | Flags: <br><br>| Bits | Mask |<br>| --- | --- |<br>| 8 | 0x0100 |<br>| 9 | 0x0200 | |\n\
            | Comments: | none |\n";
        let all: Vec<(String, Vec<String>, usize)> =
            page("head", text).tables.into_iter().map(|t| (t.caption, t.columns, t.rows.len())).collect();
        let table = |caption: &str, columns: [&str; 2], rows: usize| {
            (caption.to_string(), columns.map(str::to_string).to_vec(), rows)
        };
        assert_eq!(
            all,
            [
                table("", ["Type", "Name"], 1),
                table("TableRecord", ["Type", "Name"], 1),
                table("Records", ["Mask", "Name"], 1),
                table("fsType", ["Format:", "uint16"], 2),
                table("fsType", ["Bits", "Mask"], 2),
            ]
        );
        assert_eq!(page("head", text).tables[1].rows, [["Tag", "a | b"]]);
        assert_eq!(page("head", text).tables[2].rows, [["0x01", "BOLD_1"]]);
        assert_eq!(page("head", text).tables[3].rows, [["Description:", "Flags:"], ["Comments:", "none"]]);
        assert_eq!(page("head", text).tables[4].rows, [["8", "0x0100"], ["9", "0x0200"]]);
    }

    /// spec 064 FR23: a page prints back byte by byte: its header, its line ends, its spaces, and each cell with all that it has.
    #[test]
    fn a_page_prints_back() {
        let text = "---\ntitle: x\n---\n\n# head - A *table*  \r\n\r\n*Caption*\r\n\r\nNo table.\r\n\n> 1. A step\r\n> - An item \r\n\
            ```c\r\n| a |\r\n\r\n```\r\n\r\n![A picture](images/x.png)\r\n\r\n| | |\r\n| X || Y | |a| | &lt;b |\r\n| -2 | b |\r\n\
            | --- | --- |\r\n| :--- | ---: |\r\nFigure 1| Bits | Mask |\r\n| --- | --- |\r\n| 1 |  |\r\n\
            | Text: | One<br>two<br><br>| Bits | Mask |<br>| --- | --- |<br>| 8 |  |<br>and more |\r\n| a |\r\n\r\n\
            ```\r\nwithout an end";
        for text in [text, &text[..text.len() - 20], "", "\n", "a", "---\n", "# a\n---\nb\n---\n"] {
            assert_eq!(page("head", text).text(), text);
            page("head", text).is(text).expect("a page is itself");
        }
        let tables = page("head", text).tables;
        let captions: Vec<&str> = tables.iter().map(|table| table.caption.as_str()).collect();
        assert_eq!(captions, ["", "Figure 1", "Figure 1"]);
        assert_eq!(tables[0].columns, ["|"]);
        assert_eq!(tables[0].rows, [vec!["X || Y", "|a|", "<b"], vec!["-2", "b"]]);
        assert_eq!(tables[1].rows, [vec!["1", ""], vec!["Text:", "One two and more"], vec!["a"]]);
        assert_eq!(tables[2].rows, [["8", ""]]);
    }

    /// spec 064 FR23: what is not as it is on the page is found, with its line.
    #[test]
    fn a_page_that_is_not_itself_is_found() {
        let text = "# a\n\n| Type | Name |\n| --- | --- |\n| uint16 | *count* |\n";
        for (other, says) in [
            (text.replace("*count*", "count"), "line 5 is"),
            (text.replace(" |\n", " |\r\n"), "line 3 is"),
            (text.replace("| --- | --- |\n", ""), "line 4 is"),
            (text.to_string() + "\n", "line 6 is"),
            (text.trim_end().to_string(), "line 5 is"),
        ] {
            let said = page("a", &other).is(text).expect_err("another page").to_string();
            assert!(said.starts_with(says), "{said}");
        }
    }

    /// spec 064 FR23: two tables under one caption are two, unless they are the same.
    #[test]
    fn captions_are_all_different() {
        let mut named = Named::default();
        for (at, (name, row)) in
            [("A", 1), ("A", 2), ("A", 1), ("", 3), ("", 4), ("A (b)", 5)].into_iter().enumerate()
        {
            named.add(name, vec![row], at);
        }
        let names: Vec<(&str, &[usize])> =
            named.0.iter().map(|entry| (entry.name.as_str(), &entry.tables[..])).collect();
        assert_eq!(names, [("A", &[0, 2][..]), ("A (2)", &[1]), ("", &[3]), ("(2)", &[4]), ("A (b)", &[5])]);
        assert_eq!((words("Bits/s of a"), words("")), ("Bits-s-of-a".to_string(), "table".to_string()));
    }
}
