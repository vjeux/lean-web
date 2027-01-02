//! A PDF as a document: its lines without the headers and footers of the pages, in blocks, by the sections that they are in.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use rfc_text::sections::{Number, numbered, words};

use crate::content::{Reading, Shown};
use crate::file::File;
use crate::lines::{Line, line, rows, with_what_is_left};
use crate::names::Names;
use crate::object::{Dictionary, Object};

/// A line with its page, from 1.
#[derive(Clone, Debug, PartialEq)]
pub struct Placed {
    pub line: Line,
    pub page: usize,
}

/// Lines that belong together: a paragraph, an item of a list, a formula, a production, a row of a table.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Block {
    pub lines: Vec<Placed>,
}

impl Block {
    pub fn text(&self) -> String {
        self.lines.iter().map(|placed| placed.line.text()).collect::<Vec<_>>().join("\n")
    }

    pub fn left(&self) -> f64 {
        self.lines.iter().map(|placed| placed.line.left()).fold(f64::MAX, f64::min)
    }
}

/// A section, or a clause of one paragraph as the ITU has them, up to the next one.
#[derive(Clone, Debug, Default)]
pub struct Section {
    /// Its number, or for one that has none, its title.
    pub name: String,
    pub number: Option<Number>,
    /// Nothing where the number stands before the text itself: `8.2.1   Every key shall be a number.`
    pub title: String,
    pub page: usize,
    /// The lines of its heading.
    pub heading: Vec<Placed>,
    pub blocks: Vec<Block>,
}

#[derive(Clone, Debug, Default)]
pub struct Document {
    pub sections: Vec<Section>,
    /// What stands before the first heading.
    pub front: Vec<Block>,
    /// The entries of the file's outline and of its own table of contents that have a number, and that no heading was found for.
    pub missing: Vec<String>,
    /// The lines that begin with a number as a heading does, by the page, and that are none.
    pub passed_over: Vec<(usize, String)>,
    /// The headers and footers that the file does not mark.
    pub edges: Vec<Placed>,
    /// Glyphs of which nobody knows the character, by their font and code.
    pub unknown: BTreeMap<(String, u32), usize>,
    /// What a page draws among its letters and no line has, by the page and where it is: a stroke of a sign that nothing reads.
    pub unread: Vec<(usize, f64, f64)>,
    /// Every word of the text that stands in one line, each with its hyphens too: `well`, `known`, `well-known`.
    pub(crate) words: BTreeSet<String>,
}

impl Document {
    pub fn read(bytes: Vec<u8>, names: &Names) -> Result<Document> {
        Document::read_without(bytes, names, |_, _| Ok(()))
    }

    /// The same for whoever has a reader of drawings: before the lines of a page are made, `take` gets it by its number, from 1, and takes away what is
    /// no text.
    pub fn read_without(
        bytes: Vec<u8>,
        names: &Names,
        take: impl FnMut(usize, &mut Shown) -> Result<()>,
    ) -> Result<Document> {
        Document::read_pages(bytes, names, false, take)
    }

    /// A text whose pages are pictures, by the letters that a program has read from these: they stand behind each picture, and nobody sees them.
    pub fn read_scanned(bytes: Vec<u8>, names: &Names) -> Result<Document> {
        Document::read_pages(bytes, names, true, |_, _| Ok(()))
    }

    fn read_pages(
        bytes: Vec<u8>,
        names: &Names,
        has_hidden: bool,
        mut take: impl FnMut(usize, &mut Shown) -> Result<()>,
    ) -> Result<Document> {
        let file = File::read(bytes)?;
        let mut reading = Reading::new(&file, names);
        reading.has_hidden = has_hidden;
        let mut document = Document::default();
        let mut pages: Vec<Vec<Line>> = Vec::new();
        let mut marked: Vec<Vec<Line>> = Vec::new();
        let all = file.pages()?;
        for (i, page) in all.iter().enumerate() {
            let mut shown = reading.page(page).with_context(|| format!("page {}", i + 1))?;
            take(i + 1, &mut shown).with_context(|| format!("page {}", i + 1))?;
            for stranger in &shown.strangers {
                *document.unknown.entry(stranger.clone()).or_default() += 1;
            }
            let (lines, left) = with_what_is_left(&shown);
            marked.push(rows(shown.of_page.clone()).into_iter().map(line).collect());
            document.unread.extend(left.iter().map(|place| (i + 1, place.left, place.bottom)));
            pages.push(lines);
        }
        let numbers: BTreeMap<u32, usize> =
            all.iter().enumerate().map(|(i, page)| (page.number, i + 1)).collect();
        let outline = outline(&file, &numbers)?;
        let (pages, edges) = without_edges(pages, &marked);
        document.edges = edges;
        let lines: Vec<Placed> = pages
            .into_iter()
            .enumerate()
            .flat_map(|(i, lines)| lines.into_iter().map(move |line| Placed { line, page: i + 1 }))
            .collect();
        for placed in &lines {
            let text = placed.line.text();
            let is_inside = |c: char| c.is_alphanumeric() || c == '-';
            // The first one can be the end of a word that is cut.
            for word in text.split(|c| !is_inside(c)).skip(1).filter(|word| !word.ends_with('-')) {
                document.words.insert(word.to_string());
                document.words.extend(word.split('-').map(str::to_string));
            }
        }
        // Of what a program has read, nothing says which letters are other ones.
        let headings = if has_hidden { Headings::default() } else { headings(&lines, &outline) };
        for two in headings.found.windows(2) {
            ensure!(
                two[0].at + two[0].lines <= two[1].at,
                "page {}: the headings `{}` and `{}` have a line in common",
                lines[two[1].at].page,
                two[0].title,
                two[1].title
            );
        }
        document.missing = headings.missing;
        document.passed_over =
            headings.passed_over.iter().map(|at| (lines[*at].page, lines[*at].line.text())).collect();
        // Rows of a table have numbers in front and at their end, too. The table of contents ends before the first clause, but in some files the headings on its own
        // pages are found: then its entries are behind one.
        let first = headings
            .found
            .iter()
            .find(|heading| heading.number.is_some())
            .map(|heading| lines[heading.at].page);
        for (number, title) in contents(&lines, first.unwrap_or(usize::MAX)) {
            if !headings.found.iter().any(|heading| heading.number.as_ref() == Some(&number)) {
                document.missing.push(format!("{number} {title}"));
            }
        }
        let front = headings.found.first().map_or(lines.len(), |heading| heading.at);
        let layout = Layout::of(&lines);
        document.front = blocks(&lines[..front], &layout);
        let ends = headings.found.iter().skip(1).map(|heading| heading.at).chain([lines.len()]);
        for (heading, end) in headings.found.iter().zip(ends) {
            document.sections.push(Section {
                name: heading.name.clone(),
                number: heading.number.clone(),
                title: heading.title.clone(),
                page: lines[heading.at].page,
                heading: lines[heading.at..heading.at + heading.lines].to_vec(),
                blocks: blocks(&lines[heading.at + heading.lines..end], &layout),
            });
        }
        Ok(document)
    }

    /// Lines as one, where a word that a line cuts in two is whole again: `cryp-` and `tographic`. A hyphen that belongs to the word stays,
    /// as in `implementation-` and `dependent`; the other words of the text say which it is.
    pub fn joined(&self, lines: &str) -> String {
        let mut out = String::new();
        for line in lines.lines().map(str::trim) {
            match self.at_a_cut(&out, line) {
                Cut::Word => drop(out.pop()),
                Cut::Hyphen => {}
                Cut::Space => out.push(' '),
            }
            out += line;
        }
        out.trim_start().to_string()
    }

    /// What is between two lines, where the first may end in the middle of a word.
    fn at_a_cut(&self, before: &str, after: &str) -> Cut {
        let is_letter = |c: char| c.is_alphanumeric();
        let Some(before) = before.strip_suffix('-').filter(|before| before.ends_with(is_letter)) else {
            return Cut::Space;
        };
        // The parts of the word on both sides of the hyphen.
        let first = before.rsplit(|c| !is_letter(c)).next().unwrap_or_default();
        let second = after.split(|c| !is_letter(c)).next().unwrap_or_default();
        let is_address = before.rsplit(' ').next().is_some_and(|word| word.contains("//"));
        // `16- or 32-byte words`
        if second.is_empty() || matches!(second, "or" | "and") && !is_address {
            return Cut::Space;
        }
        let ends_in = |is: fn(char) -> bool| first.ends_with(is);
        let is_number = ends_in(|c| c.is_ascii_digit()) || second.starts_with(|c: char| c.is_ascii_digit());
        let is_name = second.starts_with(char::is_uppercase) && !ends_in(char::is_uppercase);
        let is_word = |word: &str| self.words.contains(word) || self.words.contains(&word.to_lowercase());
        if is_number || is_name {
            return Cut::Hyphen;
        }
        let is_whole = is_word(&format!("{first}{second}"));
        let is_double = is_word(&format!("{first}-{second}"))
            || is_word(first) && (is_word(second) || first.len() > 3)
            || second.starts_with(char::is_uppercase);
        if is_double && !is_whole { Cut::Hyphen } else { Cut::Word }
    }

    pub fn section(&self, name: &str) -> Option<&Section> {
        self.sections.iter().find(|section| section.name == name)
    }
}

/// What belongs between two lines.
enum Cut {
    /// Nothing, and no hyphen: the word is whole.
    Word,
    /// Nothing, and the hyphen stays.
    Hyphen,
    Space,
}

/// An entry of the outline (12.3.3).
#[derive(Clone, Debug)]
struct Entry {
    title: String,
    /// Its page, and how far down there, where the entry says it.
    page: Option<usize>,
}

/// The outline of a file, which programs show beside the text.
fn outline(file: &File, pages: &BTreeMap<u32, usize>) -> Result<Vec<Entry>> {
    let root = file.dictionary(&file.trailer, "Root")?;
    let outlines = file.dictionary(&root, "Outlines")?;
    let names = destinations(file, &root)?;
    let mut found = Vec::new();
    // What is next to an entry waits until what is below it is there.
    let mut waiting = vec![file.get(&outlines, "First")?];
    while let Some(entry) = waiting.pop() {
        let Some(entry) = entry.as_ref().and_then(Object::dictionary) else { continue };
        if found.len() > 100_000 {
            break;
        }
        let title = file.get(entry, "Title")?;
        let title = title.as_ref().and_then(Object::string).map(text_string).unwrap_or_default();
        let action = file.dictionary(entry, "A")?;
        let place = file.get(entry, "Dest")?.or(file.get(&action, "D")?);
        let place = match &place {
            Some(Object::String(name)) => names.get(name).cloned(),
            Some(Object::Name(name)) => names.get(name.as_bytes()).cloned(),
            other => other.clone(),
        };
        let place = match &place {
            // `<< /D [ … ] >>`
            Some(Object::Dictionary(entries)) => file.get(entries, "D")?,
            other => other.clone(),
        };
        let page = match place.as_ref().and_then(Object::array).and_then(<[Object]>::first) {
            Some(Object::Reference(number)) => pages.get(number).copied(),
            _ => None,
        };
        found.push(Entry { title: title.split_whitespace().collect::<Vec<_>>().join(" "), page });
        waiting.push(file.get(entry, "Next")?);
        waiting.push(file.get(entry, "First")?);
    }
    Ok(found)
}

/// The places that have names (12.3.2.3).
fn destinations(file: &File, root: &Dictionary) -> Result<BTreeMap<Vec<u8>, Object>> {
    let mut found = BTreeMap::new();
    for (name, place) in file.dictionary(root, "Dests")? {
        found.insert(name.into_bytes(), file.resolve(&place)?);
    }
    let names = file.dictionary(root, "Names")?;
    let mut waiting = vec![file.get(&names, "Dests")?];
    while let Some(node) = waiting.pop() {
        let Some(node) = node.as_ref().and_then(Object::dictionary) else { continue };
        for kid in file.get(node, "Kids")?.as_ref().and_then(Object::array).unwrap_or_default() {
            waiting.push(Some(file.resolve(kid)?));
        }
        for two in file.get(node, "Names")?.as_ref().and_then(Object::array).unwrap_or_default().chunks(2) {
            if let [Object::String(name), place] = two {
                found.insert(name.clone(), file.resolve(place)?);
            }
        }
    }
    Ok(found)
}

/// A string for people: in UTF-16 behind a mark, or in an encoding that has ASCII (7.9.2.2).
pub(crate) fn text_string(bytes: &[u8]) -> String {
    match bytes {
        [0xFE, 0xFF, rest @ ..] => {
            let units: Vec<u16> =
                rest.chunks(2).map(|two| two.iter().fold(0, |unit, b| unit << 8 | u16::from(*b))).collect();
            String::from_utf16_lossy(&units)
        }
        [0xEF, 0xBB, 0xBF, rest @ ..] => String::from_utf8_lossy(rest).into_owned(),
        _ => bytes
            .iter()
            .map(|b| OF_TEXT.iter().find(|(code, _)| code == b).map_or(char::from(*b), |(_, c)| *c))
            .collect(),
    }
}

/// Where the encoding for such strings is another one than Latin-1 (Annex D.3).
const OF_TEXT: [(u8, char); 40] = [
    (0x18, '\u{2D8}'),
    (0x19, '\u{2C7}'),
    (0x1A, '\u{2C6}'),
    (0x1B, '\u{2D9}'),
    (0x1C, '\u{2DD}'),
    (0x1D, '\u{2DB}'),
    (0x1E, '\u{2DA}'),
    (0x1F, '\u{2DC}'),
    (0x80, '\u{2022}'),
    (0x81, '\u{2020}'),
    (0x82, '\u{2021}'),
    (0x83, '\u{2026}'),
    (0x84, '\u{2014}'),
    (0x85, '\u{2013}'),
    (0x86, '\u{192}'),
    (0x87, '\u{2044}'),
    (0x88, '\u{2039}'),
    (0x89, '\u{203A}'),
    (0x8A, '\u{2212}'),
    (0x8B, '\u{2030}'),
    (0x8C, '\u{201E}'),
    (0x8D, '\u{201C}'),
    (0x8E, '\u{201D}'),
    (0x8F, '\u{2018}'),
    (0x90, '\u{2019}'),
    (0x91, '\u{201A}'),
    (0x92, '\u{2122}'),
    (0x93, '\u{FB01}'),
    (0x94, '\u{FB02}'),
    (0x95, '\u{141}'),
    (0x96, '\u{152}'),
    (0x97, '\u{160}'),
    (0x98, '\u{178}'),
    (0x99, '\u{17D}'),
    (0x9A, '\u{131}'),
    (0x9B, '\u{142}'),
    (0x9C, '\u{153}'),
    (0x9D, '\u{161}'),
    (0x9E, '\u{17E}'),
    (0xA0, '\u{20AC}'),
];

/// So many lines at the top and at the bottom of a page can be a header or a footer.
const EDGE: usize = 3;

/// The pages without headers and footers, and the lines that were taken out. `marked` are those that the file marks as such, for each page.
/// Where it marks some, only an artifact of another kind can be one, or what it marks at the same height of most other pages: some files
/// forget it on a page. In others they are lines at an edge of the page that stand at the same height on a good part of the pages, but for
/// the number of the page and for the name of the section.
fn without_edges(mut pages: Vec<Vec<Line>>, marked: &[Vec<Line>]) -> (Vec<Vec<Line>>, Vec<Placed>) {
    let has_marks = marked.iter().any(|lines| !lines.is_empty());
    let height = |line: &Line| (line.base / 3.0).round() as i64;
    let is_number = |word: &str| {
        let is_roman = word.len() < 7 && word.bytes().all(|b| b"ivxl".contains(&b));
        !word.is_empty() && word.len() < 5 && word.bytes().all(|b| b.is_ascii_digit()) || is_roman
    };
    let plain = |cell: &str| {
        let words = cell.split_whitespace().map(|word| if is_number(word) { "#" } else { word });
        words.collect::<Vec<_>>().join(" ")
    };
    // How often each piece stands at an edge, and how often it is marked there.
    let mut seen: BTreeMap<(String, i64), (usize, usize)> = BTreeMap::new();
    let mut add = |line: &Line, is_marked: bool| {
        for cell in &line.cells {
            let (all, own) = seen.entry((plain(&cell.text), height(line))).or_default();
            *all += 1;
            *own += usize::from(is_marked);
        }
    };
    marked.iter().flatten().for_each(|line| add(line, true));
    for lines in &pages {
        let at_an_edge = lines.iter().enumerate().filter(|(i, _)| *i < EDGE || i + EDGE >= lines.len());
        at_an_edge.for_each(|(_, line)| add(line, false));
    }
    let least = if has_marks { 2 } else { (pages.len() / 4).max(3) };
    // The header of GLSL ES has the chapter that a page is in, `10 Errors`, whose heading has larger letters.
    let mut titles: BTreeMap<String, f64> = BTreeMap::new();
    let has_number = |line: &&Line| line.is_bold && numbered(&line.text()).is_some();
    for line in pages.iter().flatten().filter(has_number) {
        let size = titles.entry(line.text()).or_default();
        *size = size.max(line.size);
    }
    let is_a_title = |line: &Line| titles.get(&line.text()).is_some_and(|size| *size > 1.5 * line.size);
    let is_edge = |line: &Line| {
        let near = [height(line) - 1, height(line), height(line) + 1];
        let times = |cell: &str| {
            let there = near.iter().filter_map(|h| seen.get(&(plain(cell), *h)));
            there.fold((0, 0), |sum, (all, marked)| (sum.0 + all, sum.1 + marked))
        };
        let is_often = |cell: &str| times(cell).0 >= least;
        let is_mostly_marked = |cell: &str| 2 * times(cell).1 > times(cell).0;
        // The name of the text in one piece with the title of a section, `SEC 2 (Draft) Ver. 2.0 3.3 Recommended`.
        let has_often = |cell: &str| {
            let cell = plain(cell);
            seen.iter().any(|((name, h), (all, _))| {
                near.contains(h)
                    && *all >= least
                    && name.split(' ').count() > 3
                    && (cell.starts_with(name) || cell.ends_with(name))
            })
        };
        let cells: Vec<&str> = line.cells.iter().map(|cell| cell.text.as_str()).collect();
        let are_words = |cell: &str| cell.split_whitespace().count() > 1;
        // The name of the text, whatever stands beside it, or the number of the page alone.
        let has_name = cells.iter().any(|cell| are_words(cell) && (is_often(cell) || has_often(cell)));
        let is_page = |cell: &str| cell.split_whitespace().all(is_number);
        let is_forgotten = cells.iter().all(|cell| is_mostly_marked(cell));
        is_forgotten
            || !has_marks && is_a_title(line)
            || (line.is_artifact || !has_marks)
                && (has_name
                    || cells.iter().all(|cell| is_page(cell) && (line.is_artifact || is_often(cell))))
    };
    // The numbers of the pages go on with the pages, all at one height. So a line there that has the number that its page has to have is no line of the text, whatever
    // title of a section stands beside it: `4 Charstring Operators   15`.
    let number_of = |cell: &str| cell.parse::<i64>().ok().filter(|_| cell.len() < 5);
    let mut shifts: BTreeMap<(i64, i64), usize> = BTreeMap::new();
    for (i, lines) in pages.iter().enumerate() {
        let edges = [lines.first(), lines.last()].into_iter().flatten();
        let own = edges.flat_map(|line| line.cells.iter().map(|cell| (height(line), number_of(&cell.text))));
        let own: BTreeSet<(i64, i64)> =
            own.filter_map(|(height, number)| Some((number? - i as i64, height))).collect();
        own.into_iter().for_each(|one| *shifts.entry(one).or_default() += 1);
    }
    let of_pages = shifts.into_iter().max_by_key(|(_, count)| *count);
    let of_pages = of_pages.filter(|(_, count)| !has_marks && *count >= (pages.len() / 3).max(3));
    let has_its_number = |line: &Line, page: usize| {
        of_pages.is_some_and(|((shift, at), _)| {
            (height(line) - at).abs() < 2
                && line.cells.iter().any(|cell| number_of(&cell.text) == Some(shift + page as i64))
        })
    };
    // A line at one height on many pages that says the same on several of them, `4.9   Patterns` on twenty and `CHAPTER 4   Graphics` on seventy, stands above the text or
    // below it. The first line of a text has one height too, and never the same words. The letters of a formula, such as the `p` below a line, can be the same: they are
    // no words.
    let mut at_heights: BTreeMap<i64, BTreeMap<String, usize>> = BTreeMap::new();
    let words_of =
        |line: &Line| line.cells.iter().map(|cell| plain(&cell.text)).collect::<Vec<_>>().join(" ");
    let has_a_word =
        |words: &str| words.split(|c: char| !c.is_alphabetic()).any(|word| word.chars().count() > 3);
    for lines in &pages {
        let at_an_edge = lines.iter().enumerate().filter(|(i, _)| *i < EDGE || i + EDGE >= lines.len());
        let own: BTreeSet<(i64, String)> =
            at_an_edge.map(|(_, line)| (height(line), words_of(line))).collect();
        for (at, words) in own {
            *at_heights.entry(at).or_default().entry(words).or_default() += 1;
        }
    }
    let is_running = |words: &BTreeMap<String, usize>| {
        let are_headers = |(words, count): &(&String, &usize)| **count > 1 && has_a_word(words);
        let (all, again): (usize, usize) =
            (words.values().sum(), words.iter().filter(are_headers).map(|(_, count)| count).sum());
        !has_marks && all >= (pages.len() / 3).max(8) && 3 * again > 2 * all
    };
    let of_headers: Vec<i64> =
        at_heights.iter().filter(|(_, words)| is_running(words)).map(|(at, _)| *at).collect();
    let mut taken = Vec::new();
    for (i, lines) in pages.iter_mut().enumerate() {
        // The caption of a table that lies on its side can stand as high as the last line of other pages, above that of its own: table 6.29 of OpenGL ES 3.0.
        let has_turned = lines.iter().any(|line| line.is_turned);
        let feet: Vec<f64> = lines.iter().filter(|line| is_edge(line)).map(|line| line.base).collect();
        let is_running = |line: &Line| {
            let is_caption = has_turned && feet.iter().any(|foot| *foot > line.base);
            of_headers.contains(&height(line)) && !is_caption
        };
        let is_one = |line: &Line| is_edge(line) || has_its_number(line, i) || is_running(line);
        for _ in 0..EDGE {
            if lines.first().is_some_and(is_one) {
                taken.push(Placed { line: lines.remove(0), page: i + 1 });
            }
            if lines.last().is_some_and(is_one) {
                taken.extend(lines.pop().map(|line| Placed { line, page: i + 1 }));
            }
        }
    }
    (pages, taken)
}

/// A heading: where it is, and how many lines it has. None for a number that stands before the text itself.
struct Heading {
    at: usize,
    lines: usize,
    /// The one that it stands for, where the text has a mistake.
    number: Option<Number>,
    /// Its number as it is written, or its title.
    name: String,
    title: String,
}

impl Heading {
    fn new(at: usize, lines: usize, number: Option<Number>, title: String) -> Heading {
        let name = number.as_ref().map_or_else(|| name(&title), Number::to_string);
        Heading { at, lines, number, name, title }
    }
}

/// What a heading without a number is called: by its title, and an appendix with a Roman number by that, `Appendix II`, for its letters are those of an annex too.
fn name(title: &str) -> String {
    let words: Vec<&str> = title.split_whitespace().take(2).collect();
    match words[..] {
        [kind @ ("Annex" | "Appendix"), roman] if roman.bytes().all(|b| b"IVX".contains(&b)) => {
            format!("{kind} {roman}")
        }
        _ => title.to_string(),
    }
}

#[derive(Default)]
struct Headings {
    found: Vec<Heading>,
    missing: Vec<String>,
    /// The lines behind the first heading that begin as one does, and are none.
    passed_over: Vec<usize>,
}

/// A line that begins with the number of a section, at the margin, in bold or large letters, or the line of an annex.
struct Candidate {
    at: usize,
    lines: usize,
    number: Number,
    title: String,
}

/// Whether a line is one of a table of contents: with dots, or with the number of a page at its end.
fn is_of_contents(line: &Line) -> bool {
    let is_number = |text: &str| {
        !text.is_empty()
            && (text.bytes().all(|b| b.is_ascii_digit())
                || text.len() < 6 && text.bytes().all(|b| b"ivxl".contains(&b)))
    };
    let text = line.text();
    text.contains("....")
        || text.contains(". . . .")
        || line.cells.len() > 1 && line.cells.last().is_some_and(|cell| is_number(&cell.text))
}

/// The table of contents that a text has of itself: its entries with a number, whose title is up to the dots, or to the number of the
/// page. Lists of tables and of figures, which come behind it, have numbers that begin again. `last` is the page of the first clause.
fn contents(lines: &[Placed], last: usize) -> Vec<(Number, String)> {
    const OTHERS: [&str; 4] = ["figures", "tables", "list of figures", "list of tables"];
    let mut found: Vec<(Number, String)> = Vec::new();
    // OpenGL ES 3.0 has a table 6.3 and no such section, so that the numbers of its tables seem to go on.
    let is_of_others = |placed: &Placed| OTHERS.contains(&placed.line.text().trim().to_lowercase().as_str());
    let front =
        lines.iter().take_while(|placed| placed.page < 30 && placed.page <= last && !is_of_others(placed));
    for placed in front.filter(|placed| is_of_contents(&placed.line)) {
        let text = heading(&placed.line, f64::MAX);
        let end = ["....", ". . . ."].iter().filter_map(|dots| text.find(dots)).min();
        let is_page = |c: char| c.is_ascii_digit() || matches!(c, ' ' | '.');
        let own = text[..end.unwrap_or(text.len())].trim_end_matches(is_page);
        let words: Vec<&str> = own.split_whitespace().collect();
        let is_letter =
            words.first().is_some_and(|word| word.len() == 1 && word.bytes().all(|b| b.is_ascii_uppercase()));
        let is_title = words.get(1).is_some_and(|word| word.starts_with(char::is_uppercase));
        // The end of an entry that goes over two lines can look like one with a letter.
        let own = if is_letter && is_title { format!("Appendix {own}") } else { own.to_string() };
        let Some((number, title)) = numbered(&own) else { continue };
        if is_an_edition(&title) {
            continue;
        }
        if found.iter().any(|(other, _)| *other >= number) {
            // The clauses are numbered on, and what is numbered from 1 again is something else.
            continue;
        }
        found.push((number, title));
    }
    found
}

/// Whether an entry is one of the list of its editions that a Recommendation of the ITU begins with, `4.0 ITU-T X.660 2011-07-29 17`: what stands behind its number ends with
/// the date when that edition was approved, up to the digits that `contents` has taken for a page.
fn is_an_edition(title: &str) -> bool {
    let date = title.split_whitespace().last().unwrap_or_default().trim_end_matches('-');
    let parts: Vec<&str> = date.split('-').collect();
    let is_number =
        |part: &str, digits: usize| part.len() == digits && part.bytes().all(|b| b.is_ascii_digit());
    matches!(parts[..], [year, month] if is_number(year, 4) && is_number(month, 2))
}

/// Whether a line begins a definition, `3.2   block: Some bytes that are`: its term is bold, and all behind the colon is not.
fn defines(line: &Line) -> bool {
    let text = line.text();
    let behind =
        text.split_once(": ").map(|(_, behind)| behind.chars().filter(|c| !c.is_whitespace()).count());
    line.bold > 0 && behind.is_some_and(|count| count > 0 && line.plain >= count)
}

/// The headings of a document: what its outline has, and each number at the margin that can follow the one before it.
fn headings(lines: &[Placed], outline: &[Entry]) -> Headings {
    // The pages on the left can have another margin than those on the right.
    let margins = [0, 1].map(|side| margin(lines.iter().filter(|placed| placed.page % 2 == side)));
    let body = body(lines);
    let candidates: Vec<Candidate> = lines
        .iter()
        .enumerate()
        // A table that lies on its side has none.
        .filter(|(_, placed)| !is_of_contents(&placed.line) && !placed.line.is_turned)
        .filter_map(|(at, placed)| {
            let line = &placed.line;
            if let Some(annex) = annex(lines, at, body) {
                return Some(annex);
            }
            let (number, title) = numbered(&heading(line, body)).filter(|_| {
                line.left() < margins[placed.page % 2] + 3.0 || line.is_bold && line.size > body + 2.5
            })?;
            let own = number.to_string();
            // All of its number in other letters than the text.
            let is_marked = line.bold.max(line.italic) >= own.len() || line.size > body + 1.0;
            // `A` is a word as well, and `11:` the step of an algorithm.
            let is_word = own.chars().all(|c| c.is_ascii_uppercase()) && !line.is_bold;
            let is_step = line.text().trim_start().starts_with(&format!("{own}:"));
            // A line can begin with the end of a reference: `… as described in section` / `2.3) in the array`.
            let is_an_end = line.text().trim_start().starts_with(&format!("{own})"));
            // `4 of Rec. ITU-T X.501` goes on with a sentence.
            let goes_on = !own.contains('.') && title.starts_with(char::is_lowercase);
            let is_heading = (line.is_bold || line.is_italic || line.size > body + 1.0) && !defines(line);
            let title = if is_heading { title } else { String::new() };
            let lines = usize::from(is_heading);
            let is_one = is_marked && !is_word && !is_step && !is_an_end && !goes_on;
            is_one.then_some(Candidate { at, lines, number, title })
        })
        .collect();
    let mut found: Vec<Heading> = Vec::new();
    let mut missing = Vec::new();
    let mut from = 0;
    for entry in outline {
        let wanted = words(&entry.title);
        // An example is a part of the clause that it is for.
        if wanted.is_empty()
            || matches!(wanted[0].as_str(), "example" | "examples" | "note") && wanted.len() == 1
        {
            continue;
        }
        match place(entry, lines, &candidates, from, body) {
            Some(heading) => {
                from = heading.at + heading.lines;
                found.push(heading);
            }
            None if is_of_a_table(entry, lines) => {}
            None if numbered(&entry.title).is_some() => missing.push(entry.title.clone()),
            None => {}
        }
    }
    let fixed: Vec<(usize, Option<Number>)> =
        found.iter().map(|heading| (heading.at, heading.number.clone())).collect();
    let is_taken =
        |i: usize| found.iter().any(|heading| (heading.at..heading.at + heading.lines).contains(&i));
    let free: Vec<Candidate> = candidates.into_iter().filter(|candidate| !is_taken(candidate.at)).collect();
    let free = in_appendices(free, &fixed);
    let chosen = if fixed.iter().any(|(_, number)| number.is_some()) {
        between(&free, &fixed)
    } else {
        longest(&free)
    };
    let mut others = Vec::new();
    for (i, candidate) in free.into_iter().enumerate() {
        match chosen.get(&i) {
            Some(number) => {
                let Candidate { at, lines, number: written, title } = candidate;
                let heading = Heading::new(at, lines, Some(written), title);
                found.push(Heading { number: Some(number.clone()), ..heading });
            }
            // An item of a list, `14   Extension`, can have its number in bold letters. A clause has them for its title too, and a part of one has a dot.
            None if candidate.lines == 0 && !candidate.number.to_string().contains('.') => {}
            None => others.push(candidate.at),
        }
    }
    found.sort_by_key(|heading| heading.at);
    // The items of an announcement stand in front of the first clause, with numbers of their own.
    let first = found.iter().find(|heading| heading.number.is_some()).map_or(0, |heading| heading.at);
    Headings { found, missing, passed_over: others.into_iter().filter(|at| *at > first).collect() }
}

/// Whether an entry of the outline is about a table and not about a section, which its page says: `6.3 Vertex Array Data` in OpenGL ES 3.0, whose page has `Table 6.3. Vertex
/// Array Data`.
fn is_of_a_table(entry: &Entry, lines: &[Placed]) -> bool {
    let Some((number, _)) = numbered(&entry.title) else { return false };
    let caption = format!("Table {number}");
    let is_its = |placed: &Placed| {
        let text = placed.line.text();
        let behind = text.trim_start().strip_prefix(&caption);
        behind.is_some_and(|behind| behind.starts_with(['.', ':', ' ']))
    };
    let of_page = lines
        .iter()
        .filter(|placed| entry.page.is_some_and(|page| placed.page + 1 >= page && placed.page <= page + 1));
    of_page.into_iter().any(is_its)
}

/// The sections of an appendix that counts its own from 1, as Appendix A of GLSL ES 1.00 does, by what everybody cites them: `A.4` for `4 Control Flow`. It is one if the first
/// heading behind it is a 1.
fn in_appendices(candidates: Vec<Candidate>, fixed: &[(usize, Option<Number>)]) -> Vec<Candidate> {
    let numbered = |(at, number): &(usize, Option<Number>)| number.clone().map(|number| (*at, number));
    let mut all: Vec<(usize, Number)> = fixed.iter().filter_map(numbered).collect();
    all.extend(candidates.iter().map(|candidate| (candidate.at, candidate.number.clone())));
    all.sort_by_key(|(at, _)| *at);
    // From each such appendix to the one behind it, or to the end. A section 1 stands in front of the first one too: RIPEMD-160's title is `A Strengthened Version of RIPEMD`.
    let is_first = |number: &Number| number.to_string() == "1";
    let first = all.iter().find(|(_, number)| is_first(number)).map_or(usize::MAX, |(at, _)| *at);
    let begins =
        |two: &[(usize, Number)]| two[0].0 > first && two[0].1.is_whole_appendix() && is_first(&two[1].1);
    let starts: Vec<(usize, Number)> =
        all.windows(2).filter(|two| begins(two)).map(|two| two[0].clone()).collect();
    let end = |from: usize| {
        let behind = all.iter().find(|(at, number)| *at > from && number.is_whole_appendix());
        behind.map_or(usize::MAX, |(at, _)| *at)
    };
    let own = |candidate: Candidate| {
        let of = starts.iter().find(|(at, _)| candidate.at > *at && candidate.at < end(*at));
        let within = of.and_then(|(_, appendix)| candidate.number.within(appendix));
        Candidate { number: within.unwrap_or(candidate.number), ..candidate }
    };
    candidates.into_iter().map(own).collect()
}

/// The text of a line that can be a heading. TeX writes `A   Glossary` for an appendix, and NIST `A Security` in large letters. In a
/// number there can be a space, `A. 2 Binary extension field`.
fn heading(line: &Line, body: f64) -> String {
    let mut text = line.text();
    if let [letter, b'.', b' ', digit, ..] = text.as_bytes()
        && letter.is_ascii_uppercase()
        && digit.is_ascii_digit()
    {
        text.remove(2);
    }
    let mut words = text.split_whitespace();
    let is_letter =
        words.next().is_some_and(|word| word.len() == 1 && word.bytes().all(|b| b.is_ascii_uppercase()));
    let is_title = words.next().is_some_and(|word| word.starts_with(char::is_uppercase));
    let is_appendix =
        is_letter && is_title && line.is_bold && (line.cells.len() > 1 || line.size > body + 1.0);
    if is_appendix { format!("Appendix {text}") } else { text.replace("— ", "—") }
}

/// The annex that a line begins: `Annex B` in the middle of the page, with its title on the next lines, and what it is for the text in
/// parentheses, `(informative)`, before or behind the title.
fn annex(lines: &[Placed], at: usize, body: f64) -> Option<Candidate> {
    let line = &lines[at].line;
    let text = line.text();
    let first = text.split_whitespace().next()?;
    let is_named = matches!(first, "Annex" | "ANNEX" | "Appendix" | "APPENDIX");
    let (number, title) = numbered(&text).filter(|_| is_named && (line.is_bold || line.size > body + 1.0))?;
    if number.to_string().len() != 1 {
        return None;
    }
    let mut titles: Vec<String> = Vec::from_iter((!title.is_empty()).then_some(title));
    let mut count = 1;
    let mut is_open = false;
    for next in lines[at + 1..].iter().take_while(|next| next.page == lines[at].page) {
        let text = next.line.text();
        let is_large = next.line.is_bold && (next.line.size - line.size).abs() < 0.6;
        // What the annex is for the text can go over two lines.
        if is_open || text.starts_with('(') {
            is_open = !text.contains(')');
        } else if is_large && numbered(&heading(&next.line, body)).is_none() {
            titles.push(text);
        } else {
            break;
        }
        count += 1;
    }
    Some(Candidate { at, lines: count, number, title: titles.join(" ") })
}

/// The letters and digits of a title, whether they are scripts or not, and drawn double or not: `𝔽_{2^m}` is `F2m` in an outline.
fn letters(title: &str) -> String {
    const DOUBLE: [(char, char); 4] = [('𝔽', 'f'), ('ℤ', 'z'), ('ℕ', 'n'), ('ℝ', 'r')];
    let own = |c: char| DOUBLE.iter().find(|(of, _)| *of == c).map_or(c, |(_, own)| *own);
    title.chars().map(own).filter(|c| c.is_alphanumeric()).flat_map(char::to_lowercase).collect()
}

/// The heading that an entry of the outline is about: the lines on its page, or near it, that say the same, with the number or without.
/// In some files the number is only in the outline, and drawn as a picture on the page; in others only on the page.
fn place(
    entry: &Entry,
    lines: &[Placed],
    candidates: &[Candidate],
    from: usize,
    body: f64,
) -> Option<Heading> {
    let is_near =
        |at: usize| entry.page.is_none_or(|page| lines[at].page + 1 >= page && lines[at].page <= page + 1);
    let whole = |at: usize, count: usize| {
        let first = lines.get(at).map(|placed| heading(&placed.line, body));
        let rest = lines[at + 1..].iter().take(count - 1).map(|placed| placed.line.text());
        first.into_iter().chain(rest).collect::<Vec<_>>().join(" ")
    };
    let of_entry = numbered(&entry.title.replace("— ", "—"));
    let wanted = letters(&entry.title);
    let title = of_entry.as_ref().map_or(wanted.clone(), |(_, title)| letters(title));
    let fits = |at: usize, with_number: bool| {
        let first = letters(&lines[at].line.text());
        let is_start = !first.is_empty()
            && (wanted.starts_with(&first) || first.contains(&title) || title.starts_with(&first));
        let is_marked = lines[at].line.is_bold;
        let same = |count: &usize| {
            let text = whole(at, *count);
            let own = numbered(&text).map(|(_, title)| letters(&title));
            letters(&text) == wanted
                || of_entry.is_none() && own.is_some_and(|own| own == title)
                || of_entry.is_some() && !with_number && is_marked && letters(&text) == title
        };
        (1..=4).filter(|_| is_start).find(same)
    };
    let near: Vec<usize> =
        (from..lines.len()).filter(|at| is_near(*at) && !is_of_contents(&lines[*at].line)).collect();
    let of_entry = of_entry.as_ref().map(|(number, _)| number);
    // An annex and its first clause can have the same title: the line with the number is the clause's.
    let line = |with_number: bool| near.iter().find_map(|at| Some((*at, fits(*at, with_number)?)));
    if let Some((at, count)) = line(true).or_else(|| line(false)) {
        let (number, title) = split(&whole(at, count));
        return Some(Heading::new(at, count, number.or(of_entry.cloned()), title));
    }
    // The one with its number, where a formula is written in another way.
    let mut candidates = candidates.iter().filter(|candidate| candidate.at >= from && is_near(candidate.at));
    let candidate = candidates.find(|candidate| Some(&candidate.number) == of_entry)?;
    let number = Some(candidate.number.clone());
    Some(Heading::new(candidate.at, candidate.lines.max(1), number, candidate.title.clone()))
}

/// Whether the section `next` can come behind `before`. T.81 has no Annex I, whose letter looks like a number.
fn follows(before: &Number, next: &Number) -> bool {
    before.is_followed_by(next) || next.to_string() == "J" && before.to_string().starts_with('H')
}

/// The candidates that can follow the heading, or the candidate, before them, with the number that each stands for. A wrong one is told by
/// those before and behind it.
fn between(candidates: &[Candidate], fixed: &[(usize, Option<Number>)]) -> BTreeMap<usize, Number> {
    let mut chosen = BTreeMap::new();
    let mut current: Option<Number> = None;
    let mut next = fixed.iter().peekable();
    for (i, candidate) in candidates.iter().enumerate() {
        while let Some((_, number)) = next.next_if(|(at, _)| *at < candidate.at) {
            current = number.clone().or(current);
        }
        let Some(before) = &current else { continue };
        let of_fixed = next.peek().map(|(at, number)| (*at, number.as_ref()));
        let of_candidate = candidates.get(i + 1).map(|after| (after.at, Some(&after.number)));
        let after = of_fixed.into_iter().chain(of_candidate).min_by_key(|(at, _)| *at);
        let number = match follows(before, &candidate.number) {
            true => Some(candidate.number.clone()),
            false => after.and_then(|(_, after)| candidate.number.meant(before, after?)),
        };
        if let Some(number) = number {
            chosen.insert(i, number.clone());
            current = Some(number);
        }
    }
    chosen
}

/// The longest run of candidates from the first section on, where each can follow the one before, or stands between two of which one could
/// follow the other. A standard of NIST has another one in front, about itself.
fn longest(candidates: &[Candidate]) -> BTreeMap<usize, Number> {
    // How long the best run up to each is, which one is before it, and whether one with a wrong number is between them.
    let mut best: Vec<(usize, Option<(usize, bool)>)> = Vec::new();
    for (i, candidate) in candidates.iter().enumerate() {
        let follows = |j: usize| follows(&candidates[j].number, &candidate.number);
        let plain = (0..i).filter(|j| best[*j].0 > 0 && follows(*j)).map(|j| (best[j].0 + 1, j, false));
        let is_meant = |j: usize| candidates[i - 1].number.meant(&candidates[j].number, &candidate.number);
        let wrong = i.checked_sub(2).filter(|j| best[*j].0 > 0 && is_meant(*j).is_some());
        let own = match plain.chain(wrong.map(|j| (best[j].0 + 2, j, true))).max_by_key(|(n, j, _)| (*n, *j))
        {
            Some((length, j, is_wrong)) => (length, Some((j, is_wrong))),
            None => (usize::from(candidate.number.to_string() == "1"), None),
        };
        best.push(own);
    }
    let mut chosen = BTreeMap::new();
    let mut last = (0..best.len()).max_by_key(|i| (best[*i].0, *i)).filter(|i| best[*i].0 > 0);
    while let Some(i) = last {
        let number = &candidates[i].number;
        chosen.insert(i, number.clone());
        if let Some((j, true)) = best[i].1 {
            let meant = candidates[i - 1].number.meant(&candidates[j].number, number);
            chosen.extend(meant.map(|meant| (i - 1, meant)));
        }
        last = best[i].1.map(|(j, _)| j);
    }
    chosen
}

/// The number and the title of a heading.
fn split(heading: &str) -> (Option<Number>, String) {
    match numbered(heading) {
        Some((number, title)) => (Some(number), title.split_whitespace().collect::<Vec<_>>().join(" ")),
        None => (None, heading.split_whitespace().collect::<Vec<_>>().join(" ")),
    }
}

/// Where most lines begin.
fn margin<'a>(lines: impl Iterator<Item = &'a Placed>) -> f64 {
    most(lines.map(|placed| placed.line.left().round() as i64)) as f64
}

/// The size of the letters of most lines.
fn body(lines: &[Placed]) -> f64 {
    most(lines.iter().map(|placed| half(placed.line.size))) as f64 / 2.0
}

fn most(values: impl Iterator<Item = i64>) -> i64 {
    let mut counts: BTreeMap<i64, usize> = BTreeMap::new();
    for value in values {
        *counts.entry(value).or_default() += 1;
    }
    counts.into_iter().max_by_key(|(_, count)| *count).map_or(0, |(value, _)| value)
}

/// How the paragraphs of a document stand on its pages.
struct Layout {
    /// How far apart the lines of a paragraph are, by the size of their letters in halves of a point.
    leading: BTreeMap<i64, f64>,
    /// How far to the right its lines go.
    right: f64,
}

impl Layout {
    fn of(lines: &[Placed]) -> Layout {
        let body = body(lines);
        let is_plain = |line: &&Line| line.cells.len() == 1 && (line.size - body).abs() < 0.3;
        let mut ends: Vec<f64> =
            lines.iter().map(|placed| &placed.line).filter(is_plain).map(Line::right).collect();
        ends.sort_by(f64::total_cmp);
        // A few lines go beyond: a formula, a long name.
        let right = ends.get(ends.len() * 49 / 50).copied().unwrap_or(f64::MAX);
        Layout { leading: leading(lines), right }
    }

    /// Whether a sentence goes on from one line to the next: it is not at its end, and the first word of the next line had no room in this one.
    fn goes_on(&self, before: &Line, next: &Line) -> bool {
        let word = next.cells.first().map_or(0.0, |cell| {
            let (word, all) = (cell.text.split(' ').next().unwrap_or_default(), &cell.text);
            (cell.right - cell.left) * word.chars().count() as f64 / all.chars().count().max(1) as f64
        });
        let text = before.text();
        // Not a line of dashes, and not a row of a table before another cell of its first column.
        let is_text = text.contains(char::is_alphabetic);
        let is_in_place = before.cells.len() == 1 || next.left() > before.left() - 3.0;
        let is_full = before.right() + 0.2 * before.size + word > self.right;
        is_text && is_in_place && is_full && !is_at_its_end(&text)
    }
}

/// How far apart the lines of a paragraph are, by the size of their letters in halves of a point.
fn leading(lines: &[Placed]) -> BTreeMap<i64, f64> {
    let mut counts: BTreeMap<i64, BTreeMap<i64, usize>> = BTreeMap::new();
    for two in lines.windows(2).filter(|two| two[0].page == two[1].page) {
        let size = two[1].line.size;
        let gap = two[1].line.base - two[0].line.base;
        if (two[0].line.size - size).abs() < 0.3 && gap > 0.95 * size && gap < 1.7 * size {
            *counts.entry(half(size)).or_default().entry((gap * 4.0).round() as i64).or_default() += 1;
        }
    }
    let most = |counts: BTreeMap<i64, usize>| {
        counts.into_iter().max_by_key(|(gap, count)| (*count, -gap)).map(|(gap, _)| gap as f64 / 4.0)
    };
    counts.into_iter().filter_map(|(size, counts)| Some((size, most(counts)?))).collect()
}

fn half(size: f64) -> i64 {
    (size * 2.0).round() as i64
}

/// The blocks of some lines that follow each other.
fn blocks(lines: &[Placed], layout: &Layout) -> Vec<Block> {
    let mut found: Vec<Block> = Vec::new();
    for (i, placed) in lines.iter().enumerate() {
        let next = lines.get(i + 1);
        let joins = found.last().is_some_and(|block| joins(block, placed, next, layout));
        match found.last_mut().filter(|_| joins) {
            Some(block) => block.lines.push(placed.clone()),
            None => found.push(Block { lines: vec![placed.clone()] }),
        }
    }
    found
}

/// Whether a line goes on with the block before it.
fn joins(block: &Block, placed: &Placed, next: Option<&Placed>, layout: &Layout) -> bool {
    let (Some(first), Some(last)) = (block.lines.first(), block.lines.last()) else { return false };
    let (line, before) = (&placed.line, &last.line);
    let size = line.size;
    let text = line.text();
    if (before.size - size).abs() > 0.6 || line.is_turned != before.is_turned || part(&text).is_some() {
        return false;
    }
    let gap = line.base - before.base;
    let usual = layout.leading.get(&half(size)).copied().unwrap_or(1.2 * size);
    let is_same_page = last.page == placed.page;
    let is_below = match is_same_page {
        true => (0.0..=usual + 0.25 * size).contains(&gap),
        false => {
            (line.left() - before.left()).abs() < 3.0 || block.lines.len() == 1 && is_item(&before.text())
        }
    };
    // Then it says nothing how the line looks: in `modulo the prime number` and `q. A technique for …` it is no item, and a line of names that
    // are bold is no heading. But an item can follow the one before it that has a full line.
    let is_next = (line.left() - first.line.left()).abs() < 8.0 && is_next_item(&first.line.text(), &text);
    let goes_on = is_below && layout.goes_on(before, line) && !is_next;
    if is_item(&text) && !goes_on {
        return false;
    }
    // The line with the name of an algorithm stands alone.
    if part(&first.line.text()).is_some() && block.lines.len() == 1 {
        return line.left() > before.left() + 3.0 && gap < 1.3 * size;
    }
    // A notation in bold letters, and what is no notation. The first line of a definition can be bold for the most part.
    let is_other = line.is_bold != before.is_bold && !defines(before) || line.is_fixed != before.is_fixed;
    if is_other && !goes_on {
        return false;
    }
    if !is_same_page {
        return is_below && (!is_at_its_end(&before.text()) || text.starts_with(char::is_lowercase));
    }
    // Papers begin a paragraph with an indentation and no gap.
    let is_indented = line.left() > before.left() + 0.8 * size
        && next.is_some_and(|next| next.page == placed.page && next.line.left() < line.left() - 0.8 * size)
        && !is_item(&first.line.text())
        && !line.is_bold
        && !line.is_fixed;
    is_below && (goes_on || !is_indented)
}

/// Whether a line ends as a sentence does, or before a list.
fn is_at_its_end(line: &str) -> bool {
    line.trim_end_matches(['"', '”', ')', ']', '\'', '’']).ends_with(['.', ':', '!', '?', ';'])
}

/// The number of the algorithm that a line names: `Algorithm 9 NTT(f)` (FIPS 203, 4.3), `Algorithm 1: X •Y` and
/// `Algorithm 3: GCTR_K (ICB, X)` (SP 800-38D, 6.3 and 6.5). In a sentence the number has another word behind it: "Algorithm 12 begins in
/// lines 1 through 3 by signing M" (FIPS 205, 7.1).
pub fn part(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("Algorithm ")?;
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    let (number, after) = rest.split_at(digits);
    let is_marked = after.starts_with(':') && !after.contains(". ") && !after.ends_with('.');
    let name = after.trim_start_matches(':').trim_start().split(' ').next().unwrap_or_default();
    let is_call =
        after.starts_with(' ') && name.contains('(') && !name.starts_with('(') && !after.contains(". . .");
    (digits > 0 && (is_marked || is_call)).then_some(number)
}

/// The signs before the items of a list.
const SIGNS: [char; 8] = ['•', '–', '—', '▪', '◦', '∙', '·', '○'];

/// Whether a line begins with a mark, a number or a letter as an item of a list does.
pub fn is_item(text: &str) -> bool {
    let word = text.split(' ').next().unwrap_or_default();
    if word.chars().count() == 1 && word.starts_with(SIGNS) {
        return true;
    }
    let Some(inside) = inside_of_a_mark(word) else { return false };
    let is_number = !inside.is_empty() && inside.len() < 4 && inside.bytes().all(|b| b.is_ascii_digit());
    let is_letter = inside.len() == 1 && inside.bytes().all(|b| b.is_ascii_alphabetic());
    let is_roman = !inside.is_empty() && inside.len() < 5 && inside.bytes().all(|b| b"ivx".contains(&b));
    is_number || is_letter || is_roman
}

/// `a` of `a)`, `(a)`, `a.` and `a:`.
fn inside_of_a_mark(word: &str) -> Option<&str> {
    word.strip_suffix(['.', ')', ':']).map(|inside| inside.trim_start_matches('('))
}

/// Whether an item can be the next one behind another: `b)` behind `a)`, `4:` behind `3:`, and each sign behind the same.
fn is_next_item(before: &str, line: &str) -> bool {
    const ROMAN: [&str; 12] = ["i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii"];
    let [before, own] = [before, line].map(|line| line.split(' ').next().unwrap_or_default());
    if before == own {
        return own.chars().count() == 1 && own.starts_with(SIGNS);
    }
    let Some((before, own)) = inside_of_a_mark(before).zip(inside_of_a_mark(own)) else { return false };
    let number = |word: &str| word.parse::<u32>().ok();
    let letter = |word: &str| (word.len() == 1).then(|| u32::from(word.as_bytes()[0]));
    let roman = |word: &str| ROMAN.iter().position(|own| *own == word).map(|at| at as u32);
    let is_next = |of: &dyn Fn(&str) -> Option<u32>| of(before).zip(of(own)).is_some_and(|(a, b)| a + 1 == b);
    is_next(&number) || is_next(&letter) || is_next(&roman)
}

#[cfg(test)]
mod tests {
    /// spec 004 FR25: whoever takes glyphs out of a page before its lines are made leaves the others with their names: those that nobody knows are told by
    /// their font and code, and not by their place.
    #[test]
    fn drawings_are_taken_out_first() {
        let page = "BT /F 10 Tf 20 150 Td (A) Tj 0 -50 Td (B) Tj ET";
        let file = crate::content::tests::bytes_of(page);
        let read = |take: fn(&mut Shown)| {
            let document = Document::read_without(file.clone(), &Names::small(), |number, shown| {
                assert_eq!(number, 1);
                take(shown);
                Ok(())
            });
            let document = document.unwrap();
            (document.front.iter().map(|block| block.lines.len()).sum::<usize>(), document.unknown)
        };
        let unknown = BTreeMap::from([(("Own".to_string(), 65), 1), (("Own".to_string(), 66), 1)]);
        assert_eq!(read(|_| {}), (2, unknown.clone()));
        assert_eq!(read(|shown| drop(shown.glyphs.remove(0))), (1, unknown.clone()));
        assert_eq!(read(|shown| shown.glyphs.clear()), (0, unknown));
    }

    use super::*;

    /// A PDF with these pages, each a list of texts with their places and the font: `F1` is Times, `F2` its bold one, and `F3` a font of
    /// two bytes with a map. A text whose font has a `*` behind it is one that the file marks as a header, and one with a `+` lies on its side.
    fn pdf(pages: &[&[(&str, f64, f64, &str)]], outline: &[(&str, usize)]) -> Vec<u8> {
        let mut objects: Vec<String> = Vec::new();
        let kids: Vec<String> = (0..pages.len()).map(|i| format!("{} 0 R", 10 + 2 * i)).collect();
        let entry = |(i, (title, page)): (usize, &(&str, usize))| {
            let next = if i + 1 < outline.len() { format!("/Next {} 0 R", 101 + i) } else { String::new() };
            format!(
                "{} 0 obj << /Title ({title}) /Dest [{} 0 R /XYZ 0 700 0] {next} >> endobj\n",
                100 + i,
                8 + 2 * page
            )
        };
        let outlines: String = outline.iter().enumerate().map(entry).collect();
        let first = if outline.is_empty() { "" } else { "/First 100 0 R" };
        objects.push("1 0 obj << /Type /Catalog /Pages 2 0 R /Outlines 3 0 R >> endobj\n".into());
        let fonts = "<< /F1 4 0 R /F2 5 0 R /F3 6 0 R >>";
        objects.push(format!(
            "2 0 obj << /Kids [{}] /MediaBox [0 0 600 800] /Resources << /Font {fonts} >> >> endobj\n",
            kids.join(" ")
        ));
        objects.push(format!("3 0 obj << {first} >> endobj\n{outlines}"));
        let widths = "500 ".repeat(224);
        for (number, name) in [(4, "Times-Roman"), (5, "Times-Bold")] {
            let font = "/Type /Font /Subtype /Type1 /Encoding /WinAnsiEncoding /FirstChar 32";
            objects
                .push(format!("{number} 0 obj << {font} /BaseFont /{name} /Widths [{widths}] >> endobj\n"));
        }
        objects.push("6 0 obj << /Subtype /Type0 /BaseFont /ABCDEF+Math /Encoding /Identity-H /DescendantFonts [7 0 R] /ToUnicode 8 0 R >> endobj\n".into());
        objects
            .push("7 0 obj << /Subtype /CIDFontType2 /DW 1000 /W [1 [500 600] 5 6 700] >> endobj\n".into());
        let map = "1 beginbfchar <0001> <2208> endbfchar";
        objects.push(format!("8 0 obj << /Length {} >> stream\n{map}\nendstream endobj\n", map.len()));
        for (i, texts) in pages.iter().enumerate() {
            let show = |(text, x, y, font): &(&str, f64, f64, &str)| {
                let own = font.trim_end_matches(['*', '+']);
                let turn = if font.ends_with('+') { "0 1 -1 0" } else { "1 0 0 1" };
                let shown = format!("BT /{own} 10 Tf {turn} {x} {y} Tm {text} Tj ET\n");
                let is_marked = font.ends_with('*');
                if is_marked { format!("/Artifact << /Type /Pagination >> BDC {shown}EMC\n") } else { shown }
            };
            let contents: String = texts.iter().map(show).collect();
            objects.push(format!(
                "{} 0 obj << /Type /Page /Contents {} 0 R >> endobj\n",
                10 + 2 * i,
                11 + 2 * i
            ));
            // A length that is wrong, as some writers have it.
            objects
                .push(format!("{} 0 obj << /Length 1 >> stream\n{contents}endstream endobj\n", 11 + 2 * i));
        }
        let mut file = b"%PDF-1.4\n".to_vec();
        let mut table = String::new();
        for object in objects.iter().flat_map(|part| part.split_inclusive("endobj\n")) {
            let number = object.split(' ').next().unwrap();
            table += &format!("{number} 1\n{:010} 00000 n \n", file.len());
            file.extend(object.as_bytes());
        }
        let at = file.len();
        file.extend(
            format!(
                "xref\n0 1\n0000000000 65535 f \n{table}trailer << /Root 1 0 R >>\nstartxref\n{at}\n%%EOF"
            )
            .bytes(),
        );
        file
    }

    fn read(pages: &[&[(&str, f64, f64, &str)]], outline: &[(&str, usize)]) -> Document {
        Document::read(pdf(pages, outline), &Names::small()).unwrap()
    }

    fn shown(document: &Document) -> Vec<String> {
        let of = |section: &Section| {
            let blocks: Vec<String> =
                section.blocks.iter().map(|block| block.text().replace('\n', "/")).collect();
            format!("{} {}: {}", section.name, section.title, blocks.join(" | "))
        };
        document.sections.iter().map(of).collect()
    }

    /// spec 004 FR25: a small file is read into its sections and paragraphs, without the headers and footers of its pages, and a
    /// paragraph that a page cuts in two is whole.
    #[test]
    fn a_document_is_read() {
        let pages: [&[(&str, f64, f64, &str)]; 4] = [
            &[
                ("(A Standard 2.0)", 60.0, 780.0, "F1"),
                ("(1   Scope)", 60.0, 700.0, "F2"),
                ("(This text is about keys, and what they)", 60.0, 680.0, "F1"),
                ("(are for: x )", 60.0, 668.0, "F1"),
                ("<0001>", 115.0, 668.0, "F3"),
                ("(S.)", 125.0, 668.0, "F1"),
                ("(1\\) first)", 80.0, 650.0, "F1"),
                ("(2\\) second, which goes on in)", 80.0, 638.0, "F1"),
                ("(1)", 300.0, 20.0, "F1"),
            ],
            &[
                ("(A Standard 2.0)", 60.0, 780.0, "F1"),
                ("(another line)", 80.0, 700.0, "F1"),
                ("(2   Keys)", 60.0, 660.0, "F2"),
                ("(2.1)", 60.0, 640.0, "F2"),
                ("(A key shall have 32 bytes.)", 100.0, 640.0, "F1"),
                ("(2)", 300.0, 20.0, "F1"),
            ],
            &[
                ("(A Standard 2.0)", 60.0, 780.0, "F1"),
                ("(2.2)", 60.0, 700.0, "F2"),
                ("(More.)", 100.0, 700.0, "F1"),
                ("(3)", 300.0, 20.0, "F1"),
            ],
            &[
                ("(A Standard 2.0)", 60.0, 780.0, "F1"),
                ("(References)", 60.0, 700.0, "F2"),
                ("(None.)", 60.0, 680.0, "F1"),
                ("(4)", 300.0, 20.0, "F1"),
            ],
        ];
        let expected = [
            "1 Scope: This text is about keys, and what they/are for: x ∈ S. | 1) first | 2) second, which goes on in/another line",
            "2 Keys: ",
            "2.1 : 2.1   A key shall have 32 bytes.",
            "2.2 : 2.2   More.",
        ];
        let with_outline = read(&pages, &[("1 Scope", 1), ("2 Keys", 2), ("References", 4)]);
        assert_eq!(shown(&with_outline)[..4], expected);
        assert_eq!(shown(&with_outline)[4], "References References: None.");
        assert!(with_outline.missing.is_empty() && with_outline.unknown.is_empty());
        assert_eq!(with_outline.edges.len(), 8);
        // Without an outline the numbers say which sections there are.
        assert_eq!(shown(&read(&pages, &[]))[..3], expected[..3]);
        // An entry that is nowhere is told.
        assert_eq!(read(&pages, &[("1 Scope", 1), ("7 Nothing", 2)]).missing, ["7 Nothing"]);
    }

    /// spec 004 FR25: a text's own table of contents says which clauses it has, and the list of its editions that a Recommendation of the ITU begins with is none: `2.0`
    /// and the date of X.660's second edition is no clause 2.0.
    #[test]
    fn editions_are_no_contents() {
        let front: &[(&str, f64, f64, &str)] = &[
            ("(1.0)", 60.0, 700.0, "F1"),
            ("(ITU-T K.1   1992-09-10)", 120.0, 700.0, "F1"),
            ("(7)", 400.0, 700.0, "F1"),
            ("(2.0)", 60.0, 680.0, "F1"),
            ("(ITU-T K.1   2004-08-22)", 120.0, 680.0, "F1"),
            ("(17)", 400.0, 680.0, "F1"),
            ("(1   Scope ............... 2)", 60.0, 640.0, "F1"),
            ("(9   Keys since 1992 ............... 2)", 60.0, 620.0, "F1"),
        ];
        let text: &[(&str, f64, f64, &str)] =
            &[("(1   Scope)", 60.0, 700.0, "F2"), ("(Of keys.)", 60.0, 680.0, "F1")];
        assert_eq!(read(&[front, text], &[("1 Scope", 2)]).missing, ["9 Keys since"]);
    }

    fn names(document: &Document) -> Vec<&str> {
        document.sections.iter().map(|section| section.name.as_str()).collect()
    }

    /// spec 004 FR25: an annex and its first clause can have the same title, as four annexes of H.222.0 do. The line with the number is
    /// that of the clause.
    #[test]
    fn annexes_have_the_title_of_a_clause() {
        let page: &[(&str, f64, f64, &str)] = &[
            ("(1   Scope)", 60.0, 700.0, "F2"),
            ("(Annex A)", 280.0, 660.0, "F2"),
            ("(Models)", 280.0, 640.0, "F2"),
            ("(\\(This annex is for those who build.\\))", 200.0, 620.0, "F1"),
            ("(A.1   Models)", 60.0, 600.0, "F2"),
            ("(Of keys.)", 60.0, 580.0, "F1"),
        ];
        let document = read(&[page], &[("1 Scope", 1), ("Annex A Models", 1), ("A.1 Models", 1)]);
        let expected =
            ["1 Scope: ", "A Models: (This annex is for those who build.)", "A.1 Models: Of keys."];
        assert_eq!(shown(&document), expected);
    }

    /// spec 004 FR25: an appendix that counts its sections from 1 has them as everybody cites them, as Appendix A of GLSL ES 1.00. One whose first section is no 1 has the numbers that stand there, and so has a text whose
    /// title begins with a letter.
    #[test]
    fn appendices_count_their_own_sections() {
        let page = |title: &'static str, first: &'static str, second: &'static str| {
            vec![
                (title, 60.0, 740.0, "F2"),
                ("(1   Scope)", 60.0, 700.0, "F2"),
                ("(2   Keys)", 60.0, 660.0, "F2"),
                ("(A   Limits)", 60.0, 620.0, "F2"),
                (first, 60.0, 580.0, "F2"),
                (second, 60.0, 540.0, "F2"),
                ("(Of keys.)", 60.0, 520.0, "F1"),
            ]
        };
        let outline = [("1 Scope", 1), ("2 Keys", 1), ("A Limits", 1)];
        let own = page("(Of keys)", "(1   Loops)", "(2   Arrays)");
        assert_eq!(names(&read(&[&own], &outline)), ["1", "2", "A", "A.1", "A.2"]);
        let whole = page("(Of keys)", "(A.1   Loops)", "(A.2   Arrays)");
        assert_eq!(names(&read(&[&whole], &outline)), ["1", "2", "A", "A.1", "A.2"]);
    }

    /// spec 004 FR25: an entry of the outline that is a table's, as `6.3 Vertex Array Data` of OpenGL ES 3.0, is no section that is missing. Another entry that is nowhere is.
    #[test]
    fn tables_of_the_outline_are_no_sections() {
        let page: &[(&str, f64, f64, &str)] = &[
            ("(1   Scope)", 60.0, 700.0, "F2"),
            ("(Of keys.)", 60.0, 680.0, "F1"),
            ("(Table 6.3. Keys)", 60.0, 660.0, "F1"),
        ];
        let missing = |title: &str| read(&[page], &[("1 Scope", 1), (title, 1)]).missing;
        assert_eq!(missing("6.3 Keys"), [""; 0]);
        assert_eq!(missing("6.4 Keys"), ["6.4 Keys"]);
    }

    /// spec 004 FR25: an appendix with a Roman number is called by that and not by its title, as Appendix II of T.4.
    #[test]
    fn appendices_have_roman_numbers() {
        let page: &[(&str, f64, f64, &str)] = &[
            ("(1   Scope)", 60.0, 700.0, "F2"),
            ("(Appendix II)", 280.0, 660.0, "F2"),
            ("(Signs)", 280.0, 640.0, "F2"),
            ("(Of keys.)", 60.0, 620.0, "F1"),
        ];
        let document = read(&[page], &[("1 Scope", 1), ("Appendix II Signs", 1)]);
        assert_eq!(names(&document), ["1", "Appendix II"]);
        assert_eq!(
            [name("Appendix III"), name("Appendix of keys"), name("Introduction")],
            ["Appendix III", "Appendix of keys", "Introduction"]
        );
    }

    /// spec 004 FR25: the name of a production can read like the title of the next clause: `SubtypeElements` stands in X.680, 50.6, in
    /// front of clause 51. The heading is the line with the number.
    #[test]
    fn a_heading_has_its_number() {
        let page: &[(&str, f64, f64, &str)] = &[
            ("(1   Elements)", 60.0, 700.0, "F2"),
            ("(KeyElements)", 100.0, 680.0, "F2"),
            ("(1.1)", 60.0, 660.0, "F2"),
            ("(They have an order.)", 100.0, 660.0, "F1"),
            ("(2   Key elements)", 60.0, 640.0, "F2"),
            ("(They have none.)", 60.0, 620.0, "F1"),
        ];
        let expected =
            ["1 Elements: KeyElements", "1.1 : 1.1   They have an order.", "2 Key elements: They have none."];
        assert_eq!(shown(&read(&[page], &[("1 Elements", 1), ("2 Key elements", 1)])), expected);
    }

    /// spec 004 FR25: a number with a mistake is told by those around it, and stays as it is written: X.509 has 3.3.23 between 3.5.22 and
    /// 3.5.24, and SM2's standard A.2.4.1.2 behind A.2.1.4.1. One that follows none is told.
    #[test]
    fn numbers_with_a_mistake() {
        let numbered = |numbers: &[&str]| {
            let lines: Vec<String> = numbers.iter().map(|number| format!("({number}   Of keys)")).collect();
            let page: Vec<(&str, f64, f64, &str)> = lines
                .iter()
                .enumerate()
                .map(|(i, line)| (line.as_str(), 60.0, 700.0 - 20.0 * i as f64, "F2"))
                .collect();
            let documents = [read(&[&page], &[]), read(&[&page], &[("1 Of keys", 1)])];
            documents.map(|document| {
                let over: Vec<&str> = document
                    .passed_over
                    .iter()
                    .map(|(_, line)| line.split(' ').next().unwrap_or_default())
                    .collect();
                (names(&document).join(" "), over.join(" "))
            })
        };
        let all = |names: &str, over: &str| [0, 1].map(|_| (names.to_string(), over.to_string()));
        assert_eq!(numbered(&["1", "2", "2.1", "2.2", "1.3", "2.4", "3"]), all("1 2 2.1 2.2 1.3 2.4 3", ""));
        assert_eq!(numbered(&["1", "1.1", "1.1.1", "1.2.1", "1.1.3"]), all("1 1.1 1.1.1 1.2.1 1.1.3", ""));
        assert_eq!(numbered(&["1", "2", "7", "2.1", "3"]), all("1 2 2.1 3", "7"));
        // T.81 has no Annex I.
        assert_eq!(
            numbered(&["1", "Annex A", "Annex C"]).map(|(names, over)| names + &over),
            ["1 AAnnex"; 2]
        );
        let letters = ["1", "Annex A", "Annex B", "Annex C", "Annex D", "Annex E", "Annex F", "Annex G"];
        let more = ["Annex H", "H.1", "Annex J", "J.1", "Annex K"];
        assert_eq!(numbered(&[&letters[..], &more].concat()), all("1 A B C D E F G H H.1 J J.1 K", ""));
    }

    /// spec 004 FR25: the items of a list can have their numbers in bold letters at the margin, as those of T.88's clause 7.3 do. They are no
    /// headings, and nobody misses them.
    #[test]
    fn items_with_bold_numbers_are_no_headings() {
        let page: &[(&str, f64, f64, &str)] = &[
            ("(1   Kinds)", 60.0, 700.0, "F2"),
            ("(They have these numbers:)", 60.0, 680.0, "F1"),
            ("(0)", 60.0, 660.0, "F2"),
            ("(Keys)", 100.0, 660.0, "F1"),
            ("(14)", 60.0, 640.0, "F2"),
            ("(Others)", 100.0, 640.0, "F1"),
            ("(2   Keys)", 60.0, 620.0, "F2"),
            ("(They open.)", 60.0, 600.0, "F1"),
        ];
        let document = read(&[page], &[("1 Kinds", 1), ("2 Keys", 1)]);
        assert_eq!((names(&document).join(" "), document.passed_over), ("1 2".to_string(), vec![]));
    }

    /// spec 004 FR25: a definition's term is bold, and what it says of it is no title, however much of the line the term has.
    #[test]
    fn terms_are_no_titles() {
        let page: &[(&str, f64, f64, &str)] = &[
            ("(1   Terms)", 60.0, 700.0, "F2"),
            ("(1.1   long term private key:)", 60.0, 680.0, "F2"),
            ("(One kept for)", 205.0, 680.0, "F1"),
            ("(years.)", 60.0, 668.0, "F1"),
            ("(1.2   Keys: two kinds)", 60.0, 640.0, "F2"),
            ("(Of both.)", 60.0, 620.0, "F1"),
        ];
        let expected = [
            "1 Terms: ",
            "1.1 : 1.1   long term private key: One kept for/years.",
            "1.2 Keys: two kinds: Of both.",
        ];
        assert_eq!(shown(&read(&[page], &[])), expected);
    }

    /// spec 004 FR25: a header can be in one piece with the title of a section, as in SEC 2, and the mark of one can be forgotten on a
    /// page, as in FIPS 197. The pages on the left can have another margin, as those of the ICC's profile format.
    #[test]
    fn headers_of_every_kind() {
        let head = "(A Standard Of Keys 2.0)";
        let pages: [&[(&str, f64, f64, &str)]; 5] = [
            &[(head, 60.0, 780.0, "F1"), ("(1   Scope)", 60.0, 700.0, "F2"), ("(First.)", 60.0, 680.0, "F1")],
            &[
                (head, 90.0, 780.0, "F1"),
                ("(2   Terms)", 90.0, 700.0, "F2"),
                ("(Second.)", 90.0, 680.0, "F1"),
            ],
            &[(head, 60.0, 780.0, "F1"), ("(3   Keys)", 60.0, 700.0, "F2"), ("(Third.)", 60.0, 680.0, "F1")],
            &[
                ("(A Standard Of Keys 2.0 4 Uses)", 90.0, 780.0, "F1"),
                ("(4   Uses)", 90.0, 700.0, "F2"),
                ("(Fourth.)", 90.0, 680.0, "F1"),
            ],
            &[("(4 Uses A Standard Of Keys 2.0)", 60.0, 780.0, "F1"), ("(Fifth.)", 60.0, 680.0, "F1")],
        ];
        let expected = ["1 Scope: First.", "2 Terms: Second.", "3 Keys: Third.", "4 Uses: Fourth. | Fifth."];
        assert_eq!(shown(&read(&pages, &[])), expected);
        let pages: [&[(&str, f64, f64, &str)]; 4] = [
            &[
                (head, 60.0, 780.0, "F1*"),
                ("(1   Scope)", 60.0, 700.0, "F2"),
                ("(First.)", 60.0, 680.0, "F1"),
            ],
            &[
                (head, 60.0, 780.0, "F1*"),
                ("(2   Terms)", 60.0, 700.0, "F2"),
                ("(Second.)", 60.0, 680.0, "F1"),
            ],
            &[(head, 60.0, 780.0, "F1"), ("(Third.)", 60.0, 680.0, "F1")],
            // What stands there once and is not marked is text.
            &[("(Of the keys and more)", 60.0, 780.0, "F1"), ("(Fourth.)", 60.0, 680.0, "F1")],
        ];
        let expected = ["1 Scope: First.", "2 Terms: Second. | Third. | Of the keys and more | Fourth."];
        assert_eq!(shown(&read(&pages, &[])), expected);
    }

    /// spec 004 FR25: a page can have the number of its section or chapter above the text and its own beside it, as Adobe's manuals do. That is told by its place: one
    /// height on most pages, and the same words on several of them, or the number that the page has to have.
    #[test]
    fn headers_with_numbers_of_sections() {
        let texts = ["One.", "Two.", "Three.", "Four.", "Five.", "Six.", "Seven.", "Eight.", "Nine."];
        let bodies = texts.map(|text| format!("({text})"));
        let chapter = |i: usize| if i % 2 == 0 { "(CHAPTER 1)" } else { "(1.1   Keys)" };
        let numbers: Vec<String> = (0..texts.len()).map(|i| format!("(1 Keys {})", i + 7)).collect();
        for has_chapters in [true, false] {
            let pages: Vec<Vec<(&str, f64, f64, &str)>> = (0..texts.len())
                .map(|i| {
                    let mut page = if has_chapters {
                        vec![(chapter(i), 60.0, 780.0, "F2")]
                    } else {
                        vec![("(1 Keys)", 60.0, 20.0, "F2"), (&numbers[i][8..], 300.0, 20.0, "F2")]
                    };
                    if i == 0 {
                        page.push(("(1   Keys)", 60.0, 700.0, "F2"));
                    }
                    page.push((bodies[i].as_str(), 60.0, 680.0, "F1"));
                    page
                })
                .collect();
            let numbers: Vec<String> = numbers.iter().map(|number| format!("({}", &number[8..])).collect();
            let pages: Vec<Vec<(&str, f64, f64, &str)>> = pages
                .into_iter()
                .enumerate()
                .map(|(i, page)| {
                    let own = |(text, x, y, font)| {
                        if x == 300.0 { (numbers[i].as_str(), x, y, font) } else { (text, x, y, font) }
                    };
                    page.into_iter().map(own).collect()
                })
                .collect();
            let pages: Vec<&[(&str, f64, f64, &str)]> = pages.iter().map(Vec::as_slice).collect();
            let document = read(&pages, &[]);
            assert_eq!(shown(&document), [format!("1 Keys: {}", texts.join(" | "))], "{has_chapters}");
            assert_eq!(document.passed_over, []);
        }
    }

    /// spec 004 FR25: rows of tables with numbers at both ends are no table of contents, wherever they stand, and a line that begins with the end of a reference, `2.3) in
    /// the array`, is no heading.
    #[test]
    fn what_only_looks_like_a_heading() {
        let front: &[(&str, f64, f64, &str)] = &[
            ("(1   Keys)", 60.0, 700.0, "F2"),
            ("(4)", 300.0, 700.0, "F2"),
            ("(Tables)", 60.0, 660.0, "F2"),
            ("(1.5   Sizes)", 60.0, 640.0, "F1"),
            ("(9)", 300.0, 640.0, "F1"),
        ];
        let page: &[(&str, f64, f64, &str)] = &[
            ("(1   Keys)", 60.0, 700.0, "F2"),
            ("(Each is one of those that are described in section)", 60.0, 680.0, "F1"),
            ("(1.1\\) in the array.)", 60.0, 668.0, "F2"),
            ("(2   operators   sizes 13 to)", 60.0, 640.0, "F1"),
            ("(18)", 300.0, 640.0, "F1"),
        ];
        let document = read(&[front, page, page], &[]);
        assert_eq!(document.missing, Vec::<String>::new());
        assert_eq!(document.sections[0].name, "1");
        assert!(document.sections.iter().all(|section| section.name != "1.1"));
    }

    /// spec 004 FR25: the line that names an algorithm, and sentences that are about one.
    #[test]
    fn algorithms_have_names() {
        for (line, number) in [
            // FIPS 203, 4.3; SP 800-38D, 6.3 and 6.5; FIPS 203, 4.1; FIPS 205, 7.1. The last two are made up.
            ("Algorithm 9 NTT(f)", Some("9")),
            ("Algorithm 1: X •Y", Some("1")),
            ("Algorithm 3: GCTR_K (ICB, X)", Some("3")),
            ("Algorithm 2 SHAKE128example(str_1, …, str_m, b_1, …, b_ℓ)", Some("2")),
            (
                "Algorithm 12 begins in lines 1 through 3 by signing M with the specified XMSS key using the",
                None,
            ),
            ("Algorithm 9 (see Section 4.3).", None),
            ("Algorithm 1 below computes a product.", None),
        ] {
            assert_eq!(part(line), number, "{line}");
        }
    }

    /// spec 004 FR25: a sentence goes on in the next line where the word that begins that line had no room in the one before, however it looks:
    /// it can be a name in bold letters, or begin as an item does. An item behind a full line follows the one before it.
    #[test]
    fn sentences_go_on_in_the_next_line() {
        const FULL: &str =
            "The prime of this curve is the one of the document that defines the group, and its order is";
        /// A line as long as that one, which ends with these words.
        fn full(start: &str, end: &str) -> String {
            format!("{start}{} {end}", &FULL[..FULL.len() - start.len() - end.len() - 1])
        }
        // How many paragraphs the lines are.
        let count = |lines: &[(&str, &'static str)]| {
            let texts: Vec<String> = [FULL, FULL]
                .into_iter()
                .chain(lines.iter().map(|(text, _)| *text))
                .map(|text| format!("({text})"))
                .collect();
            let fonts = ["F1", "F1"].into_iter().chain(lines.iter().map(|(_, font)| *font));
            let mut page = vec![("(1   Scope)", 60.0, 700.0, "F2")];
            for (i, (text, font)) in texts.iter().zip(fonts).enumerate() {
                page.push((text.as_str(), 60.0, if i < 2 { 680.0 } else { 660.0 } - 12.0 * i as f64, font));
            }
            read(&[&page], &[]).sections[0].blocks.len() - 1
        };
        let prime = full("", "the prime");
        assert_eq!(count(&[(&prime, "F1"), ("q. It is odd.", "F1")]), 1);
        assert_eq!(count(&[(&prime, "F1"), ("modulusOfTheKey of it.", "F2")]), 1);
        // Not behind a short line, nor behind the end of a sentence.
        assert_eq!(count(&[("The prime", "F1"), ("q. It is odd.", "F1")]), 2);
        assert_eq!(count(&[("The prime", "F1"), ("Modulus", "F2")]), 2);
        assert_eq!(count(&[(&full("", "so."), "F1"), ("q. It is odd.", "F1")]), 2);
        // The next item of a list.
        assert_eq!(count(&[(&full("1. ", "and so"), "F1"), ("2. It is odd.", "F1")]), 2);
        assert_eq!(count(&[(&full("1. ", "and so"), "F1"), ("7. It is odd.", "F1")]), 1);
    }

    /// spec 004 FR25: which lines begin an item of a list.
    #[test]
    fn items_have_marks() {
        for line in ["a) x", "1. x", "(iv) x", "• x", "– x", "12: end for"] {
            assert!(is_item(line), "{line}");
        }
        for line in ["see 3. x", "x", "1234. x", "abc) x", "3 x"] {
            assert!(!is_item(line), "{line}");
        }
    }
}
