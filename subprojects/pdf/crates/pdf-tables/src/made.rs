//! A small text of the form that ISO 32000-2 has, made for tests: a tagged PDF with headings, paragraphs and tables, and corrections that stand
//! on its pages. So the whole way from a file to Lean is tried without the text itself, which is not here (spec 003 FR14).

use std::fmt::Write as _;

use pdf_text::Names;

use crate::Text;
use crate::entries::said;
use crate::phrases::Phrases;
use crate::text::{Cell, Whole};
use crate::words::print;

/// A part of the text. In its words `*` begins and ends bold letters, `_` italic ones, and a line feed ends a paragraph of a cell.
enum Part {
    Heading(&'static str),
    Paragraph(&'static str),
    /// Rows of cells, the first of them the head.
    Table(Vec<Vec<&'static str>>),
    NewPage,
}

/// A correction or a remark: where it stands, behind which words, and what it says. One with nothing to stand behind is a remark, and the
/// words between the two bars are struck out.
struct Note {
    behind: &'static str,
    struck: &'static str,
    says: &'static str,
    is_remark: bool,
}

/// How far a letter goes, and a line down.
const WIDE: f64 = 5.0;
const DOWN: f64 = 12.0;

#[derive(Default)]
struct Maker {
    /// The contents of each page.
    pages: Vec<String>,
    /// Where each run of letters stands, with its page.
    shown: Vec<(String, usize, f64, f64)>,
    down: f64,
    marks: usize,
}

impl Maker {
    /// The marked content with these words, each paragraph on its own line, and the element that it is.
    fn paragraph(&mut self, kind: &str, words: &str) -> String {
        let page = self.pages.len() - 1;
        self.down += DOWN;
        let mut across = 60.0;
        let number = self.marks;
        self.marks += 1;
        let mut contents = format!("/P << /MCID {number} >> BDC\n");
        let mut font = 1;
        let mut run = String::new();
        let mut runs = Vec::new();
        for c in words.chars().chain(['\0']) {
            let next = match c {
                '*' => Some(if font == 2 { 1 } else { 2 }),
                '_' => Some(if font == 3 { 1 } else { 3 }),
                '\0' => Some(0),
                _ => None,
            };
            match next {
                Some(next) => runs.push((std::mem::take(&mut run), std::mem::replace(&mut font, next))),
                None => run.push(c),
            }
        }
        for (run, font) in runs.into_iter().filter(|(run, _)| !run.is_empty()) {
            let escaped = run.replace('\\', "\\\\").replace('(', "\\(").replace(')', "\\)");
            let y = 800.0 - self.down;
            let _ = writeln!(contents, "BT /F{font} 10 Tf 1 0 0 1 {across} {y} Tm ({escaped}) Tj ET");
            self.shown.push((run.clone(), page, across, self.down));
            across += WIDE * run.chars().count() as f64;
        }
        self.pages[page] += &format!("{contents}EMC\n");
        format!("<< /S /{kind} /Pg {} 0 R /K {number} >>", 100 + page)
    }

    fn part(&mut self, part: &Part) -> String {
        match part {
            Part::Heading(words) => self.paragraph("H2", words),
            Part::Paragraph(words) => self.paragraph("P", words),
            Part::Table(rows) => {
                let mut row = |cells: &Vec<&str>| {
                    let mut cell = |words: &&str| {
                        let paragraphs: Vec<String> =
                            words.split('\n').map(|one| self.paragraph("P", one)).collect();
                        format!("<< /S /TD /K [{}] >>", paragraphs.join(" "))
                    };
                    let cells: Vec<String> = cells.iter().map(&mut cell).collect();
                    format!("<< /S /TR /K [{}] >>", cells.join(" "))
                };
                let head = row(&rows[0]);
                let body: Vec<String> = rows[1..].iter().map(&mut row).collect();
                format!(
                    "<< /S /Table /K [<< /S /THead /K {head} >> << /S /TBody /K [{}] >>] >>",
                    body.join(" ")
                )
            }
            Part::NewPage => {
                self.pages.push(String::new());
                (self.down, self.marks) = (0.0, 0);
                String::new()
            }
        }
    }

    /// Where some words end: the page, and how far across and down.
    fn end_of(&self, words: &str) -> (usize, f64, f64) {
        let found = self.shown.iter().find_map(|(run, page, across, down)| {
            let at = run.find(words)?;
            let count = run[..at + words.len()].chars().count();
            Some((*page, across + WIDE * count as f64, *down))
        });
        found.unwrap_or_else(|| panic!("nothing has the words `{words}`"))
    }
}

/// The file. The notes are the objects from 500 on, two for each.
fn pdf(parts: &[Part], notes: &[Note]) -> Vec<u8> {
    let mut maker = Maker { pages: vec![String::new()], ..Maker::default() };
    let structure: Vec<String> = parts.iter().map(|part| maker.part(part)).collect();
    let mut annotations: Vec<Vec<usize>> = vec![Vec::new(); maker.pages.len()];
    let mut objects: Vec<(usize, String)> = Vec::new();
    for (i, note) in notes.iter().enumerate() {
        let number = 500 + 2 * i;
        let (page, across, down) = maker.end_of(&format!("{}{}", note.behind, note.struck));
        let base = 800.0 - down;
        let kind = if note.is_remark { "Text" } else { "Caret" };
        let place = format!("[{} {} {} {}]", across - 1.0, base - 3.0, across + 1.0, base + 3.0);
        objects.push((
            number,
            format!("<< /Subtype /{kind} /Subj (Issue) /Rect {place} /Contents ({}) >>", note.says),
        ));
        annotations[page].push(number);
        if !note.struck.is_empty() {
            let (from, to) = (across - WIDE * note.struck.chars().count() as f64, across);
            let (top, bottom) = (base + 8.0, base - 3.0);
            let quad = format!("[{from} {top} {to} {top} {from} {bottom} {to} {bottom}]");
            let of =
                format!("/IRT {number} 0 R /RT /Group /Rect [{from} {bottom} {to} {top}] /QuadPoints {quad}");
            objects.push((number + 1, format!("<< /Subtype /StrikeOut {of} >>")));
            annotations[page].push(number + 1);
        }
    }
    let list = |numbers: &[usize]| numbers.iter().map(|n| format!("{n} 0 R")).collect::<Vec<_>>().join(" ");
    let kids: Vec<usize> = (0..maker.pages.len()).map(|page| 100 + page).collect();
    let fonts = "<< /F1 5 0 R /F2 6 0 R /F3 7 0 R >>";
    objects.push((1, "<< /Type /Catalog /Pages 2 0 R /StructTreeRoot 3 0 R >>".into()));
    objects.push((
        2,
        format!("<< /Kids [{}] /MediaBox [0 0 900 800] /Resources << /Font {fonts} >> >>", list(&kids)),
    ));
    objects.push((3, format!("<< /K [{}] >>", structure.join(" "))));
    for (number, name) in [(5, "Times-Roman"), (6, "Times-Bold"), (7, "Times-Italic")] {
        let widths = "500 ".repeat(224);
        let font = "/Type /Font /Subtype /Type1 /Encoding /WinAnsiEncoding /FirstChar 32";
        objects.push((number, format!("<< {font} /BaseFont /{name} /Widths [{widths}] >>")));
    }
    for (page, contents) in maker.pages.iter().enumerate() {
        let notes = list(&annotations[page]);
        objects
            .push((100 + page, format!("<< /Type /Page /Contents {} 0 R /Annots [{notes}] >>", 200 + page)));
        objects.push((200 + page, format!("<< /Length {} >> stream\n{contents}\nendstream", contents.len())));
    }
    let mut file = b"%PDF-1.7\n".to_vec();
    let mut table = String::new();
    for (number, object) in &objects {
        let _ = write!(table, "{number} 1\n{:010} 00000 n \n", file.len());
        file.extend(format!("{number} 0 obj {object} endobj\n").bytes());
    }
    let at = file.len();
    let trailer =
        format!("xref\n0 1\n0000000000 65535 f \n{table}trailer << /Root 1 0 R >>\nstartxref\n{at}\n%%EOF");
    file.extend(trailer.bytes());
    file
}

/// The phrases of these texts.
pub const PHRASES: &str = include_str!("made.txt");

fn made(_: &Whole) -> anyhow::Result<Phrases> {
    Phrases::read(PHRASES)
}

fn read(parts: &[Part], notes: &[Note], errata: &str) -> anyhow::Result<Text> {
    Text::of(pdf(parts, notes), &Names::small(), errata, made)
}

const NO_ERRATA: &str = "[no structure]\n[other heads]\n[torn rows]\n[torn cells]\n[new paragraphs]\n[goes on]\n[corrections]\n[remarks]\n";

fn small() -> Vec<Part> {
    vec![
        Part::Heading("7.1 Boxes"),
        Part::Paragraph("A box shall have a lid. NOTE stands for itself here."),
        Part::Paragraph("Table 1 - Keys of a box"),
        Part::Table(vec![
            vec!["*Key*", "*Type*", "*Value*"],
            vec!["*Lid*", "dictionary", "(_Needed_) The lid (see \"Table 2 - Keys of a lid\")."],
            vec![
                "*Side*",
                "name",
                "(_Free; from 1.4 on_) A side of it. One of these:\n_Left_ on the one side",
            ],
        ]),
        // The table goes on, and first the row that the page cuts in two.
        Part::NewPage,
        Part::Table(vec![
            vec!["*Key*", "*Type*", "*Value*"],
            vec!["", "", "_Right_ on the other one\nWithout it: _Left_."],
            vec!["*Size*", "number", "(_Free_) How large it is."],
        ]),
        Part::Heading("7.2 Lids"),
        Part::Paragraph("Table 2 - Keys of a lid"),
        Part::Table(vec![
            vec!["*Key*", "*Type*", "*Value*"],
            vec!["*Open*", "boolean", "(_Needed_) Whether it is open."],
        ]),
    ]
}

/// What a table of entries says, a line for each: the key, the types, what is between the parentheses, the values, the default.
fn told(text: &Text, number: &str) -> Vec<String> {
    let table = text.whole.tables.iter().find(|table| table.number == number).unwrap();
    let entries = crate::entries::entries(table, &text.phrases).unwrap();
    let line = |entry: &crate::entries::Entry| {
        format!(
            "{} {} [{}] [{}]{} {} | {}",
            entry.key,
            entry.kinds,
            entry.needs.join(", "),
            entry.values.join(", "),
            if entry.is_closed { " only" } else { "" },
            entry.default.clone().unwrap_or_default(),
            entry.prose.iter().map(|sentence| print(sentence)).collect::<Vec<_>>().join(" | ")
        )
    };
    entries.iter().map(line).collect()
}

/// spec 070 FR3: a text is read from its file: its tables, also one that goes on over two pages, with their clauses and all that their rows say.
#[test]
fn a_text_is_read_from_its_file() {
    let text = read(&small(), &[], NO_ERRATA).unwrap();
    let tables: Vec<_> = text
        .whole
        .tables
        .iter()
        .map(|table| (table.number.as_str(), table.clause.as_str(), table.rows.len()))
        .collect();
    assert_eq!(tables, [("1", "7.1", 3), ("2", "7.2", 1)]);
    let expected = [
        ".name \"Lid\" .dictionary [.required] []  | The lid (see \"Table 2 - Keys of a lid\").",
        ".name \"Side\" .name [.optional, .since ⟨1, 4⟩] [{ object := (.name \"Left\") }, { object := (.name \"Right\") }] only \
         .value (.name \"Left\") | A side of it. | on the one side | on the other one",
        ".name \"Size\" .number [.optional] []  | How large it is.",
    ];
    assert_eq!(told(&text, "1"), expected);
    let sections: Vec<_> = text
        .whole
        .sections
        .iter()
        .map(|section| (section.clause.as_str(), section.paragraphs.len()))
        .collect();
    // The first is what stands in front of every heading.
    assert_eq!(sections, [("", 0), ("7.1", 1), ("7.2", 0)]);
}

/// spec 006 FR15: who reads what somebody else has written sees the text in its order, with the places of its sentences, and below each the Lean that does it, a declaration once:
/// by its mark, or by a comment that names it. A note is there and is none. Who asks for a place, a number or nothing sees only that, or what waits.
#[test]
fn a_clause_is_shown_with_its_lean() {
    let parts = [
        Part::Heading("7.1 Boxes"),
        Part::Paragraph("A box shall have a lid. It can be red."),
        Part::Paragraph("NOTE It is often red."),
        Part::Paragraph("A lid closes it. Every box may be empty."),
        Part::Heading("7.2 Lids"),
        Part::Paragraph("A box shall have a lid."),
        Part::Paragraph("Table 1 - Names"),
        Part::Table(vec![vec!["Name", "Number"], vec!["A", "one"]]),
    ];
    let mut text = read(&parts, &[], NO_ERRATA).unwrap();
    // No file reads without tables, and the lists of those that there are name the whole text's.
    text.whole.tables.clear();
    let placed = crate::coverage::placed(&text).unwrap();
    let number = |place: &str| said(&placed.iter().find(|own| own.unit == place).unwrap().words);
    let (lid, closes) = (number("7.1/1"), number("7.1/3"));
    let module = [
        "namespace Box\n".to_string(),
        format!("/-- A box ({lid}, {closes}). -/\nstructure Box where\n  size : Nat\n"),
        format!("/-- {closes}. -/\ndef close := 1\n\nend Box\n"),
    ];
    let module = module.join("\n");
    let root = std::env::temp_dir().join(format!("lean-web-pdf-shown-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join("Box.lean"), &module).unwrap();
    let cited = crate::coverage::Cited::of(&root, "Box.lean").unwrap();
    let marks = format!("7.1/4 {} reader\n7.1/2 {} Box.Box\n", &number("7.1/4")[2..], &number("7.1/2")[2..]);
    let whole = crate::marks::Whole::of(&text, &marks, &module).unwrap();
    let show = |names: &[&str]| crate::shown::Shown::of(&text, &whole, &cited, names)?.all();
    let of_box = "    | /-- A box (7.1/1+1, 7.1/3). -/\n    | structure Box where\n    |   size : Nat\n";
    let second = "waits for a second reader";
    // Its mark is all that says so: nothing beside that Lean has its number (spec 006 DEC-26).
    let marked = "waits for somebody to hold the Lean against it";
    let wanted = [
        format!("\n== 7.1 Boxes\n7.1/1 ({second}) A box shall have a lid.\n    the same words: 7.2/1\n"),
        format!("    @ Box.lean:3, Box.Box\n{of_box}"),
        format!("7.1/2 ({marked}) It can be red.\n    = Box.Box\n  ~ NOTE It is often red.\n"),
        format!(
            "7.1/3 ({second}) A lid closes it.\n    @ Box.lean:3, Box.Box\n    @ Box.lean:7, Box.close\n"
        ),
        "    | /-- 7.1/3. -/\n    | def close := 1\n".to_string(),
        format!("7.1/4 ({second} of what asks for nothing) Every box may be empty.\n    = reader\n"),
    ];
    assert_eq!(show(&["7.1"]).unwrap(), wanted.concat());
    // By a place, and by the number of a sentence, which is at all its places; and a name that the text has not is refused.
    assert_eq!(show(&["7.1/4"]).unwrap(), format!("\n== 7.1 Boxes\n{}", wanted[5]));
    let of_lid = show(&[lid.as_str()]).unwrap();
    assert!(of_lid.contains("\n7.1/1 ") && of_lid.contains("\n7.2/1 ") && !of_lid.contains("\n7.1/2 "));
    assert!(show(&["7.1", "9.4"]).unwrap_err().to_string().contains("9.4"));
    // Without a name all that a second agent has to read, and no notes.
    let waiting = show(&[]).unwrap();
    assert!(
        waiting.contains("\n7.1/1 ") && waiting.contains("\n7.2/1 ") && !waiting.contains('~'),
        "{waiting}"
    );
    std::fs::remove_dir_all(&root).unwrap();
}

/// spec 006 FR15: a row of a table stands beside the term that is made of it, with a sign for each sentence that the term leaves over and that stands below it, and for a note.
#[test]
fn a_row_is_shown_with_its_term() {
    let text = read(&small(), &[], NO_ERRATA).unwrap();
    let table = &text.whole.tables[0];
    let entries = crate::entries::entries(table, &text.phrases).unwrap();
    let rows: Vec<String> = table
        .rows
        .iter()
        .zip(&entries)
        .map(|(row, own)| {
            format!("{} := {}", crate::shown::cells(row, &own.prose, &own.notes), crate::lean::in_a_line(own))
        })
        .collect();
    assert_eq!(rows[2], "Size | number | (Free) … := .name \"Size\"; .number; .optional", "{rows:?}");
    assert!(rows[0].ends_with(".name \"Lid\"; .dictionary; .required; refers [.table \"2\"]"), "{}", rows[0]);
}

/// spec 070 FR3: corrections are in what is read, those that say what to do by the list, and a remark can bring a row.
#[test]
fn corrections_are_in_what_is_read() {
    let note = |behind, struck, says| Note { behind, struck, says, is_remark: false };
    let notes = [
        note("Free; ", "from 1.4", "from 1.5"),
        note("How large it is", "", "in all"),
        note("Whether it is ", "open", "Say it the other way:\\r\\rshut"),
        Note {
            behind: "Lids",
            struck: "",
            says: "Key: Hinge\\rType: name\\rValue: (Free) A hinge.",
            is_remark: true,
        },
    ];
    let errata = NO_ERRATA.replace("[corrections]\n", "[corrections]\n504 lines from 2\n");
    let errata = &errata.replace("[remarks]\n", "[remarks]\n506 row of 1 behind Side\n");
    let text = read(&small(), &notes, errata).unwrap();
    let told = told(&text, "1");
    assert_eq!(told.len(), 4);
    assert!(told[1].contains(".since ⟨1, 5⟩"), "{}", told[1]);
    assert_eq!(told[2], ".name \"Hinge\" .name [.optional] []  | A hinge.");
    assert!(told[3].ends_with("| How large it is in all."), "{}", told[3]);
    assert!(self::told(&text, "2")[0].ends_with("| Whether it is shut."));
    // A remark that nobody has sorted stops the reader.
    let without = errata.replace("506 row of 1 behind Side\n", "");
    let why = read(&small(), &notes, &without).err().unwrap().to_string();
    assert!(why.contains("506"), "{why}");
}

/// spec 070 FR3: a row that the file has as one can be several, a paragraph can be two, two cells can be one, and a table without a caption is
/// named by its clause.
#[test]
fn tables_are_put_right() {
    let mut parts = small();
    parts.extend([
        Part::Heading("7.3 Sides"),
        Part::Paragraph("Table 3 - Names of sides"),
        Part::Table(vec![
            vec!["Name", "Number"],
            vec!["A\nB", "one\ntwo of (them) Not more."],
            vec!["Up and", "three"],
            vec!["down\nAlso", "four"],
        ]),
        Part::Heading("7.4 Others"),
        Part::Table(vec![vec!["x", "y"], vec!["1", "2"]]),
    ]);
    let errata = NO_ERRATA.replace("[torn rows]\n", "[torn rows]\n3 1 1.1 2.1 / 1.2 2.2\n");
    let errata = errata.replace("[torn cells]\n", "[torn cells]\n3 4.1 3.1\n");
    let errata = errata.replace("[new paragraphs]\n", "[new paragraphs]\n3:2.2.1:6\n");
    let text = Text::of(pdf(&parts, &[]), &Names::small(), &errata, made).unwrap();
    let numbers: Vec<&str> = text.whole.tables.iter().map(|table| table.number.as_str()).collect();
    assert_eq!(numbers, ["1", "2", "3", "7.4-1"]);
    let rows = text.whole.tables[2].rows.iter().map(|row| row.iter().map(Cell::text).collect::<Vec<_>>());
    assert_eq!(
        rows.collect::<Vec<_>>(),
        [["A", "one"], ["B", "two of (them)\nNot more."], ["Up and down\nAlso", "three"], ["", "four"]]
    );
    for (line, wrong, why) in
        [("3:2.2.1:6", "3:2.2.1:60", "no such word"), ("3 4.1 3.1", "3 4.1 3.4", "no such cell")]
    {
        let nowhere = errata.replace(line, wrong);
        let said = Text::of(pdf(&parts, &[]), &Names::small(), &nowhere, made).err().unwrap().to_string();
        assert!(said.contains(why), "{said}");
    }
}

/// spec 070 FR3: a table that is there twice stops the reader, and so do words between the parentheses that no phrase has.
#[test]
fn a_text_that_is_not_understood_is_refused() {
    let mut twice = small();
    twice.extend([Part::Paragraph("Table 1 - Once more"), Part::Table(vec![vec!["*Key*"], vec!["*A*"]])]);
    assert!(read(&twice, &[], NO_ERRATA).err().unwrap().to_string().contains("twice"));
    let mut unread = small();
    unread[3] = Part::Table(vec![
        vec!["*Key*", "*Type*", "*Value*"],
        vec!["*A*", "name", "(_Free on Sundays_) A day."],
    ]);
    let text = read(&unread, &[], NO_ERRATA).unwrap();
    let why = format!("{:#}", crate::entries::entries(&text.whole.tables[0], &text.phrases).err().unwrap());
    assert!(why.contains("Free on Sundays"), "{why}");
}

/// spec 003 FR14: a sentence is named by a number that its words have wherever they stand.
#[test]
fn a_sentence_has_the_same_number_in_every_place() {
    let text = read(&small(), &[], NO_ERRATA).unwrap();
    let words = crate::words::words(&text.whole.sections[1].paragraphs[0].letters);
    let sentences = crate::entries::sentences(&words);
    assert_eq!(print(sentences[0]), "A box shall have a lid.");
    assert_eq!(
        said(sentences[0]),
        said(&crate::words::words(&crate::words::tests::letters("A box| shall *have* a lid.")))
    );
}
