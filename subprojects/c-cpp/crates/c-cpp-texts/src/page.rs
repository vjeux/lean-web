//! The pages of the editions, which are PDFs without marks (spec 072 FR2): their lines, with what each letter looks like, and what is drawn around them. What an
//! edition has on every page besides its text is taken off here: its head and foot, and the words that a shop has put on the copy of whoever bought it.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use pdf_text::content::{Glyph, Reading, Rule as Stroke, Shown};
use pdf_text::font::Font;
use pdf_text::lines::{Row, is_blank, rows};
use pdf_text::{File, Names};

use crate::text::{Look, Piece, plain, push};

/// What strokes are drawn around, in points from the left and the top of its page.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Area {
    pub left: f64,
    pub right: f64,
    pub top: f64,
    pub bottom: f64,
    /// Where the strokes between its columns are, and those from its left to its right between its rows.
    pub columns: Vec<f64>,
    pub strokes: Vec<f64>,
}

/// What stands between wide gaps of a line.
#[derive(Clone, Debug, PartialEq)]
pub struct Cell {
    pub left: f64,
    pub right: f64,
    pub pieces: Vec<Piece>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Line {
    /// From 1.
    pub page: usize,
    pub base: f64,
    /// That of most of its letters.
    pub size: f64,
    pub cells: Vec<Cell>,
    /// How far to the right of the margin it begins.
    pub indent: f64,
    /// The number of the paragraph that it begins, where a text shows it in front of the margin.
    pub number: Option<u32>,
    /// Whether it stands below the stroke that the footnotes of a page are under.
    pub is_footnote: bool,
    /// Whether it is the head of some paragraphs, `Constraints`, or the caption of a table.
    pub is_head: bool,
    pub is_caption: bool,
}

impl Line {
    pub fn left(&self) -> f64 {
        self.cells.first().map_or(0.0, |cell| cell.left)
    }

    pub fn pieces(&self) -> Vec<Piece> {
        let mut out = Vec::new();
        for cell in &self.cells {
            push(&mut out, " ", Look::PLAIN);
            for piece in &cell.pieces {
                match piece {
                    Piece::Words(words, look) => push(&mut out, words, *look),
                    other => out.push(other.clone()),
                }
            }
        }
        out
    }

    pub fn text(&self) -> String {
        plain(&self.pieces(), &crate::text::by_label)
    }

    /// Whether all of its letters are as `is` says.
    pub fn is_all(&self, is: impl Fn(&Look) -> bool) -> bool {
        let pieces = self.cells.iter().flat_map(|cell| &cell.pieces);
        pieces.clone().next().is_some()
            && pieces.into_iter().all(|piece| match piece {
                Piece::Words(words, look) => words.trim().is_empty() || is(look),
                _ => false,
            })
    }
}

#[derive(Clone, Debug, Default)]
pub struct Page {
    pub lines: Vec<Line>,
    /// What strokes are drawn around: tables and code.
    pub boxes: Vec<Area>,
}

/// How the pages of an edition are laid out.
#[derive(Clone, Copy, Debug)]
pub struct Layout {
    /// The first page of its text, and the last.
    pub first: usize,
    pub last: usize,
    /// Between these heights stands the text, and outside of them the head and the foot of the page.
    pub top: f64,
    pub bottom: f64,
    /// Where its lines begin, on the pages with an even and with an odd number.
    pub margins: [f64; 2],
    /// Whether the numbers of its paragraphs stand in front of them.
    pub has_numbers: bool,
}

/// The font of the words that the shop puts on each page.
const SHOP: &str = "ArialUnicodeMS";

/// The pages of a file.
pub fn read(path: &Path, names: &Names, layout: Layout) -> Result<Vec<Page>> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let file = File::read(bytes).with_context(|| format!("in {}", path.display()))?;
    let pages = file.pages()?;
    ensure!(pages.len() >= layout.last, "{} has {} pages", path.display(), pages.len());
    let numbers: Vec<usize> = (layout.first..=layout.last).collect();
    // A file reads its objects when they are asked for, so each thread has one of its own.
    let count = processors::share().clamp(1, 16);
    let size = numbers.len().div_ceil(count).max(1);
    let bytes = std::fs::read(path)?;
    let parts: Vec<Result<Vec<Page>>> = std::thread::scope(|scope| {
        let part = |own: &[usize]| {
            let (own, bytes) = (own.to_vec(), bytes.clone());
            scope.spawn(move || -> Result<Vec<Page>> {
                let file = File::read(bytes)?;
                let pages = file.pages()?;
                let mut reading = Reading::new(&file, names);
                let one = |number: usize| {
                    let shown = reading.page(&pages[number - 1]).with_context(|| format!("page {number}"))?;
                    page(shown, number, layout).with_context(|| format!("page {number}"))
                };
                own.into_iter().map(one).collect()
            })
        };
        let workers: Vec<_> = numbers.chunks(size).map(part).collect();
        workers.into_iter().map(|worker| worker.join().expect("no thread panicked")).collect()
    });
    Ok(parts.into_iter().collect::<Result<Vec<_>>>()?.concat())
}

fn page(shown: Shown, number: usize, layout: Layout) -> Result<Page> {
    ensure!(shown.strangers.is_empty(), "letters that nobody knows: {:?}", shown.strangers);
    let of_shop = |glyph: &Glyph| glyph.font.name == SHOP;
    let is_else = shown.glyphs.iter().find(|glyph| of_shop(glyph) && glyph.base > 40.0 && !is_blank(glyph));
    ensure!(is_else.is_none(), "the font of the shop in the text: {is_else:?}");
    let in_text = |glyph: &Glyph| !of_shop(glyph) && glyph.base > layout.top && glyph.base < layout.bottom;
    let glyphs: Vec<Glyph> =
        shown.glyphs.iter().filter(|glyph| in_text(glyph) && !glyph.text.is_empty()).cloned().collect();
    ensure!(glyphs.iter().all(|glyph| glyph.quarters == 0), "letters that are turned");
    let notes = separator(&shown.rules);
    let boxes = boxes(&shown.rules);
    let mut lines: Vec<Line> = rows(with_lines_of_code(glyphs))
        .into_iter()
        .filter_map(|row| line(row, number, layout, &boxes))
        .collect();
    lines.sort_by(|a, b| a.base.total_cmp(&b.base).then(a.left().total_cmp(&b.left())));
    let mut number = None;
    lines.retain_mut(|line| {
        if line.cells.is_empty() {
            number = line.number;
            return false;
        }
        line.number = line.number.or(number.take());
        true
    });
    for line in &mut lines {
        line.is_footnote = notes.is_some_and(|notes| line.base > notes);
    }
    Ok(Page { lines, boxes })
}

/// Where the stroke is that footnotes stand under: at the margin, and two fifths as long as a line.
fn separator(strokes: &[Stroke]) -> Option<f64> {
    let is_one = |stroke: &&Stroke| {
        let width = stroke.right - stroke.left;
        stroke.bottom - stroke.top < 0.1 && stroke.left < 90.0 && (170.0..190.0).contains(&width)
    };
    strokes.iter().filter(is_one).map(|stroke| stroke.top).max_by(f64::total_cmp)
}

/// Listings of code set some signs lower or higher than their line, a star and an underscore. They stand on the base that most of its letters have.
fn with_lines_of_code(mut glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let mut code: Vec<usize> = (0..glyphs.len()).filter(|at| glyphs[*at].font.is_fixed).collect();
    code.sort_by(|a, b| {
        let (a, b) = (&glyphs[*a], &glyphs[*b]);
        a.size.total_cmp(&b.size).then(a.base.total_cmp(&b.base))
    });
    let mut at = 0;
    while at < code.len() {
        let mut end = at + 1;
        while end < code.len() {
            let (before, own) = (&glyphs[code[end - 1]], &glyphs[code[end]]);
            if (own.size - before.size).abs() > 0.05 || own.base - before.base > 0.3 * own.size {
                break;
            }
            end += 1;
        }
        let line = &code[at..end];
        // The base of the most letters.
        let count = |base: f64| {
            let is_one = |at: &&usize| (glyphs[**at].base - base).abs() < 0.05 && !is_blank(&glyphs[**at]);
            let is_letter = |at: &&usize| glyphs[**at].text.chars().all(char::is_alphanumeric);
            (line.iter().filter(is_one).filter(is_letter).count(), line.iter().filter(is_one).count())
        };
        let base = line.iter().map(|at| glyphs[*at].base).max_by_key(|base| count(*base));
        for at in line {
            glyphs[*at].base = base.unwrap_or(glyphs[*at].base);
        }
        at = end;
    }
    glyphs
}

/// What the letters of a font are.
fn look(font: &Font) -> Look {
    let name = font.name.as_str();
    let has = |signs: &[&str]| signs.iter().any(|sign| name.contains(sign));
    let is_italic = has(&["Italic", "Oblique", "BoldOb", "-Ital", "BoldItal"]);
    Look {
        is_code: has(&["Mono", "CMTT"]),
        is_italic,
        is_bold: has(&["Bold"]) && !has(&["Mono"]),
        is_rule: has(&["LMSans"]) && is_italic,
        is_formula: has(&["LMMath", "CMMI", "CMSY", "CMEX", "CMR", "MSAM", "rsfs"]),
        script: 0,
    }
}

/// So far apart, in parts of the size, are letters with a space between them, and columns.
const SPACE: f64 = 0.16;
const COLUMN: f64 = 1.0;

fn line(row: Row, page: usize, layout: Layout, boxes: &[Area]) -> Option<Line> {
    let Row { base, size, mut glyphs } = row;
    glyphs.sort_by(|a, b| a.left.total_cmp(&b.left));
    let margin = layout.margins[page % 2];
    let is_in_front = |glyph: &Glyph| glyph.right < margin - 4.0;
    let front = if layout.has_numbers { glyphs.partition_point(is_in_front) } else { 0 };
    let number: String = glyphs.drain(..front).map(|glyph| glyph.text).collect();
    let number = number.trim().parse().ok();
    // A stroke between two columns is between two cells.
    let area = boxes.iter().find(|area| base > area.top && base < area.bottom + 2.0);
    let columns = area.map(|area| &area.columns[..]).unwrap_or_default();
    let column = |left: f64| columns.partition_point(|at| *at < left + 0.5);
    let mut cells: Vec<Cell> = Vec::new();
    let mut is_after_space = false;
    for glyph in glyphs {
        if is_blank(&glyph) {
            is_after_space = true;
            continue;
        }
        let off = glyph.base - base;
        let is_small = glyph.size < 0.86 * size;
        let script = match off {
            _ if !is_small => 0,
            off if off > 0.05 * size => -1,
            // The signs of `C++` and of `U+` are set a little higher.
            off if off < -0.25 * size => 1,
            _ => 0,
        };
        let look = Look { script, ..look(&glyph.font) };
        let gap = cells.last().map(|cell| glyph.left - cell.right);
        let is_other = cells.last().is_some_and(|cell| column(cell.left) != column(glyph.left));
        if is_other || gap.is_none_or(|gap| gap > COLUMN * size) {
            cells.push(Cell { left: glyph.left, right: glyph.right, pieces: vec![] });
            is_after_space = false;
        }
        let Some(cell) = cells.last_mut() else { continue };
        let gap = gap.unwrap_or(0.0);
        if !cell.pieces.is_empty() && (gap > SPACE * size || is_after_space && gap > 0.05 * size) {
            push(&mut cell.pieces, " ", look);
        }
        is_after_space = false;
        cell.right = cell.right.max(glyph.right);
        // The apostrophe of a program is set as that of a text.
        let text = if look.is_code { glyph.text.replace('’', "'") } else { glyph.text.clone() };
        push(&mut cell.pieces, &text, look);
    }
    // The number of a paragraph can stand a little higher than its first line.
    let indent = cells.first().map(|cell| cell.left - margin).or(number.map(|_| 0.0))?;
    Some(Line {
        page,
        base,
        size,
        cells,
        indent,
        number,
        is_footnote: false,
        is_head: false,
        is_caption: false,
    })
}

/// What strokes that touch each other are drawn around.
fn boxes(strokes: &[Stroke]) -> Vec<Area> {
    const NEAR: f64 = 4.0;
    let mut found: Vec<(Area, Vec<&Stroke>)> = Vec::new();
    let mut all: Vec<&Stroke> = strokes.iter().collect();
    all.sort_by(|a, b| a.top.total_cmp(&b.top));
    for stroke in all {
        let mut own = Area {
            left: stroke.left,
            right: stroke.right,
            top: stroke.top,
            bottom: stroke.bottom,
            ..Area::default()
        };
        let mut of_own = vec![stroke];
        let touches = |area: &Area| {
            stroke.left < area.right + NEAR
                && stroke.right > area.left - NEAR
                && stroke.top < area.bottom + NEAR
                && stroke.bottom > area.top - NEAR
        };
        found.retain(|(area, strokes)| {
            if !touches(area) {
                return true;
            }
            own.left = own.left.min(area.left);
            own.right = own.right.max(area.right);
            own.top = own.top.min(area.top);
            own.bottom = own.bottom.max(area.bottom);
            of_own.extend(strokes);
            false
        });
        found.push((own, of_own));
    }
    let mut boxes = Vec::new();
    for (mut area, strokes) in found {
        let across = strokes.iter().filter(|stroke| stroke.is_across()).count();
        let is_box = across > 1 || across == 1 && strokes.len() > 2;
        if !is_box || area.bottom - area.top < 6.0 || area.right - area.left < 30.0 {
            continue;
        }
        let places = |own: Vec<f64>, from: f64, to: f64| {
            let mut own: Vec<f64> = own.into_iter().filter(|at| *at > from && *at < to).collect();
            own.sort_by(f64::total_cmp);
            own.dedup_by(|a, b| *a - *b < 4.0);
            own
        };
        let is_wide = |stroke: &&&Stroke| stroke.right - stroke.left > 0.9 * (area.right - area.left);
        let down = strokes.iter().filter(|stroke| !stroke.is_across()).map(|stroke| stroke.left).collect();
        let wide =
            strokes.iter().filter(|stroke| stroke.is_across()).filter(is_wide).map(|stroke| stroke.top);
        let wide = wide.collect();
        area.columns = places(down, area.left + 8.0, area.right - 8.0);
        area.strokes = places(wide, area.top + 6.0, area.bottom - 6.0);
        boxes.push(area);
    }
    boxes.sort_by(|a, b| a.top.total_cmp(&b.top));
    boxes
}
