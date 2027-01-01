//! The lines of a page: glyphs that stand on one base, with what is set above or below it as scripts of what is beside them. `X` with
//! a small `n` below it is written `X_n`, and with more than one sign `X_{n-1}`; above it, `^`. What stands over a stroke is divided by
//! what is below it, `(a + b)/c`.

use crate::content::{Drawing, Glyph, Rule, Shown, Slant};
use crate::formulas::{
    is_fraction, is_sum, left_over, with_accents, with_fractions, with_indexes, with_limits, with_marks,
    with_roots, with_slashes,
};
use crate::signs::{bars, boxes, of_a_picture, pictures, signs, underscores};

/// A line of text.
#[derive(Clone, Debug, PartialEq)]
pub struct Line {
    /// What stands between wide gaps, from the left.
    pub cells: Vec<Cell>,
    /// In points, from the top of the page.
    pub base: f64,
    /// That of most of its letters.
    pub size: f64,
    pub is_bold: bool,
    pub is_italic: bool,
    pub is_fixed: bool,
    /// Whether the text runs up or down the page, or stands on its head.
    pub is_turned: bool,
    /// How many glyphs it begins with that are bold.
    pub bold: usize,
    /// How many it begins with that are italic.
    pub italic: usize,
    /// How many it ends with that are not bold.
    pub plain: usize,
    /// Whether the file marks all of it as an artifact.
    pub is_artifact: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Cell {
    pub text: String,
    pub left: f64,
    pub right: f64,
    /// Whether all its letters are bold.
    pub is_bold: bool,
}

impl Line {
    pub fn left(&self) -> f64 {
        self.cells.first().map_or(0.0, |cell| cell.left)
    }

    pub fn right(&self) -> f64 {
        self.cells.last().map_or(0.0, |cell| cell.right)
    }

    /// The text, with three spaces between its cells.
    pub fn text(&self) -> String {
        self.cells.iter().map(|cell| cell.text.as_str()).collect::<Vec<_>>().join("   ")
    }
}

/// Where a picture is, in a line or in one of its own.
pub const PICTURE: char = '▯';

/// The lines of a page from the top to the bottom, and then those that are turned.
pub fn lines(shown: &Shown) -> Vec<Line> {
    with_what_is_left(shown).0
}

/// The lines of a page, and what is drawn among its letters and is in none of them.
pub fn with_what_is_left(shown: &Shown) -> (Vec<Line>, Vec<Rule>) {
    // Acrobat marks places with a letter of no width.
    let is_mark = |glyph: &Glyph| glyph.right - glyph.left < 0.01 && glyph.size < 2.0;
    let is_of = |glyph: &&Glyph, quarters: u8| {
        glyph.quarters == quarters && !glyph.text.is_empty() && !is_mark(glyph)
    };
    let of = |quarters: u8| shown.glyphs.iter().filter(move |glyph| is_of(glyph, quarters)).cloned();
    let mut glyphs: Vec<Glyph> = of(0).collect();
    glyphs.extend(signs(&glyphs, &shown.drawings));
    glyphs.extend(bars(&glyphs, &shown.rules));
    glyphs.extend(boxes(&glyphs, &shown.rules));
    glyphs.extend(underscores(&glyphs, &shown.rules));
    let (signs, pictures) = pictures(&glyphs, &shown.pictures);
    glyphs.extend(signs);
    let drawings: Vec<[f64; 4]> = shown.drawings.iter().map(Drawing::bounds).collect();
    let (mut found, left) = upright(glyphs, &shown.rules, &shown.slants, &drawings);
    found.extend(pictures.iter().map(of_a_picture));
    found.sort_by(|a, b| a.base.total_cmp(&b.base).then(a.left().total_cmp(&b.left())));
    for quarters in 1..4 {
        let turned = of(quarters).map(|glyph| turn(glyph, shown)).collect();
        found.extend(
            upright(turned, &[], &[], &[]).0.into_iter().map(|line| Line { is_turned: true, ..line }),
        );
    }
    (found, left)
}

/// A glyph where it is when the page is turned so that its text is upright. How wide it is, is not kept: half its size does.
fn turn(glyph: Glyph, shown: &Shown) -> Glyph {
    let (left, base) = match glyph.quarters {
        1 => (shown.height - glyph.base, glyph.left),
        2 => (shown.width - glyph.right, shown.height - glyph.base),
        _ => (glyph.base, shown.width - glyph.left),
    };
    let right = if glyph.quarters == 2 { shown.width - glyph.left } else { left + glyph.size / 2.0 };
    Glyph { left, right, base, ..glyph }
}

/// The lines of glyphs that are upright, and what is drawn among them and is in none: strokes of the size of a letter beside letters.
fn upright(
    glyphs: Vec<Glyph>,
    rules: &[Rule],
    slants: &[Slant],
    drawings: &[[f64; 4]],
) -> (Vec<Line>, Vec<Rule>) {
    let (glyphs, slants) = with_roots(without_doubles(glyphs), rules, slants);
    let glyphs = with_accents(with_indexes(glyphs));
    let (glyphs, slants) = with_slashes(glyphs, &slants);
    let (glyphs, marks) = with_marks(glyphs, rules, &slants, drawings);
    let (glyphs, strokes) = with_fractions(glyphs, rules);
    let used = [marks, strokes].concat();
    let left = left_over(&glyphs, rules, &slants, &used, drawings);
    let mut lines: Vec<Line> = rows(with_limits(glyphs)).into_iter().map(line).collect();
    lines.sort_by(|a, b| a.base.total_cmp(&b.base).then(a.left().total_cmp(&b.left())));
    (lines, left)
}

pub fn is_blank(glyph: &Glyph) -> bool {
    glyph.text.trim().is_empty()
}

pub fn middle(glyph: &Glyph) -> f64 {
    (glyph.left + glyph.right) / 2.0
}

/// Some programs make a text bold by writing it twice, the second time a little to the side.
fn without_doubles(glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let mut found: Vec<Glyph> = Vec::with_capacity(glyphs.len());
    for glyph in glyphs {
        let is_there = found.iter().rev().take(200).any(|other| {
            other.text == glyph.text
                && (other.base - glyph.base).abs() < 0.06 * glyph.size
                && (other.left - glyph.left).abs() < 0.06 * glyph.size
        });
        if !is_there || is_blank(&glyph) {
            found.push(glyph);
        }
    }
    found
}

/// A glyph that has another size than the text beside it, and is no script: tall brackets, sums, roots.
pub fn is_tall(glyph: &Glyph) -> bool {
    const TALL: &str = "()[]{}|‖∥⟨⟩⌈⌉⌊⌋⎛⎜⎝⎞⎟⎠⎡⎢⎣⎤⎥⎦⎧⎨⎩⎪⎫⎬⎭∑∏∫√⋃⋂";
    glyph.text.chars().count() == 1 && TALL.contains(&glyph.text)
}

/// A row of glyphs that belong together, with its base and the size of most of its letters.
pub struct Row {
    pub base: f64,
    pub size: f64,
    pub glyphs: Vec<Glyph>,
}

/// Glyphs next to each other on one base, of one size.
struct Piece {
    glyphs: Vec<Glyph>,
    left: f64,
    right: f64,
    base: f64,
    size: f64,
    is_tall: bool,
}

fn pieces(mut glyphs: Vec<Glyph>) -> Vec<Piece> {
    glyphs.sort_by(|a, b| a.base.total_cmp(&b.base).then(a.left.total_cmp(&b.left)));
    // Those of one base, though a sum of small numbers makes it a little different.
    let mut same: Vec<Vec<Glyph>> = Vec::new();
    for glyph in glyphs {
        match same.last_mut().filter(|row| glyph.base - row[0].base < 0.05 * glyph.size.max(1.0)) {
            Some(row) => row.push(glyph),
            None => same.push(vec![glyph]),
        }
    }
    let mut found: Vec<Piece> = Vec::new();
    for mut row in same {
        row.sort_by(|a, b| a.left.total_cmp(&b.left));
        let first = found.len();
        for glyph in row {
            let joins = found[first..].last().is_some_and(|piece| {
                let is_near = glyph.left - piece.right < 0.6 * piece.size;
                is_near && (glyph.size - piece.size).abs() < 0.08 * piece.size
            });
            let is_blank = is_blank(&glyph);
            match found.last_mut().filter(|_| joins) {
                Some(piece) => {
                    if !is_blank {
                        piece.right = piece.right.max(glyph.right);
                        piece.is_tall &= is_tall(&glyph);
                    }
                    piece.glyphs.push(glyph);
                }
                None if is_blank => {}
                None => found.push(Piece {
                    left: glyph.left,
                    right: glyph.right,
                    base: glyph.base,
                    size: glyph.size,
                    is_tall: is_tall(&glyph),
                    glyphs: vec![glyph],
                }),
            }
        }
    }
    found
}

/// A row that is being made: its base, its size, and its pieces.
type Open = (f64, f64, Vec<Piece>);

/// The rows of some glyphs. What is small and beside something larger, a little above or below its base, is in the row of that.
pub fn rows(glyphs: Vec<Glyph>) -> Vec<Row> {
    let mut left = pieces(glyphs);
    // The largest first: what is small may belong to one of them. A tall bracket opens no row while there are others.
    let order = |a: &Piece, b: &Piece| {
        a.is_tall
            .cmp(&b.is_tall)
            .then(b.size.total_cmp(&a.size))
            .then(a.base.total_cmp(&b.base))
            .then(a.left.total_cmp(&b.left))
    };
    left.sort_by(order);
    let mut open: Vec<Open> = Vec::new();
    while !left.is_empty() {
        let first = left.remove(0);
        // All that has this size, before anything smaller.
        let same = left
            .iter()
            .take_while(|piece| piece.size > 0.98 * first.size && piece.is_tall == first.is_tall)
            .count();
        let mut waiting: Vec<Piece> = std::iter::once(first).chain(left.drain(..same)).collect();
        while !waiting.is_empty() {
            let next = waiting.iter().position(|piece| place(piece, &open).is_some());
            let piece = waiting.remove(next.unwrap_or(0));
            match place(&piece, &open) {
                Some(row) => open[row].2.push(piece),
                None => open.push((piece.base, piece.size, vec![piece])),
            }
            // A bracket is what the next piece can stand beside. It waits for a row that is nearer than those there are.
            while let Some((i, row)) = ready(&left, &waiting, &open) {
                let tall = left.remove(i);
                open[row].2.push(tall);
            }
        }
    }
    let row = |(base, size, pieces): Open| Row {
        base,
        size,
        glyphs: pieces.into_iter().flat_map(|piece| piece.glyphs).collect(),
    };
    open.into_iter().map(row).collect()
}

/// A tall bracket that can go into a row, and which one, where no row that is still to come is nearer to it.
fn ready(left: &[Piece], waiting: &[Piece], open: &[Open]) -> Option<(usize, usize)> {
    let of = |(i, tall): (usize, &Piece)| {
        let row = place(tall, open).filter(|_| tall.is_tall)?;
        let far = |base: f64| (base - tall.base).abs();
        let is_nearer = |other: &Piece| {
            !other.is_tall
                && other.size > 0.7 * tall.size
                && far(other.base) < far(open[row].0) - 0.1 * tall.size
                && gap(other, tall) < 0.3 * tall.size
        };
        (!waiting.iter().chain(left).any(is_nearer)).then_some((i, row))
    };
    left.iter().enumerate().find_map(of)
}

/// The nearest row that a piece can be in.
fn place(piece: &Piece, open: &[Open]) -> Option<usize> {
    let far = |i: &usize| (open[*i].0 - piece.base).abs();
    let nearest = |is: &dyn Fn(&Open) -> bool| {
        (0..open.len()).filter(|i| is(&open[*i])).min_by(|a, b| far(a).total_cmp(&far(b)))
    };
    let is_on = |(base, size, pieces): &Open| {
        let far = (piece.base - base).abs();
        // A formula in a line of prose can be a little off its base.
        let is_little = far < 0.3 * size && piece.size > 0.8 * size;
        far < 0.08 * size || is_little && !pieces.iter().any(|other| covers(other, piece))
    };
    // One below the middle of a text begins above its base. Else it is the script of something in the next line.
    let touches = |other: &Piece| {
        piece.base - 0.7 * piece.size < other.base + 0.05 * other.size
            || piece.left > other.right - 0.3 * other.size
    };
    let is_script = |(base, size, pieces): &Open| {
        piece.size < 0.9 * size
            && piece.base > base - 0.95 * size
            && piece.base < base + 0.6 * size
            && pieces.iter().any(|other| is_beside(other, piece) && touches(other))
    };
    // What is small and on the base of another cell of a table can be a script in its own.
    let is_near = |(_, size, pieces): &Open| {
        piece.size > 0.9 * size || pieces.iter().any(|other| gap(other, piece) < 1.5 * size)
    };
    let is_bracket = |(base, size, pieces): &Open| {
        let is_beside =
            |other: &Piece| other.left < piece.right + 0.8 * size && other.right > piece.left - 0.8 * size;
        (piece.base - base).abs() < 0.7 * size.max(piece.size) && pieces.iter().any(is_beside)
    };
    if piece.is_tall {
        nearest(&is_on).or_else(|| nearest(&is_bracket))
    } else {
        nearest(&|row| is_on(row) && is_near(row)).or_else(|| nearest(&is_script)).or_else(|| nearest(&is_on))
    }
}

/// How far two pieces are from each other across.
fn gap(a: &Piece, b: &Piece) -> f64 {
    (a.left - b.right).max(b.left - a.right)
}

/// Whether two pieces share more than a little of the line.
fn covers(a: &Piece, b: &Piece) -> bool {
    a.right.min(b.right) - a.left.max(b.left) > 0.2 * a.size.min(b.size)
}

/// Whether the small piece stands behind the other one, over it or under it, or right in front of it.
fn is_beside(other: &Piece, small: &Piece) -> bool {
    let near = 0.45 * other.size;
    small.left < other.right + near && small.right > other.left - near
}

/// So far apart, in parts of the size, are glyphs with a space between them, and columns.
pub(crate) const SPACE: f64 = 0.16;
const COLUMN: f64 = 1.0;

/// The smallest gap between two columns in a line. The words of a line that is as long as the others can stand far apart, all as far
/// as each other.
fn column(glyphs: &[Glyph], size: f64) -> f64 {
    let shown: Vec<&Glyph> = glyphs.iter().filter(|glyph| !is_blank(glyph)).collect();
    let gaps = shown.windows(2).map(|two| two[1].left - two[0].right).filter(|gap| *gap > SPACE * size);
    let mut gaps: Vec<f64> = gaps.collect();
    gaps.sort_by(f64::total_cmp);
    let middle = gaps.get(gaps.len() / 2).copied().unwrap_or(0.0);
    let same = gaps.iter().filter(|gap| (*gap - middle).abs() < 0.25 * middle).count();
    if gaps.len() > 3 && same * 4 > gaps.len() * 3 {
        (1.6 * middle).max(COLUMN * size)
    } else {
        COLUMN * size
    }
}

/// Scripts that are open behind a glyph: those above it, or those below.
pub struct Scripts {
    pub glyphs: Vec<Glyph>,
    pub is_above: bool,
    pub base: f64,
    pub size: f64,
    pub right: f64,
}

impl Scripts {
    fn new(glyph: &Glyph, is_above: bool) -> Scripts {
        let Glyph { base, size, right, .. } = *glyph;
        Scripts { glyphs: vec![glyph.clone()], is_above, base, size, right }
    }

    /// Whether a glyph goes on with them, where the line has this base and size: on their base, or as a script of them.
    fn takes(&self, glyph: &Glyph, base: f64, size: f64) -> bool {
        let off = glyph.base - self.base;
        let is_near = glyph.left - self.right < 0.5 * self.size;
        // One that is as large as those of the line is of the line, though it stands lower.
        let is_as_large = glyph.size > 0.95 * self.size && glyph.size < (0.9 * size).max(1.1 * self.size);
        let is_bracket = is_tall(glyph) && is_as_large && off.abs() < (glyph.base - base).abs();
        let is_on = off.abs() <= 0.12 * self.size && (glyph.size - self.size).abs() < 0.15 * self.size;
        let is_script = glyph.size < 0.92 * self.size && off > -0.95 * self.size && off < 0.6 * self.size;
        is_near && (is_bracket || is_on || is_script)
    }

    /// With more than one sign they have braces.
    pub fn text(self) -> String {
        let sign = if self.is_above { '^' } else { '_' };
        let cells = write(self.glyphs, self.base, self.size, false);
        let inside = cells.into_iter().map(|cell| cell.text).collect::<Vec<_>>().join(" ");
        let is_one = inside.chars().filter(|c| !('\u{300}'..='\u{36F}').contains(c)).count() == 1;
        if is_one { format!("{sign}{inside}") } else { format!("{sign}{{{inside}}}") }
    }
}

/// Write glyphs from the left to the right, where the line, or the script, has this base and size.
fn write(mut glyphs: Vec<Glyph>, base: f64, size: f64, is_line: bool) -> Vec<Cell> {
    glyphs.sort_by(|a, b| a.left.total_cmp(&b.left));
    let column = if is_line { column(&glyphs, size) } else { f64::MAX };
    let mut cells: Vec<Cell> = Vec::new();
    let mut cell: Option<Cell> = None;
    let mut open: Vec<Scripts> = Vec::new();
    let mut is_after_space = false;
    let mut is_after_fraction = false;
    let close = |open: &mut Vec<Scripts>, cell: &mut Option<Cell>| {
        open.sort_by_key(|scripts| scripts.is_above);
        for scripts in open.drain(..) {
            let text = scripts.text();
            if let Some(cell) = cell {
                cell.text += &text;
            }
        }
    };
    for glyph in &glyphs {
        if is_blank(glyph) {
            is_after_space = true;
            continue;
        }
        let off = glyph.base - base;
        let is_large =
            glyph.size > 0.85 * size && (off.abs() <= 0.12 * size || is_line && off.abs() < 0.3 * size);
        // Word sets a script only a little lower. Small capitals are on the same base.
        let is_same = off.abs() <= 0.03 * size || off.abs() <= 0.12 * size && glyph.size > 0.72 * size;
        // A prime stands over the number behind the letter, and not behind it: `W′_{63}`.
        let is_prime = glyph.text == "′" && off.abs() < 0.3 * size && glyph.size > 0.7 * size;
        if let (true, Some(cell)) = (is_prime, &mut cell)
            && open.iter().any(|open| glyph.left < open.right)
        {
            cell.text.push('′');
            continue;
        }
        let is_bracket = is_tall(glyph) && glyph.size > 0.95 * size && off.abs() < 0.7 * size;
        let taking = if (is_large || is_sum(glyph)) && !is_bracket {
            None
        } else {
            open.iter().position(|open| open.takes(glyph, base, size))
        };
        if let (Some(i), Some(cell)) = (taking, &mut cell) {
            open[i].right = open[i].right.max(glyph.right);
            open[i].glyphs.push(glyph.clone());
            cell.right = cell.right.max(glyph.right);
            is_after_space = false;
            continue;
        }
        let gap = cell.as_ref().map_or(0.0, |cell| glyph.left - cell.right);
        if gap > column {
            close(&mut open, &mut cell);
            cells.extend(cell.take());
        }
        let is_own = is_large || is_bracket || is_same || is_sum(glyph);
        let is_there = open.iter().any(|open| open.is_above == (off < 0.0));
        if is_own || is_there {
            close(&mut open, &mut cell);
        }
        let own = cell.get_or_insert_with(|| Cell {
            text: String::new(),
            left: glyph.left,
            right: glyph.left,
            is_bold: true,
        });
        let is_apart = is_after_space && gap > 0.05 * size || gap > SPACE * size;
        // `3` under a stroke and `2` behind it aren't 32.
        let is_joined = (is_fraction(glyph) || is_after_fraction)
            && own.text.ends_with(char::is_alphanumeric)
            && glyph.text.starts_with(char::is_alphanumeric);
        is_after_fraction = is_fraction(glyph);
        if is_own && (is_apart || is_joined) && !own.text.is_empty() {
            own.text.push(' ');
        }
        is_after_space = false;
        own.right = own.right.max(glyph.right);
        own.is_bold &= glyph.font.is_bold;
        if is_own {
            own.text += &glyph.text;
        } else {
            open.push(Scripts::new(glyph, off < 0.0));
        }
    }
    close(&mut open, &mut cell);
    cells.extend(cell);
    cells
}

pub fn line(row: Row) -> Line {
    let Row { base, size, glyphs } = row;
    let letters: Vec<&Glyph> =
        glyphs.iter().filter(|glyph| !is_blank(glyph) && glyph.size > 0.9 * size).collect();
    let most =
        |is: &dyn Fn(&Glyph) -> bool| letters.iter().filter(|glyph| is(glyph)).count() * 2 > letters.len();
    let (is_bold, is_italic) = (most(&|glyph| glyph.font.is_bold), most(&|glyph| glyph.font.is_italic));
    let is_fixed = most(&|glyph| glyph.font.is_fixed);
    let mut order: Vec<&&Glyph> = letters.iter().collect();
    order.sort_by(|a, b| a.left.total_cmp(&b.left));
    let bold = order.iter().take_while(|glyph| glyph.font.is_bold).count();
    let plain = order.iter().rev().take_while(|glyph| !glyph.font.is_bold).count();
    let italic = order.iter().take_while(|glyph| glyph.font.is_italic).count();
    let is_artifact = glyphs.iter().all(|glyph| glyph.is_artifact);
    let cells = write(glyphs, base, size, true);
    Line {
        cells,
        base,
        size,
        is_bold,
        is_italic,
        is_fixed,
        is_turned: false,
        bold,
        italic,
        plain,
        is_artifact,
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::content::{Picture, Slant};
    use crate::font::Font;

    /// Glyphs next to each other, each half as wide as its size.
    fn text(text: &str, left: f64, base: f64, size: f64) -> Vec<Glyph> {
        let font = Rc::new(Font::plain("Times"));
        let glyph = |(i, c): (usize, char)| {
            let left = left + i as f64 * size / 2.0;
            let font = font.clone();
            Glyph {
                text: c.to_string(),
                left,
                right: left + size / 2.0,
                base,
                size,
                font,
                quarters: 0,
                is_artifact: false,
                mark: None,
            }
        };
        text.chars().enumerate().map(glyph).collect()
    }

    fn read(glyphs: &[Vec<Glyph>], rules: &[Rule], slants: &[Slant]) -> Vec<String> {
        let (rules, slants) = (rules.to_vec(), slants.to_vec());
        let shown =
            Shown { glyphs: glyphs.concat(), rules, slants, width: 600.0, height: 800.0, ..Shown::default() };
        lines(&shown).iter().map(Line::text).collect()
    }

    fn across(left: f64, right: f64, at: f64) -> Rule {
        Rule { left, right, top: at, bottom: at + 0.4 }
    }

    /// spec 004 FR25: what is set above and below a letter is its scripts, and scripts have scripts; capitals that are only smaller
    /// are letters.
    #[test]
    fn scripts_are_written() {
        // `X` with `n-1` below and `2` above at one place, and then `=`.
        let of = |ends: &[Vec<Glyph>]| read(&[&[text("X", 10.0, 100.0, 12.0)], ends].concat(), &[], &[]);
        let (below, above) = (text("n-1", 16.0, 102.0, 8.0), text("2", 16.0, 95.0, 8.0));
        assert_eq!(of(&[below.clone(), above.clone(), text("=1", 29.0, 100.0, 12.0)]), ["X_{n-1}^2=1"]);
        assert_eq!(of(&[above.clone(), text("+Y", 21.0, 100.0, 12.0)]), ["X^2+Y"]);
        // A script of a script: 2 with 2 above, and m above that.
        let second = text("m", 20.0, 91.0, 5.5);
        assert_eq!(of(&[above, second, text(")", 24.0, 100.0, 12.0)]), ["X^{2^m})"]);
        // Word sets a script only a little lower, `K_r`; small capitals are on the same base.
        assert_eq!(of(&[text("r", 16.0, 100.5, 8.0), text("=", 20.0, 100.0, 12.0)]), ["X_r="]);
        assert_eq!(of(&[text("OR", 16.0, 100.0, 9.6)]), ["XOR"]);
        // `W′_{63}`, where the prime is between the digits, and a bracket that hangs down behind an index.
        let prime = [text("6", 16.0, 102.0, 8.0), text("′", 18.0, 100.0, 12.0), text("3", 20.0, 102.0, 8.0)];
        assert_eq!(of(&prime), ["X′_{63}"]);
        assert_eq!(
            of(&[text("1", 16.0, 102.0, 8.0), text("(", 20.0, 101.5, 14.0), text("Y", 28.0, 100.0, 12.0)]),
            ["X_1(Y"]
        );
    }

    /// spec 004 FR25: a fraction is written with its stroke, what stands over and under a sum as its scripts, and an accent with its
    /// letter.
    #[test]
    fn formulas_are_lines() {
        // z = (a+b)/c, where the stroke stands a third of the size above the base.
        let glyphs = [
            text("z=", 10.0, 100.0, 12.0),
            text("a+b", 24.0, 92.0, 12.0),
            text("c", 30.0, 107.0, 12.0),
            text("+1", 44.0, 100.0, 12.0),
        ];
        assert_eq!(read(&glyphs, &[across(24.0, 42.0, 96.5)], &[]), ["z= (a+b)/c +1"]);
        // Under a line of prose the same stroke divides nothing: a line below it, and nothing beside it.
        let prose = [text("a+b", 24.0, 92.0, 12.0), text("c", 30.0, 107.0, 12.0)];
        assert_eq!(read(&prose, &[across(24.0, 42.0, 96.5)], &[]), ["a+b", "c"]);
        let sum = [
            text("x", 10.0, 100.0, 12.0),
            text("∑", 20.0, 90.0, 12.0),
            text("n", 21.0, 84.0, 8.0),
            text("i=0", 17.0, 112.0, 8.0),
            text("a", 30.0, 100.0, 12.0),
        ];
        assert_eq!(read(&sum, &[], &[]), ["x ∑_{i=0}^n a"]);
        let accents = [
            text("f", 10.0, 100.0, 12.0),
            vec![Glyph { right: 20.0, ..text("\u{302}", 20.0, 98.0, 12.0)[0].clone() }],
        ];
        assert_eq!(read(&accents, &[], &[]), ["f\u{302}"]);
        // A slash that is drawn as a line.
        let slash = Slant { low: (16.0, 102.0), high: (20.0, 90.0), is_of_a_head: false };
        assert_eq!(
            read(&[text("n", 10.0, 100.0, 12.0), text("8", 20.0, 100.0, 12.0)], &[], &[slash]),
            ["n/8"]
        );
        // The index of a root.
        let root = [text("√", 10.0, 100.0, 12.0), text("3", 9.0, 95.0, 6.0), text("2", 16.0, 100.0, 12.0)];
        assert_eq!(read(&root, &[], &[]), ["^3√2"]);
        // The line over it says how far it goes.
        let root = [text("√k-1-1", 10.0, 100.0, 12.0)];
        assert_eq!(read(&root, &[across(16.0, 34.0, 90.0)], &[]), ["√(k-1)-1"]);
        assert_eq!(read(&root, &[across(16.0, 22.0, 90.0)], &[]), ["√k-1-1"]);
    }

    /// spec 004 FR25: brackets and one sign that a file draws as outlines are in the line that they stand in.
    #[test]
    fn drawn_signs_are_read() {
        let bow = |left: f64, turn: f64| {
            let across = [2.0, 1.0, 0.0, 0.0, 0.0, 1.0, 2.0, 1.8, 0.6, 0.6, 1.8]
                .map(|x| left + 1.0 + turn * (x - 1.0));
            let down = [90.0, 91.0, 94.0, 96.0, 99.0, 101.0, 102.0, 101.8, 97.0, 95.0, 90.2];
            Drawing { ends: across.into_iter().zip(down).collect(), curves: 8 }
        };
        let glyphs = [text("F", 10.0, 100.0, 12.0), text("x,y", 19.0, 100.0, 12.0)];
        let mut shown = Shown { glyphs: glyphs.concat(), width: 600.0, height: 800.0, ..Shown::default() };
        shown.drawings = vec![bow(16.5, 1.0), bow(37.5, -1.0)];
        assert_eq!(lines(&shown)[0].text(), "F(x,y)");
        // Two strokes between letters are a sign of their own, and in a table they are its lines.
        let down = |at: f64| Rule { left: at, right: at + 0.3, top: 88.0, bottom: 104.0 };
        let bars = Shown { glyphs: glyphs.concat(), rules: vec![down(16.4), down(18.3)], ..Shown::default() };
        assert_eq!(lines(&bars)[0].text(), "F‖x,y");
        let table = Shown { rules: vec![down(16.4), down(18.3), across(5.0, 50.0, 88.0)], ..bars };
        assert_eq!(lines(&table)[0].text(), "F x,y");
        // A picture is there with a mark, in the line or in one of its own.
        let picture = |left: f64, top: f64| Picture {
            place: Rule { left, right: left + 6.0, top, bottom: top + 12.0 },
            signs: Vec::new(),
        };
        let pictures = vec![picture(41.0, 91.0), picture(300.0, 400.0)];
        let marked = Shown { glyphs: glyphs.concat(), pictures, ..Shown::default() };
        assert_eq!(lines(&marked).iter().map(Line::text).collect::<Vec<_>>(), ["F x,y ▯", "▯"]);
        // Two circles of a figure say nothing.
        shown.drawings = vec![Drawing { ends: vec![(16.0, 90.0), (20.0, 95.0), (16.0, 100.0)], curves: 2 }];
        assert_eq!(lines(&shown)[0].text(), "F x,y");
    }

    /// spec 004 FR25: wide gaps are between the columns of a table, and in a line that is stretched they are between words.
    #[test]
    fn columns_are_told_from_words() {
        let words = |gap: f64| {
            let word = |i: usize| text("ab", 10.0 + i as f64 * (12.0 + gap), 100.0, 12.0);
            read(&(0..6).map(word).collect::<Vec<_>>(), &[], &[])
        };
        assert_eq!(words(4.0), ["ab ab ab ab ab ab"]);
        assert_eq!(words(14.0), ["ab ab ab ab ab ab"]);
        let columns = [text("ab", 10.0, 100.0, 12.0), text("cd", 60.0, 100.0, 12.0)];
        assert_eq!(read(&columns, &[], &[]), ["ab   cd"]);
    }

    /// spec 004 FR25: text that runs up the page is read from its own left, and a text that is written twice to look bold is there once.
    #[test]
    fn turned_and_doubled_text() {
        let up = |i: usize, text: &str| Glyph {
            text: text.into(),
            left: 100.0,
            right: 100.0,
            base: 300.0 - 6.0 * i as f64,
            quarters: 1,
            ..self::text("x", 0.0, 0.0, 12.0)[0].clone()
        };
        assert_eq!(read(&[vec![up(1, "p"), up(0, "u")]], &[], &[]), ["up"]);
        assert_eq!(read(&[text("ab", 10.0, 100.0, 12.0), text("ab", 10.3, 100.0, 12.0)], &[], &[]), ["ab"]);
    }

    /// A glyph where a page has it: its text, its left and right end, its base and its size.
    fn glyph(text: &str, left: f64, right: f64, base: f64, size: f64) -> Glyph {
        let font = Rc::new(Font::plain("Times"));
        Glyph {
            text: text.to_string(),
            left,
            right,
            base,
            size,
            font,
            quarters: 0,
            is_artifact: false,
            mark: None,
        }
    }

    fn rule(left: f64, right: f64, top: f64, bottom: f64) -> Rule {
        Rule { left, right, top, bottom }
    }

    fn slant(low: (f64, f64), high: (f64, f64), is_of_a_head: bool) -> Slant {
        Slant { low, high, is_of_a_head }
    }

    /// The lines of what a page shows, and how many strokes no line has.
    fn read_all(glyphs: &[Glyph], rules: &[Rule], slants: &[Slant]) -> (Vec<String>, usize) {
        let (glyphs, rules, slants) = (glyphs.to_vec(), rules.to_vec(), slants.to_vec());
        let shown = Shown { glyphs, rules, slants, width: 600.0, height: 800.0, ..Shown::default() };
        let (lines, left) = with_what_is_left(&shown);
        (lines.iter().map(Line::text).collect(), left.len())
    }

    /// spec 004 FR25: a root whose sign is drawn as three strokes and a line over what is in it: FIPS 186-5, A.1.1, page 44, where the
    /// text is `(√2)(2^{(nlen/2) – 1}) ≤ p`. Without the strokes the root is lost, and the strokes say so.
    #[test]
    fn drawn_roots_are_read() {
        let glyphs = [
            glyph("T", 144.00, 151.33, 196.02, 12.00),
            glyph("h", 151.32, 157.32, 196.02, 12.00),
            glyph("e", 157.32, 162.65, 196.02, 12.00),
            glyph(" ", 162.66, 165.66, 196.02, 12.00),
            glyph("p", 165.66, 171.66, 196.02, 12.00),
            glyph("(", 144.00, 148.00, 211.98, 12.00),
            glyph("2", 156.72, 162.72, 211.98, 12.00),
            glyph(" ", 162.72, 165.72, 211.98, 12.00),
            glyph(")", 165.72, 169.72, 211.98, 12.00),
        ];
        let rules = [
            rule(148.02, 165.72, 214.62, 214.62),
            rule(165.72, 165.72, 198.60, 214.62),
            rule(148.02, 165.72, 198.60, 198.60),
            rule(148.02, 148.02, 198.60, 214.62),
            rule(156.72, 162.72, 214.68, 214.68),
            rule(162.72, 162.72, 200.70, 214.68),
            rule(156.72, 162.72, 200.70, 200.70),
            rule(156.72, 156.72, 200.70, 214.68),
            rule(165.72, 165.72, 200.70, 214.68),
            rule(162.72, 162.72, 200.70, 214.68),
            rule(155.70, 161.70, 200.58, 200.58),
        ];
        let strokes = [
            slant((148.02, 207.60), (149.52, 206.82), false),
            slant((153.36, 214.56), (149.52, 206.82), false),
            slant((153.36, 214.56), (155.70, 200.58), false),
        ];
        assert_eq!(read_all(&glyphs, &rules, &strokes), (vec!["The p".to_string(), "(√2 )".to_string()], 0));
        // Without a line over the 2 it is no root, and the strokes that end at a letter are left: the long one and the one down.
        let (lines, left) = read_all(&glyphs, &[], &strokes);
        assert_eq!((lines[1].as_str(), left), ("( 2 )", 2));
    }

    /// spec 004 FR25: a line over letters as wide as they are marks them: `e̅k̅` and `d̅k̅` in FIPS 203, 7.1, page 45, for a key that is
    /// not checked yet. A line over one letter of a word is a drawing's. A letter on a line as wide as it is, is underlined: `P̲` in
    /// SP 800-186, D.2.1, page 56, for a point in its compressed form.
    #[test]
    fn lines_over_letters_mark_them() {
        let key = [
            glyph(" ", 300.46, 302.55, 127.81, 8.37),
            glyph("(", 303.83, 308.48, 132.15, 11.96),
            glyph("e", 308.48, 313.69, 132.15, 11.96),
            glyph("k", 313.69, 319.36, 132.15, 11.96),
            glyph(",", 319.36, 322.69, 132.15, 11.96),
            glyph("d", 324.01, 330.02, 132.15, 11.96),
            glyph("k", 330.02, 335.69, 132.15, 11.96),
        ];
        let lines = [rule(308.48, 319.36, 125.20, 125.20), rule(324.01, 335.69, 125.20, 125.20)];
        assert_eq!(read_all(&key, &lines, &[]), (vec!["(e̅k̅,d̅k̅".to_string()], 0));
        // One that is on no page: a line over the first letter alone.
        assert_eq!(read_all(&key, &[rule(308.48, 313.69, 125.20, 125.20)], &[]).0, ["(ek,dk"]);
        let point = [
            glyph("O", 108.00, 116.66, 568.38, 12.00),
            glyph("b", 116.64, 122.64, 568.38, 12.00),
            glyph("j", 122.64, 125.98, 568.38, 12.00),
            glyph("e", 126.00, 131.33, 568.38, 12.00),
            glyph("c", 131.34, 136.67, 568.38, 12.00),
            glyph("t", 136.68, 140.02, 568.38, 12.00),
            glyph(" ", 140.04, 143.04, 568.38, 12.00),
            glyph("P", 143.04, 150.37, 568.38, 12.00),
            glyph(" ", 150.30, 153.30, 568.38, 12.00),
        ];
        let under = [rule(143.04, 150.30, 570.30, 570.30), rule(143.04, 150.30, 569.70, 569.70)];
        assert_eq!(read_all(&point, &under, &[]).0, ["Object P̲"]);
    }

    /// spec 004 FR25: what is small above goes into the line that it is above: in FIPS 203, Algorithm 19, page 44, the `$` over the arrow
    /// of each step, `←^$−`, and not the next one's.
    #[test]
    fn scripts_stay_in_their_line() {
        let glyphs = [
            glyph("$", 113.25, 117.32, 559.04, 5.98),
            glyph(" ", 117.32, 118.82, 559.04, 5.98),
            glyph("d", 97.72, 103.94, 566.87, 11.96),
            glyph("←", 106.59, 118.55, 567.86, 11.96),
            glyph("−", 113.29, 122.59, 567.86, 11.96),
            glyph(" ", 122.59, 125.58, 567.86, 11.96),
            glyph("B", 125.23, 132.87, 566.87, 11.96),
            glyph("$", 112.59, 116.66, 573.49, 5.98),
            glyph(" ", 116.66, 118.16, 573.49, 5.98),
            glyph("z", 97.72, 103.28, 581.32, 11.96),
            glyph("←", 105.94, 117.89, 582.31, 11.96),
            glyph("−", 112.63, 121.93, 582.31, 11.96),
            glyph(" ", 121.93, 124.92, 582.31, 11.96),
            glyph("B", 124.58, 132.21, 581.32, 11.96),
        ];
        assert_eq!(read_all(&glyphs, &[], &[]).0, ["d ←^$− B", "z ←^$− B"]);
    }

    /// spec 004 FR25: a fraction takes what is next to its stroke and no more: `GCD (C, (1−D)/4)` in FIPS 186-5, B.3.3, page 69, has a
    /// fraction in script size, and its 4 is not of the next line, `If (D/C)`.
    #[test]
    fn fractions_take_their_own() {
        let glyphs = [
            glyph("(", 263.64, 269.52, 148.68, 12.00),
            glyph("C", 269.52, 276.68, 148.68, 12.00),
            glyph(",", 277.20, 279.66, 148.68, 12.00),
            glyph("1", 281.64, 286.57, 141.66, 8.52),
            glyph("−", 286.56, 292.76, 141.66, 8.52),
            glyph("D", 292.73, 298.83, 141.66, 8.52),
            glyph("4", 287.88, 292.81, 154.74, 8.52),
            glyph(")", 299.04, 304.92, 148.68, 12.00),
            glyph("l", 263.88, 267.22, 170.28, 12.00),
            glyph(".", 267.12, 270.12, 170.28, 12.00),
            glyph(" ", 269.94, 272.94, 170.28, 12.00),
            glyph("I", 272.76, 276.76, 170.28, 12.00),
            glyph("f", 276.60, 280.60, 170.28, 12.00),
            glyph(" ", 280.50, 283.50, 170.28, 12.00),
            glyph("(", 283.38, 289.26, 170.28, 12.00),
            glyph("D", 289.26, 295.36, 163.26, 8.52),
            glyph("C", 289.62, 294.78, 176.34, 8.52),
            glyph(")", 295.56, 301.44, 170.28, 12.00),
        ];
        let strokes = [
            rule(281.64, 299.04, 145.68, 145.68),
            rule(281.64, 299.04, 144.90, 144.90),
            rule(289.26, 295.56, 167.28, 167.28),
            rule(289.26, 295.56, 166.50, 166.50),
        ];
        assert_eq!(read_all(&glyphs, &strokes, &[]).0, ["(C, (1−D)/4)", "l. If (D/C)"]);
    }

    /// spec 004 FR25: what is small under a stroke is a row of its own, or a script whose letter stands lower: in T.801, equation J-9, `S1` is over
    /// `t1(l)`, and the letters of the next line are larger. In FIPS 186-4, F.1, page 119, the exponent of the 2 is a fraction itself, and only
    /// the pieces of its brackets end above it.
    #[test]
    fn rows_under_a_stroke_are_told_from_high_scripts() {
        let row = [
            glyph("⌊", 246.67, 250.46, 403.70, 10.00),
            glyph("S", 262.67, 266.54, 397.90, 7.00),
            glyph("1", 266.08, 269.65, 399.30, 6.00),
            glyph("t", 250.47, 253.55, 408.70, 7.00),
            glyph("1", 253.48, 257.05, 410.30, 6.00),
            glyph("(", 257.27, 259.76, 410.30, 6.00),
            glyph("l", 259.67, 261.95, 410.30, 6.00),
            glyph(")", 261.90, 264.39, 410.30, 6.00),
            glyph("⌋", 282.30, 286.09, 403.70, 10.00),
            glyph("P", 261.68, 267.88, 421.50, 10.00),
            glyph("T", 268.08, 274.03, 421.50, 10.00),
        ];
        let stroke = [rule(250.48, 282.31, 401.10, 401.10)];
        assert_eq!(read_all(&row, &stroke, &[]).0, ["⌊S1/t1(l)⌋", "PT"]);
        let script = [
            glyph("m", 381.20, 390.53, 634.93, 12.00),
            glyph("1", 409.56, 415.56, 627.49, 12.00),
            glyph("2", 392.09, 398.09, 655.62, 12.00),
            glyph("⎛", 398.22, 400.91, 639.62, 7.00),
            glyph("⎜", 398.22, 400.91, 644.09, 7.00),
            glyph("⎜", 398.22, 400.91, 646.87, 7.00),
            glyph("⎝", 398.22, 400.91, 651.34, 7.00),
            glyph("j", 403.41, 405.35, 644.27, 7.00),
            glyph("+", 406.28, 410.12, 644.27, 7.00),
            glyph("k", 414.25, 417.36, 639.74, 7.00),
            glyph("j", 419.22, 421.16, 649.77, 7.00),
            glyph("⎞", 429.47, 432.16, 639.62, 7.00),
            glyph("⎟", 429.47, 432.16, 644.09, 7.00),
            glyph("⎟", 429.47, 432.16, 646.87, 7.00),
            glyph("⎠", 429.47, 432.16, 651.34, 7.00),
        ];
        let strokes = [rule(411.00, 428.22, 642.52, 642.52), rule(391.28, 433.87, 631.93, 631.93)];
        assert_eq!(read_all(&script, &strokes, &[]).0, ["m 1/(2^{( j+k/j )})"]);
    }

    /// spec 004 FR25: a sum's line is that of the nearest letter, and its limits are its own and not those of a letter in the line above:
    /// in FIPS 203, 2.4.2, page 16, `C. Two simple` and then `∑_{i←1}^n(i + 3))`.
    #[test]
    fn sums_stay_in_their_line() {
        let glyphs = [
            glyph("C", 77.40, 83.84, 629.33, 11.96),
            glyph(".", 83.84, 86.89, 629.33, 11.96),
            glyph(" ", 86.89, 89.90, 629.33, 11.96),
            glyph("T", 89.57, 95.46, 629.33, 11.96),
            glyph("w", 94.95, 103.58, 629.33, 11.96),
            glyph("o", 103.47, 109.84, 629.33, 11.96),
            glyph(" ", 109.84, 112.86, 629.33, 11.96),
            glyph("s", 112.51, 117.24, 629.33, 11.96),
            glyph("i", 117.24, 120.01, 629.33, 11.96),
            glyph("m", 120.01, 129.65, 629.33, 11.96),
            glyph("p", 129.65, 136.00, 629.33, 11.96),
            glyph("l", 136.00, 138.77, 629.33, 11.96),
            glyph("e", 138.77, 144.78, 629.33, 11.96),
            glyph("∑", 77.40, 90.02, 643.34, 11.96),
            glyph("n", 90.02, 95.93, 637.36, 8.37),
            glyph("i", 90.02, 93.40, 648.72, 8.37),
            glyph("←", 93.40, 101.77, 648.72, 8.37),
            glyph("1", 101.77, 106.54, 648.72, 8.37),
            glyph("(", 107.20, 111.86, 643.34, 11.96),
            glyph("i", 111.86, 115.98, 643.34, 11.96),
            glyph(" ", 115.98, 118.97, 643.34, 11.96),
            glyph("+", 117.63, 126.93, 643.34, 11.96),
            glyph(" ", 126.93, 129.92, 643.34, 11.96),
            glyph("3", 128.59, 134.57, 643.34, 11.96),
            glyph(")", 134.57, 139.22, 643.34, 11.96),
            glyph(")", 139.23, 142.86, 643.34, 11.96),
        ];
        assert_eq!(read_all(&glyphs, &[], &[]).0, ["C. Two simple", "∑_{i←1}^n(i + 3))"]);
    }

    /// spec 004 FR25: strokes of a figure are none of a letter: the heads of arrows in SP 800-38A, figure 2, page 17, and a tick on an
    /// edge of a tree in SP 800-208, figure 5, page 19.
    #[test]
    fn figures_leave_nothing() {
        let sum = [
            glyph("⊕", 252.68, 260.33, 397.48, 9.96),
            glyph(" ", 260.33, 262.82, 397.48, 9.96),
            glyph("P", 232.76, 237.40, 378.29, 6.96),
            glyph("L", 237.56, 241.82, 378.29, 6.96),
            glyph("A", 241.76, 246.79, 378.29, 6.96),
            glyph("I", 246.79, 248.73, 378.29, 6.96),
            glyph("N", 248.74, 253.76, 378.29, 6.96),
            glyph("T", 253.77, 258.02, 378.29, 6.96),
            glyph("E", 257.97, 262.61, 378.29, 6.96),
            glyph("X", 262.77, 267.41, 378.29, 6.96),
            glyph("T", 267.45, 271.70, 378.29, 6.96),
            glyph(" ", 271.64, 273.58, 378.29, 6.96),
            glyph("1", 273.68, 277.55, 378.29, 6.96),
            glyph(" ", 277.56, 279.50, 378.29, 6.96),
        ];
        let lines = [
            rule(285.68, 285.68, 368.92, 380.68),
            rule(229.04, 285.68, 380.68, 380.68),
            rule(229.04, 229.04, 368.92, 380.68),
            rule(256.76, 256.76, 380.56, 387.40),
            rule(256.52, 256.52, 397.36, 403.48),
        ];
        let heads = [
            slant((249.44, 396.52), (253.28, 394.48), true),
            slant((253.28, 394.48), (249.44, 392.68), true),
            slant((256.76, 391.00), (254.72, 387.16), true),
            slant((256.76, 391.00), (258.56, 387.16), true),
        ];
        assert_eq!(read_all(&sum, &lines, &heads).1, 0);
        let not_heads = heads.map(|head| Slant { is_of_a_head: false, ..head });
        assert!(read_all(&sum, &lines, &not_heads).1 > 0);
        let keys = [
            glyph("k", 258.96, 264.29, 264.36, 12.00),
            glyph("a", 264.30, 268.29, 264.84, 7.98),
            glyph(",", 268.32, 270.31, 264.84, 7.98),
            glyph("0", 270.30, 274.29, 264.84, 7.98),
            glyph(" ", 274.26, 277.26, 264.36, 12.00),
            glyph("k", 279.36, 284.69, 263.52, 12.00),
            glyph("a", 284.70, 288.69, 264.00, 7.98),
            glyph(",", 288.72, 290.72, 264.00, 7.98),
            glyph("1", 290.70, 294.69, 264.00, 7.98),
            glyph(" ", 294.66, 297.66, 263.52, 12.00),
            glyph("k", 306.18, 311.51, 264.36, 12.00),
            glyph("a", 311.52, 315.51, 264.84, 7.98),
            glyph(",", 315.54, 317.54, 264.84, 7.98),
            glyph("2", 317.52, 321.51, 264.84, 7.98),
            glyph(" ", 321.48, 324.48, 264.36, 12.00),
            glyph("k", 330.96, 336.29, 264.36, 12.00),
            glyph("a", 336.30, 340.29, 264.84, 7.98),
            glyph(",", 340.32, 342.31, 264.84, 7.98),
            glyph("3", 342.30, 346.29, 264.84, 7.98),
            glyph(" ", 346.26, 349.26, 264.36, 12.00),
        ];
        let edge = [rule(248.59, 355.59, 270.22, 270.22)];
        let ticks = [
            slant((248.59, 270.22), (302.09, 200.87), false),
            slant((355.59, 270.22), (302.09, 200.87), false),
            slant((261.25, 273.76), (260.63, 266.69), false),
            slant((288.56, 273.76), (287.94, 266.69), false),
            slant((317.09, 273.74), (316.49, 266.69), false),
            slant((341.91, 274.03), (341.31, 266.98), false),
        ];
        assert_eq!(read_all(&keys, &edge, &ticks).1, 0);
        // One that is on no page: a stroke like these at a letter, where no edge is. Nothing reads it.
        let at_a_letter = [slant((262.0, 265.0), (262.6, 258.0), false)];
        assert_eq!(read_all(&keys, &[], &at_a_letter).1, 1);
    }

    /// spec 004 FR25: `⊞` that a file draws as a box with a cross, between letters, as the one of RIPEMD-160 does. The places are made up.
    #[test]
    fn drawn_boxes_are_read() {
        let words = [text("A", 10.0, 100.0, 10.0), text("B", 25.0, 100.0, 10.0)];
        let across = |at: f64| Rule { left: 17.0, right: 23.0, top: at, bottom: at + 0.4 };
        let down = |at: f64| Rule { left: at, right: at + 0.4, top: 93.0, bottom: 99.0 };
        let cross = [across(93.0), across(96.0), across(99.0), down(17.0), down(20.0), down(23.0)];
        assert_eq!(read(&words, &cross, &[]), ["A ⊞ B"]);
    }

    /// spec 004 FR25: `_` that a file draws as a thin box on the base of a line, between two words, is in the line: X.509 writes some
    /// names so. The underline of a link that goes on under the next words is none. The places are made up.
    #[test]
    fn drawn_underscores_are_read() {
        let words = [text("one", 10.0, 100.0, 10.0), text("two", 30.2, 100.0, 10.0)];
        let between = rule(25.0, 30.2, 101.5, 101.9);
        assert_eq!(read(&words, &[between], &[]), ["one_two"]);
        let link = [between, rule(30.2, 45.0, 101.5, 101.9)];
        assert_eq!(read(&words, &link, &[]), ["one two"]);
    }
}
