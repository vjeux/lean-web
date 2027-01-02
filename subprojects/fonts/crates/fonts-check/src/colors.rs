//! Color glyphs (spec 064 FR5): `cargo xtask differential fonts/colors`, glyphs with random graphs of paints of `COLR`, of all 32 formats, at random places on an axis, in HarfBuzz (`harfbuzz_driver.cc`), in
//! skrifa (`skrifa_driver.rs`) and in `lean-web-fonts`, and the color glyphs of real fonts. What is compared is what each of them paints: every outline and box that cuts the rest, every color and gradient
//! with its numbers under all transforms around it, and every mode, in order. skrifa moves a gradient so that its stops go from 0 to 1, and so the circles, the angles and the lines of its first and of its last
//! stop are compared. Numbers are the same to a part in a hundred thousand, for both engines have floats; alpha, which HarfBuzz has in 255ths, to one of these.
//!
//! Three rows of `docs/disagreements.md` are about what comes here, and each is counted apart where the answer is exactly what the row says: glyphs without bounds, which skrifa leaves to its client; boxes
//! of an instance, which it doesn't round; and the bounds of compositions in HarfBuzz ([`has_bounds`]). [`faults`] has paints that are not well formed, one in a font: the rest of the glyph is painted
//! (`colr#color-glyphs-as-a-directed-acyclic-graph/37`), and each engine has to do there what its row says.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Compared, Worker};
use serde_json::{Value, json};

use crate::engines::{Options, Random, answer, harfbuzz, sfnt, skrifa, u16s, u32s, worker};

/// Fonts of HarfBuzz's tests that have `COLR`, each with what is not asked of it.
const REAL: &[&str] = &[
    "test/api/fonts/chromacheck-colr.ttf",
    "test/api/fonts/colr-affine-values.ttf",
    "test/api/fonts/colr-clip-rounding.ttf",
    "test/api/fonts/colr-shared-layers.ttf",
    "test/api/fonts/colr-negative-radii.ttf",
    "test/api/fonts/colr-wide-scale.ttf",
    "test/api/fonts/COLRv0.extents.ttf",
];

/// How many glyphs a made font has: the first half are outlines, and the others have colors.
const GLYPHS: usize = 12;
const OUTLINES: usize = 6;
/// How many entries its palette has, and how many rows its store.
const ENTRIES: usize = 6;
const ROWS: usize = 90;

pub fn main(arguments: &[String]) -> ExitCode {
    match Options::of(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("fonts-check compare colors: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// # Fonts that nobody made
fn words(numbers: &[i64]) -> Vec<u8> {
    let mut out = Vec::new();
    u16s(&mut out, numbers);
    out
}

fn longs(numbers: &[i64]) -> Vec<u8> {
    let mut out = Vec::new();
    u32s(&mut out, numbers);
    out
}

fn three(n: usize) -> [u8; 3] {
    [(n >> 16) as u8, (n >> 8) as u8, n as u8]
}

/// What a paint can lead to: so many layers, and the first color glyphs, so that nothing leads to itself.
struct Graph<'a> {
    r: &'a mut Random,
    layers: usize,
    glyphs: usize,
}

impl Graph<'_> {
    fn base(&mut self) -> i64 {
        if self.r.below(8) == 0 { 0xFFFF_FFFF } else { self.r.below(ROWS - 10) as i64 }
    }

    /// A number of 2.14 that is not near 0.
    fn scale(&mut self) -> i64 {
        let n = 2000 + self.r.below(22000) as i64;
        if self.r.below(3) == 0 { -n } else { n }
    }

    /// A color line whose first and last offsets are apart, in an instance too.
    fn line(&mut self, varies: bool) -> Vec<u8> {
        let count = 2 + self.r.below(4);
        let mut offsets: Vec<i64> = (0..count).map(|_| self.r.signed(9000) + 7000).collect();
        offsets[0] = -3000 - self.r.below(4000) as i64;
        let last = self.r.below(count - 1) + 1;
        offsets[last] = 17000 + self.r.below(8000) as i64;
        if self.r.below(2) == 0 {
            offsets.swap(0, last);
        }
        let mut out = vec![self.r.below(3) as u8];
        out.extend(words(&[count as i64]));
        for offset in offsets {
            let (index, alpha) = (
                [self.r.below(ENTRIES) as i64, 0xFFFF][usize::from(self.r.below(7) == 0)],
                self.r.signed(20000),
            );
            out.extend(words(&[offset, index, alpha]));
            if varies {
                let base = self.base();
                out.extend(longs(&[base]));
            }
        }
        out
    }

    /// A paint, and what it leads to behind it.
    fn paint(&mut self, depth: usize) -> Vec<u8> {
        let varies = self.r.below(2) == 0;
        let own = u8::from(varies);
        let format = if depth == 0 { 1 + self.r.below(5) } else { 1 + self.r.below(14) };
        // numbers of a paint with one paint or line behind them: the format, the offset, the numbers and where their deltas are
        let with = |g: &mut Self, format: u8, numbers: &[i64], behind: Vec<u8>| -> Vec<u8> {
            let mut fields = words(numbers);
            if varies {
                let base = g.base();
                fields.extend(longs(&[base]));
            }
            [&[format + own][..], &three(4 + fields.len()), &fields, &behind].concat()
        };
        let at = |r: &mut Random| r.signed(1000);
        match format {
            1 if self.layers > 0 => {
                let first = self.r.below(self.layers);
                let count = 1 + self.r.below((self.layers - first).min(3));
                [&[1, count as u8][..], &longs(&[first as i64])].concat()
            }
            1 | 2 => {
                let (index, alpha) = (
                    [self.r.below(ENTRIES) as i64, 0xFFFF][usize::from(self.r.below(7) == 0)],
                    self.r.signed(20000),
                );
                let mut out = [&[2 + own][..], &words(&[index, alpha])].concat();
                if varies {
                    let base = self.base();
                    out.extend(longs(&[base]));
                }
                out
            }
            3 => loop {
                let p: Vec<i64> = (0..6).map(|_| at(self.r)).collect();
                // not on one line, in an instance too
                if ((p[2] - p[0]) * (p[5] - p[1]) - (p[3] - p[1]) * (p[4] - p[0])).abs() > 900_000 {
                    let line = self.line(varies);
                    break with(self, 4, &p, line);
                }
            },
            4 => {
                let (a, b) = (300 + self.r.below(700) as i64, 300 + self.r.below(700) as i64);
                let p = [at(self.r), at(self.r), a, at(self.r), at(self.r), b];
                let line = self.line(varies);
                with(self, 6, &p, line)
            }
            5 => {
                let start = self.r.signed(16000);
                let stop = if start > 0 {
                    start - 3000 - self.r.below(12000) as i64
                } else {
                    start + 3000 + self.r.below(12000) as i64
                };
                let p = [at(self.r), at(self.r), start, stop];
                let line = self.line(varies);
                with(self, 8, &p, line)
            }
            6 if self.glyphs > 0 => {
                [&[11][..], &words(&[(OUTLINES + self.r.below(self.glyphs)) as i64])].concat()
            }
            6 | 7 => {
                let glyph = self.r.below(OUTLINES) as i64;
                let child = self.paint(depth - 1);
                [&[10][..], &three(6), &words(&[glyph]), &child].concat()
            }
            8 => {
                let child = self.paint(depth - 1);
                let mut matrix: Vec<i64> = (0..4).map(|_| self.r.signed(100_000)).collect();
                matrix.extend([self.r.signed(1000) << 16, self.r.signed(1000) << 16]);
                let mut behind = longs(&matrix);
                if varies {
                    let base = self.base();
                    behind.extend(longs(&[base]));
                }
                [&[12 + own][..], &three(7 + behind.len()), &three(7), &behind, &child].concat()
            }
            9 => {
                let (p, child) = ([at(self.r), at(self.r)], self.paint(depth - 1));
                with(self, 14, &p, child)
            }
            10 | 11 => {
                let (is_uniform, is_around) = (self.r.below(2) == 0, self.r.below(2) == 0);
                let mut p = vec![self.scale()];
                if !is_uniform {
                    p.push(self.scale());
                }
                if is_around {
                    p.extend([at(self.r), at(self.r)]);
                }
                let child = self.paint(depth - 1);
                with(self, 16 + 2 * u8::from(is_around) + 4 * u8::from(is_uniform), &p, child)
            }
            12 => {
                let (is_skew, is_around) = (self.r.below(2) == 0, self.r.below(2) == 0);
                // a skew by a right angle is nothing
                let mut p = if is_skew {
                    vec![self.r.signed(6000), self.r.signed(6000)]
                } else {
                    vec![self.r.signed(30000)]
                };
                if is_around {
                    p.extend([at(self.r), at(self.r)]);
                }
                let child = self.paint(depth - 1);
                with(self, 24 + 2 * u8::from(is_around) + 4 * u8::from(is_skew), &p, child)
            }
            _ => {
                let mode = self.r.below(28) as u8;
                let (source, backdrop) = (self.paint(depth - 1), self.paint(depth - 1));
                [&[32][..], &three(8), &[mode], &three(8 + source.len()), &source, &backdrop].concat()
            }
        }
    }
}

/// Things behind a list of their offsets, each with what its record has before the offset.
fn records(head: Vec<u8>, before: &[Vec<u8>], things: &[Vec<u8>], is_three: bool) -> Vec<u8> {
    let size = head.len() + before.iter().map(|b| b.len() + if is_three { 3 } else { 4 }).sum::<usize>();
    let (mut out, mut data) = (head, Vec::new());
    for (before, thing) in before.iter().zip(things) {
        out.extend(before);
        let offset = size + data.len();
        if is_three {
            out.extend(three(offset))
        } else {
            out.extend(longs(&[offset as i64]))
        }
        data.extend(thing);
    }
    [out, data].concat()
}

/// The parts of `COLR` in the order of its header, which has 0 for one that is empty: of version 0 one glyph, the last one, with three layers, and behind it all of version 1.
fn table(layers: &[u8], version1: [&[u8]; 5]) -> Vec<u8> {
    let old = words(&[GLYPHS as i64 - 1, 0, 3]);
    let mut offsets: Vec<i64> = Vec::new();
    let mut data: Vec<u8> = Vec::new();
    for part in [&old[..], layers].into_iter().chain(version1) {
        offsets.push(if part.is_empty() { 0 } else { (34 + data.len()) as i64 });
        data.extend(part);
    }
    [words(&[1, 1]), longs(&offsets[..2]), words(&[3]), longs(&offsets[2..]), data].concat()
}

/// What an engine has for a fault: what we have, which is nothing for most; nothing, where we have something that is clear; something else in its place, and the rest of the glyph; or an error, for which
/// Skia draws nothing of the glyph. HarfBuzz has no colors at all for a font in which one graph is too deep.
#[derive(Clone, Copy, Debug, PartialEq)]
enum At {
    Same,
    Nothing,
    Other,
    Error,
    NoColors,
}

/// What is wrong with a paint, the case of `tests/profiles/` that has the same, the paint, and what HarfBuzz and skrifa have for it.
struct Fault {
    name: &'static str,
    case: &'static str,
    paint: Vec<u8>,
    harfbuzz: At,
    skrifa: At,
}

/// Each fault once. The glyph is the first color glyph, and its paints are layers, each an outline that cuts a paint: the first color, this paint, and the second color.
fn faults() -> Vec<Fault> {
    let color = |entry: u8| vec![2, 0, entry, 0x40, 0];
    let gradient = |line: &[u8]| [&[4, 0, 0, 16, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 9][..], line].concat();
    let deep = (0..70).fold(color(0), |inner, _| [&[10, 0, 0, 6, 0, 2][..], &inner].concat());
    let of = |name, case, paint, harfbuzz, skrifa| Fault { name, case, paint, harfbuzz, skrifa };
    vec![
        of(
            "a format that nobody knows",
            "opentype/a-paint-that-nobody-knows",
            vec![33, 0, 0, 0],
            At::Same,
            At::Error,
        ),
        of(
            "a color that the palette has not",
            "opentype/a-color-that-a-palette-has-not",
            color(ENTRIES as u8),
            At::Other,
            At::Other,
        ),
        of(
            "a stop whose color the palette has not",
            "opentype/a-stop-whose-color-a-palette-has-not",
            gradient(&[0, 0, 2, 0, 0, 0, 1, 0x40, 0, 0x40, 0, 0, 99, 0x40, 0]),
            At::Other,
            At::Other,
        ),
        of(
            "a line without stops",
            "opentype/a-line-without-stops",
            gradient(&[0, 0, 0]),
            At::Same,
            At::Nothing,
        ),
        of(
            "a line that goes on in a way that nobody knows",
            "opentype/a-line-that-goes-on-as-nobody-knows",
            gradient(&[9, 0, 2, 0, 0, 0, 1, 0x40, 0, 0x40, 0, 0, 2, 0x40, 0]),
            At::Same,
            At::Same,
        ),
        of(
            "a line with one stop that is repeated",
            "opentype/a-line-of-one-stop",
            gradient(&[1, 0, 1, 0, 0, 0, 1, 0x40, 0]),
            At::Same,
            At::Nothing,
        ),
        of(
            "the glyph itself",
            "opentype/a-glyph-that-paints-itself",
            vec![11, 0, OUTLINES as u8],
            At::Same,
            At::Error,
        ),
        of(
            "its own layers",
            "opentype/a-glyph-that-paints-itself",
            vec![1, 1, 0, 0, 0, 1],
            At::Same,
            At::Error,
        ),
        of(
            "a glyph without colors",
            "opentype/the-colors-of-a-glyph-without-colors",
            vec![11, 0, 0],
            At::Same,
            At::Error,
        ),
        of(
            "layers that the font has not",
            "opentype/layers-that-are-not-there",
            vec![1, 2, 0, 0, 0, 90],
            At::Same,
            At::Error,
        ),
        of(
            "the outline of a glyph that the font has not",
            "opentype/an-outline-that-is-not-there",
            [&[10, 0, 0, 6, 0x10, 0][..], &color(0)].concat(),
            At::Other,
            At::Other,
        ),
        of(
            "a mode that nobody knows",
            "opentype/a-mode-that-nobody-knows",
            [&[32, 0, 0, 8, 28, 0, 0, 13][..], &color(0), &color(1)].concat(),
            At::Same,
            At::Other,
        ),
        of(
            "70 paints, one in the other",
            "opentype/seventy-paints-in-each-other",
            deep,
            At::NoColors,
            At::Error,
        ),
    ]
}

/// A font whose first color glyph has a fault.
fn with_fault(paint: &[u8]) -> Vec<u8> {
    let cut = |glyph: u8, paint: &[u8]| [&[10, 0, 0, 6, 0, glyph][..], paint].concat();
    let all = [cut(0, &[2, 0, 0, 0x40, 0]), cut(2, paint), cut(1, &[2, 0, 1, 0x40, 0])];
    let layers = records(longs(&[3]), &[Vec::new(), Vec::new(), Vec::new()], &all, false);
    let list =
        records(longs(&[1]), &[words(&[OUTLINES as i64])], &[[&[1, 3][..], &longs(&[0])].concat()], false);
    let palette: Vec<u8> = (0..4 * ENTRIES).map(|k| if k % 4 == 3 { 255 } else { 40 + k as u8 }).collect();
    font_of(table(&words(&[0, 0, 1, 1, 2, 2]), [&list, &layers, &[], &[], &[]]), &palette)
}

/// `COLR`: glyphs with graphs, and one of version 0.
fn colr(r: &mut Random) -> Vec<u8> {
    let mut layers: Vec<Vec<u8>> = Vec::new();
    for k in 0..r.below(6) {
        layers.push(Graph { r, layers: k, glyphs: 0 }.paint(2));
    }
    let count = GLYPHS - OUTLINES - 1;
    let mut paints: Vec<Vec<u8>> = Vec::new();
    for k in 0..count {
        let depth = 1 + r.below(5);
        paints.push(Graph { r, layers: layers.len(), glyphs: k }.paint(depth));
    }
    let heads: Vec<Vec<u8>> = (0..count).map(|k| words(&[(OUTLINES + k) as i64])).collect();
    let list = records(longs(&[count as i64]), &heads, &paints, false);
    let none = vec![Vec::new(); layers.len()];
    let layer_list = if layers.is_empty() {
        Vec::new()
    } else {
        records(longs(&[layers.len() as i64]), &none, &layers, false)
    };
    // a clip box for two thirds of the glyphs, which varies for some
    let (mut boxes, mut heads) = (Vec::new(), Vec::new());
    for k in 0..count {
        if r.below(3) == 0 {
            continue;
        }
        let (x, y) = (r.signed(500), r.signed(500));
        let numbers = [x, y, x + 200 + r.below(900) as i64, y + 200 + r.below(900) as i64];
        let varies = r.below(2) == 0;
        let mut own = [&[1 + u8::from(varies)][..], &words(&numbers)].concat();
        if varies {
            own.extend(longs(&[r.below(ROWS - 4) as i64]));
        }
        boxes.push(own);
        heads.push(words(&[(OUTLINES + k) as i64, (OUTLINES + k) as i64]));
    }
    let clips = if boxes.is_empty() {
        Vec::new()
    } else {
        records([&[1][..], &longs(&[boxes.len() as i64])].concat(), &heads, &boxes, true)
    };
    let map = if r.below(2) == 0 {
        Vec::new()
    } else {
        let count = ROWS - r.below(20);
        let mut out = [&[0, 0x07][..], &words(&[count as i64])].concat();
        out.extend((0..count).map(|_| r.below(ROWS) as u8));
        out
    };
    // the two halves of the axis, each with a delta of its own in each row
    let mut store = [words(&[1]), longs(&[12]), words(&[1]), longs(&[12 + 16])].concat();
    store.extend(words(&[1, 2, 0, 0x4000, 0x4000, -0x4000, -0x4000, 0]));
    store.extend(words(&[ROWS as i64, 0, 2, 0, 1]));
    store.extend((0..2 * ROWS).map(|_| r.below(256) as u8));
    let old: Vec<u8> =
        (0..3).flat_map(|_| words(&[r.below(OUTLINES) as i64, r.below(ENTRIES) as i64])).collect();
    table(&old, [&list, &layer_list, &clips, &map, &store])
}

fn font(seed: u64) -> Vec<u8> {
    let mut r = Random::new(seed);
    let colors: Vec<u8> = (0..4 * ENTRIES).map(|_| [0, 255, r.below(256) as u8][r.below(3)]).collect();
    font_of(colr(&mut r), &colors)
}

/// A font with these colors, whose glyphs have no outline: the engines name them only.
fn font_of(colr: Vec<u8>, colors: &[u8]) -> Vec<u8> {
    let palette =
        [&words(&[0, ENTRIES as i64, 1, ENTRIES as i64])[..], &longs(&[14]), &words(&[0]), colors].concat();
    // an axis from -1 to 1, so that its values are places of `COLR` as they are
    let mut axis = words(&[1, 0, 16, 2, 1, 20, 0, 8]);
    axis.extend(b"wght");
    axis.extend(longs(&[-0x10000, 0, 0x10000]));
    axis.extend(words(&[0, 256]));
    let mut head = vec![1, 0, 0, 0, 0, 0, 0x5F0F, 0x3CF5, 0, 1000];
    head.extend([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 200, 0, 8, 2, 0, 0]);
    let hhea = [1, 0, 800, -200, 0, 500, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1];
    let maxp = [1, 0, GLYPHS as i64, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0];
    let mut advances = words(&[500]);
    advances.extend(words(&[0; GLYPHS]));
    sfnt(&mut [
        ("COLR", colr),
        ("CPAL", palette),
        ("fvar", axis),
        ("head", words(&head)),
        ("hhea", words(&hhea)),
        ("hmtx", advances),
        ("maxp", words(&maxp)),
        ("glyf", vec![0, 0]),
        ("loca", vec![0; 2 * (GLYPHS + 1)]),
    ])
}

/// # What is painted
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Matrix([f64; 6]);

impl Matrix {
    /// What is below goes first.
    fn after(self, t: [f64; 6]) -> Matrix {
        let [xx, yx, xy, yy, dx, dy] = self.0;
        Matrix([
            xx * t[0] + xy * t[1],
            yx * t[0] + yy * t[1],
            xx * t[2] + xy * t[3],
            yx * t[2] + yy * t[3],
            xx * t[4] + xy * t[5] + dx,
            yx * t[4] + yy * t[5] + dy,
        ])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    /// The outline of a glyph or a box, under a transform, that cuts what is inside.
    Glyph(u64, Matrix, Vec<Op>),
    Box([f64; 4], Matrix, Vec<Op>),
    /// A color, or a gradient: its numbers, how its line goes on, and its stops.
    Fill(&'static str, Vec<f64>, u64, Vec<(f64, [f64; 4])>, Matrix),
    /// What is put on what is before it with a mode; 3 is a group of its own.
    Group(u64, Vec<Op>),
}

const OVER: u64 = 3;

/// A group that is put over what is before it is the same as what is in it, unless a part of it looks at what is before that part.
fn grouped(mode: u64, all: Vec<Op>) -> Vec<Op> {
    let looks = all.iter().any(|op| matches!(op, Op::Group(mode, _) if *mode != OVER));
    if mode == OVER && !looks { all } else { vec![Op::Group(mode, all)] }
}

/// What cuts nothing is nothing.
fn cut(all: Vec<Op>, op: impl FnOnce(Vec<Op>) -> Op) -> Vec<Op> {
    if all.is_empty() { Vec::new() } else { vec![op(all)] }
}

fn numbers<const N: usize>(value: &Value) -> Result<[f64; N]> {
    let all: Vec<f64> = value.as_array().context("no list")?.iter().map(number).collect::<Result<_>>()?;
    all.try_into().map_err(|_| anyhow::anyhow!("not {N} numbers: {value}"))
}

/// A number, or a fraction.
fn number(value: &Value) -> Result<f64> {
    if let Some(pair) = value.as_array() {
        ensure!(pair.len() == 2, "no fraction: {value}");
        return Ok(number(&pair[0])? / number(&pair[1])?);
    }
    value.as_f64().with_context(|| format!("no number: {value}"))
}

fn kind_of(name: &str) -> Result<&'static str> {
    ["solid", "linear", "radial", "sweep"]
        .into_iter()
        .find(|kind| *kind == name)
        .with_context(|| format!("no paint {name}"))
}

/// Our tree: what it paints, in order.
fn of_tree(tree: &Value, t: Matrix) -> Result<Vec<Op>> {
    let Some(all) = tree.as_array() else { return Ok(Vec::new()) };
    Ok(match all[0].as_str().context("no name")? {
        "layers" => {
            let mut ops = Vec::new();
            for layer in all[1].as_array().context("no layers")? {
                ops.extend(of_tree(layer, t)?);
            }
            ops
        }
        "glyph" => cut(of_tree(&all[2], t)?, |ops| Op::Glyph(all[1].as_u64().unwrap_or(u64::MAX), t, ops)),
        "box" => {
            let corners = numbers(&all[1])?;
            cut(of_tree(&all[2], t)?, |ops| Op::Box(corners, t, ops))
        }
        "moved" => of_tree(&all[2], t.after(numbers(&all[1])?))?,
        "composite" => {
            let (mode, source) = (known(&all[1], 27)?, of_tree(&all[2], t)?);
            let mut ops = of_tree(&all[3], t)?;
            ops.extend(grouped(mode, source));
            grouped(OVER, ops)
        }
        "solid" => vec![Op::Fill("solid", Vec::new(), 0, vec![(0.0, numbers(&all[1])?)], t)],
        name => vec![Op::Fill(kind_of(name)?, list(&all[1])?, known(&all[2], 2)?, stops(&all[3])?, t)],
    })
}

fn list(value: &Value) -> Result<Vec<f64>> {
    value.as_array().context("no list")?.iter().map(number).collect()
}

/// A number of a line or a mode, where nobody knows one that is above the last one: a line is padded then, and a mode clears both.
fn known(value: &Value, last: u64) -> Result<u64> {
    let n = value.as_u64().with_context(|| format!("no number: {value}"))?;
    Ok(if n > last { 0 } else { n })
}

/// The stops of a line in order;
/// a color has whether it is that of the text before it in the answers of the engines.
fn stops(value: &Value) -> Result<Vec<(f64, [f64; 4])>> {
    let mut all: Vec<(f64, [f64; 4])> = Vec::new();
    for stop in value.as_array().context("no stops")? {
        let [offset] = numbers(&stop[0])?;
        let own = list(&stop[1])?;
        all.push((offset, own[own.len().saturating_sub(4)..].try_into().ok().context("no color")?));
    }
    all.sort_by(|a, b| a.0.total_cmp(&b.0));
    Ok(all)
}

/// What has begun in the answer of an engine.
enum Begun {
    Glyph(u64, Matrix),
    Box([f64; 4], Matrix),
    Group,
}

/// The answer of an engine: a list, in which what cuts and what groups has an end.
pub fn of_engine(answer: &Value) -> Result<Vec<Op>> {
    let mut open: Vec<(Begun, Vec<Op>)> = vec![(Begun::Group, Vec::new())];
    for op in answer.as_array().context("no list of paints")? {
        let name = op[0].as_str().context("no name")?;
        ensure!(name != "error", "{op}");
        let t = Matrix(numbers(&op[1])?);
        let begun = match name {
            "glyph" => Some(Begun::Glyph(op[2].as_u64().context("no glyph")?, t)),
            "box" => Some(Begun::Box(numbers(&op[2])?, t)),
            "group" => Some(Begun::Group),
            _ => None,
        };
        if let Some(begun) = begun {
            open.push((begun, Vec::new()));
            continue;
        }
        let done = match name {
            "end" | "mode" => {
                let (begun, all) = open.pop().context("an end without a beginning")?;
                match begun {
                    Begun::Glyph(glyph, t) => cut(all, |ops| Op::Glyph(glyph, t, ops)),
                    Begun::Box(corners, t) => cut(all, |ops| Op::Box(corners, t, ops)),
                    Begun::Group => grouped(op[2].as_u64().context("no mode")?, all),
                }
            }
            "solid" => {
                let [_, color @ ..] = numbers::<5>(&op[2])?;
                vec![Op::Fill("solid", Vec::new(), 0, vec![(0.0, color)], t)]
            }
            _ => vec![Op::Fill(kind_of(name)?, list(&op[2])?, known(&op[3], 2)?, stops(&op[4])?, t)],
        };
        open.last_mut().context("an end without a beginning")?.1.extend(done);
    }
    ensure!(open.len() == 1, "something has no end");
    Ok(open.pop().context("no list")?.1)
}

/// A gradient as skrifa has it: the stops from 0 to 1; where a linear one is at three points; the circles at 0 and 1; and the angles at 0 and 1, the larger one first, in half turns against the clock.
fn moved(op: &Op, is_skrifa: bool) -> Op {
    let Op::Fill(kind, n, extend, stops, t) = op else { return op.clone() };
    let (Some(first), Some(last)) = (stops.first(), stops.last()) else { return op.clone() };
    // one stop is the color of the whole line
    if first.0 == last.0 {
        return op.clone();
    }
    let (first, last) = (first.0, last.0);
    let between = |a: f64, b: f64, at: f64| a + (b - a) * at;
    let mut own: Vec<(f64, [f64; 4])> =
        stops.iter().map(|(at, color)| ((at - first) / (last - first), *color)).collect();
    let points = [(0.0, 0.0), (1000.0, 0.0), (0.0, 1000.0)];
    let n = match *kind {
        "linear" if is_skrifa => {
            let (dx, dy) = (n[2] - n[0], n[3] - n[1]);
            points.iter().map(|(x, y)| ((x - n[0]) * dx + (y - n[1]) * dy) / (dx * dx + dy * dy)).collect()
        }
        "linear" => {
            let cross = |x: f64, y: f64| (x - n[0]) * (n[5] - n[1]) - (y - n[1]) * (n[4] - n[0]);
            points.iter().map(|(x, y)| (cross(*x, *y) / cross(n[2], n[3]) - first) / (last - first)).collect()
        }
        "radial" if !is_skrifa => {
            [first, last].iter().flat_map(|&at| (0..3).map(move |k| between(n[k], n[k + 3], at))).collect()
        }
        "sweep" => {
            let mut angles = if is_skrifa {
                [(360.0 - n[2]) / 180.0, (360.0 - n[3]) / 180.0]
            } else {
                [between(n[2], n[3], first), between(n[2], n[3], last)]
            };
            if angles[0] < angles[1] {
                angles.swap(0, 1);
                own.reverse();
                own.iter_mut().for_each(|stop| stop.0 = 1.0 - stop.0);
            }
            vec![n[0], n[1], angles[0], angles[1]]
        }
        _ => n.clone(),
    };
    Op::Fill(kind, n, *extend, if *kind == "solid" { stops.clone() } else { own }, *t)
}

/// Every gradient in a list as skrifa has it.
pub fn all_moved(all: &[Op], is_skrifa: bool) -> Vec<Op> {
    all.iter()
        .map(|op| match op {
            Op::Glyph(glyph, t, inner) => Op::Glyph(*glyph, *t, all_moved(inner, is_skrifa)),
            Op::Box(corners, t, inner) => Op::Box(*corners, *t, all_moved(inner, is_skrifa)),
            Op::Group(mode, inner) => Op::Group(*mode, all_moved(inner, is_skrifa)),
            fill => moved(fill, is_skrifa),
        })
        .collect()
}

/// What an engine's numbers can be away from ours: a part of the largest number that took part, which is no less than `most`. HarfBuzz and skrifa work out angles in 32 bits, and four transforms in each
/// other were 2.5 parts in a million away. A step of a number of 2.14 is six times as much as what is allowed near 1.
fn is_near(a: f64, b: f64, most: f64) -> bool {
    (a - b).abs() <= 1e-5 * a.abs().max(most)
}

fn are_near(a: &[f64], b: &[f64]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| is_near(*a, *b, 1.0))
}

/// The same lengths, which are sums of others that can be larger than they are themselves.
fn are_lengths(a: &[f64], b: &[f64]) -> bool {
    let most = a.iter().fold(1000.0, |most: f64, n| most.max(n.abs()));
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| is_near(*a, *b, most))
}

fn is_matrix(a: &Matrix, b: &Matrix) -> bool {
    are_near(&a.0[..4], &b.0[..4]) && are_lengths(&a.0[4..], &b.0[4..])
}

/// How an engine gives what is not exact: whether a box is ours, and how far its alpha is from ours in 255ths.
#[derive(Clone, Copy)]
struct Gives {
    is_box: fn(&[f64; 4], &[f64; 4]) -> bool,
    alpha: f64,
}

/// The same color, where a clear one has none.
fn is_color(a: &[f64; 4], b: &[f64; 4], by: f64) -> bool {
    (a[3] - b[3]).abs() <= by
        && (a[3] <= by || a[..3].iter().zip(&b[..3]).all(|(a, b)| (a - b).abs() <= 1e-3))
}

/// A box that is not rounded, where ours is: away from its middle, to whole numbers. skrifa's numbers are right to an eight thousandth.
fn is_box_around(ours: &[f64; 4], theirs: &[f64; 4]) -> bool {
    const BY: f64 = 1.0 / 8000.0;
    let is =
        |k: usize, round: fn(f64) -> f64| [-BY, 0.0, BY].iter().any(|by| round(theirs[k] + by) == ours[k]);
    is(0, f64::floor) && is(1, f64::floor) && is(2, f64::ceil) && is(3, f64::ceil)
}

/// Whether HarfBuzz takes the paints of a tree for bounded, with what is before them: `hb-paint-bounded.hh` has two cases of the page's list for modes the other way round. Two paints in which each cuts the
/// other are bounded if both are, and not if either is, and of all others it is enough that either is. So nothing before a composition, which is bounded, makes the composition that is put over it bounded.
fn has_bounds(tree: &Value, is_cut: bool, before: bool) -> Result<bool> {
    let Some(all) = tree.as_array() else { return Ok(before) };
    Ok(match all[0].as_str().context("no name")? {
        "layers" => {
            let layers = all[1].as_array().context("no layers")?;
            layers.iter().try_fold(before, |before, layer| has_bounds(layer, is_cut, before))?
        }
        "glyph" | "box" => has_bounds(&all[2], true, before)?,
        "moved" => has_bounds(&all[2], is_cut, before)?,
        "composite" => {
            let (source, backdrop) = (has_bounds(&all[2], is_cut, true)?, has_bounds(&all[3], is_cut, true)?);
            before
                || match all[1].as_u64().context("no mode")? {
                    0 => true,
                    1 | 7 => source,
                    2 | 8 => backdrop,
                    5 | 6 => source && backdrop,
                    _ => source || backdrop,
                }
        }
        _ => before && is_cut,
    })
}

/// The first thing that is not the same.
fn difference(ours: &[Op], theirs: &[Op], gives: Gives) -> Option<String> {
    if ours.len() != theirs.len() {
        return Some(format!("{} paints beside each other, and {} there", ours.len(), theirs.len()));
    }
    ours.iter().zip(theirs).find_map(|(a, b)| match (a, b) {
        (Op::Glyph(g, s, a), Op::Glyph(h, t, b)) if g == h && is_matrix(s, t) => difference(a, b, gives),
        (Op::Box(g, s, a), Op::Box(h, t, b)) if (gives.is_box)(g, h) && is_matrix(s, t) => {
            difference(a, b, gives)
        }
        (Op::Group(m, a), Op::Group(n, b)) if m == n => difference(a, b, gives),
        (Op::Fill(k, m, e, s, t), Op::Fill(l, n, f, u, v))
            if k == l
                && (if *k == "radial" { are_lengths(m, n) } else { are_near(m, n) })
                && e == f
                && s.len() == u.len()
                && s.iter()
                    .zip(u)
                    .all(|(a, b)| is_near(a.0, b.0, 1.0) && is_color(&a.1, &b.1, gives.alpha))
                && is_matrix(t, v) =>
        {
            None
        }
        _ => Some(format!("{a:?}, and there {b:?}")),
    })
}

/// # Both sides
#[derive(Clone, Debug, PartialEq)]
enum Verdict {
    Alike,
    /// Another answer, which the case of `tests/profiles/` with this name has as well.
    Known(&'static str),
    Differs(String),
}

/// What an engine has for a glyph with a fault, next to ours.
fn at_fault(ours: &[Op], answer: &Value, is_skrifa: bool) -> Result<At> {
    if answer.is_null() {
        return Ok(At::NoColors);
    }
    if answer.as_array().context("no paints")?.iter().any(|op| op[0] == "error") {
        return Ok(At::Error);
    }
    let differ = |a: &[Op], b: &[Op]| difference(a, b, Gives { is_box: |a, b| a == b, alpha: 0.0 }).is_some();
    let mut both = [ours.to_vec(), of_engine(answer)?];
    if is_skrifa {
        both = [all_moved(&both[0], false), all_moved(&both[1], true)];
    }
    let [ours, theirs] = &both;
    let ([first, middle @ .., last], [a, own @ .., z]) = (&theirs[..], &ours[..]) else {
        bail!("no rest of the glyph: {theirs:?}")
    };
    ensure!(
        middle.len() < 2 && !differ(&[a.clone(), z.clone()], &[first.clone(), last.clone()]),
        "{theirs:?}, and here {ours:?}"
    );
    Ok(match (differ(own, middle), middle.is_empty()) {
        (false, _) => At::Same,
        (true, true) => At::Nothing,
        (true, false) => At::Other,
    })
}

struct Sides {
    ours: Worker,
    harfbuzz: Worker,
    skrifa: Worker,
}

impl Sides {
    /// Every fault, with what is otherwise than its line says.
    fn faults(&mut self, found: &Path) -> Result<Vec<String>> {
        let mut wrong = Vec::new();
        for (k, Fault { name, paint, harfbuzz, skrifa, .. }) in faults().into_iter().enumerate() {
            let path = found.join(format!("fault-{k}.ttf"));
            std::fs::write(&path, with_fault(&paint))?;
            let (ours, theirs) = self.ask(&path, OUTLINES, None)?;
            let tree = of_tree(&ours["paints"], Matrix([1.0, 0.0, 0.0, 1.0, 0.0, 0.0]))?;
            let is_rest = |op: Option<&Op>, glyph: u64| matches!(op, Some(Op::Glyph(own, _, all)) if *own == glyph && matches!(all[..], [Op::Fill("solid", ..)]));
            if !is_rest(tree.first(), 0) || !is_rest(tree.last(), 1) || tree.len() > 3 {
                wrong.push(format!("{name}: not the rest of the glyph here: {tree:?}"));
            }
            for (with, answer, row) in [("HarfBuzz", &theirs[0], harfbuzz), ("skrifa", &theirs[1], skrifa)] {
                match at_fault(&tree, answer, with == "skrifa") {
                    Ok(there) if there == row => {}
                    other => wrong.push(format!("{name}, {with}: {other:?}, and not {row:?}")),
                }
            }
            std::fs::remove_file(&path)?;
        }
        Ok(wrong)
    }

    /// The answers about a glyph: ours, and those of HarfBuzz and of skrifa.
    fn ask(&mut self, path: &Path, glyph: usize, place: Option<i64>) -> Result<(Value, [Value; 2])> {
        let file = path.to_str().context("a path is not UTF-8")?;
        let line = format!("paint|{file}|{glyph}|{}", place.map_or(String::new(), |place| place.to_string()));
        let theirs: [Value; 2] = [answer(self.harfbuzz.ask(&line)?)?, answer(self.skrifa.ask(&line)?)?];
        let mut request = json!({ "said": "painted", "of": file, "glyph": glyph });
        if let Some(place) = place {
            request["axes"] = json!([["wght", place, 0x4000]]);
        }
        let mut ours: Value = answer(self.ours.ask(&request)?)?;
        let own = ours["painted"].take();
        match own.get("fault") {
            Some(why) => bail!("{file}, glyph {glyph}: {why}"),
            None => Ok((own, theirs)),
        }
    }

    /// What HarfBuzz and skrifa have otherwise than we do for a glyph at a place on the axis.
    fn compare(&mut self, path: &Path, glyph: usize, place: Option<i64>) -> Result<[Verdict; 2]> {
        let (own, theirs) = self.ask(path, glyph, place)?;
        if own.is_null() || theirs[0].is_null() || theirs[1].is_null() {
            let all = [own.is_null(), theirs[0].is_null(), theirs[1].is_null()];
            return Ok([1, 2].map(|k| {
                if all[0] == all[k] {
                    Verdict::Alike
                } else {
                    Verdict::Differs(format!("no colors: {all:?}"))
                }
            }));
        }
        verdicts(&own, &theirs)
    }
}

/// What a glyph of ours paints, in order: nothing where it is not bounded and has no box, and else its paints inside of that.
pub fn tree(own: &Value) -> Result<Vec<Op>> {
    let unit = Matrix([1.0, 0.0, 0.0, 1.0, 0.0, 0.0]);
    let paints = of_tree(&own["paints"], unit)?;
    if !own["box"].is_null() {
        let corners = numbers(&own["box"])?;
        return Ok(cut(paints, |ops| Op::Box(corners, unit, ops)));
    }
    Ok(if own["isBounded"] == true { paints } else { Vec::new() })
}

/// What the answers of HarfBuzz and skrifa are to ours.
fn verdicts(own: &Value, theirs: &[Value; 2]) -> Result<[Verdict; 2]> {
    let unit = Matrix([1.0, 0.0, 0.0, 1.0, 0.0, 0.0]);
    let mut tree = of_tree(&own["paints"], unit)?;
    let has_box = !own["box"].is_null();
    if has_box {
        let corners = numbers(&own["box"])?;
        tree = cut(tree, |ops| Op::Box(corners, unit, ops));
    }
    let same = |a: &[f64; 4], b: &[f64; 4]| are_near(a, b);
    // a byte there, which is cut and not rounded, and a float here
    let (bytes, floats) = (Gives { is_box: same, alpha: 1.01 }, Gives { is_box: same, alpha: 1e-3 });
    let is_drawn = has_box || own["isBounded"].as_bool().context("no bounds")?;
    let is_drawn_there = has_box || has_bounds(&own["paints"], false, true)?;
    let harfbuzz = difference(if is_drawn_there { &tree } else { &[] }, &of_engine(&theirs[0])?, bytes);
    let (ours, skrifa) = (all_moved(&tree, false), all_moved(&of_engine(&theirs[1])?, true));
    Ok([
        match harfbuzz {
            Some(how) => Verdict::Differs(how),
            None if is_drawn != is_drawn_there && !tree.is_empty() => {
                Verdict::Known("opentype/two-paints-of-which-one-has-an-end")
            }
            None => Verdict::Alike,
        },
        match (
            difference(&ours, &skrifa, floats),
            difference(&ours, &skrifa, Gives { is_box: is_box_around, ..floats }),
        ) {
            (_, Some(how)) => Verdict::Differs(how),
            (Some(_), None) => Verdict::Known("opentype/a-clip-box-of-an-instance"),
            (None, None) if !is_drawn && !tree.is_empty() => {
                Verdict::Known("opentype/a-glyph-without-an-end")
            }
            (None, None) => Verdict::Alike,
        },
    ])
}

fn run(options: &Options) -> Result<bool> {
    let mut sides = Sides {
        ours: options.ours(),
        harfbuzz: worker(harfbuzz(options.input("harfbuzz")?)?),
        skrifa: worker(skrifa(options.input("skrifa")?)?),
    };
    println!("with HarfBuzz {} and skrifa {}", options.version("harfbuzz")?, options.version("skrifa")?);
    std::fs::create_dir_all(&options.found)
        .with_context(|| format!("creating {}", options.found.display()))?;
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut known: BTreeMap<&str, usize> = BTreeMap::new();
    let mut is_good = true;
    let wrong = sides.faults(&options.found)?;
    wrong.iter().for_each(|why| println!("{why}"));
    println!(
        "{} paints that are not well formed, {} with another answer than their rows say",
        faults().len(),
        wrong.len()
    );
    for fault in faults() {
        let others = [fault.harfbuzz, fault.skrifa].into_iter().filter(|at| *at != At::Same).count();
        *known.entry(fault.case).or_default() += others;
    }
    let mut ask = |sides: &mut Sides, path: &Path, glyph: usize, place: Option<i64>| -> Result<bool> {
        let mut alike = true;
        for (with, verdict) in ["HarfBuzz", "skrifa"].into_iter().zip(sides.compare(path, glyph, place)?) {
            let key = match verdict {
                Verdict::Alike => format!("{with}: alike"),
                Verdict::Known(case) => {
                    *known.entry(case).or_default() += 1;
                    format!("{with}: as in {case}")
                }
                Verdict::Differs(how) => {
                    (alike, is_good) = (false, false);
                    println!(
                        "{}: glyph {glyph} at {place:?}, {with}: {}",
                        path.display(),
                        how.chars().take(600).collect::<String>()
                    );
                    format!("{with}: DIFFERENT")
                }
            };
            *counts.entry(key).or_default() += 1;
        }
        Ok(alike)
    };
    for path in &options.cases {
        for glyph in OUTLINES..GLYPHS {
            [-0x4000, 0, 0x2000, 0x4000]
                .into_iter()
                .try_for_each(|place| ask(&mut sides, path, glyph, Some(place)).map(drop))?;
        }
    }
    if options.cases.is_empty() {
        println!("seed {}, {} seconds", options.seed, options.seconds);
        let started = Instant::now();
        for file in REAL {
            let path: PathBuf = options.input("harfbuzz")?.join(file);
            (0..40).try_for_each(|glyph| ask(&mut sides, &path, glyph, None).map(drop))?;
        }
        let mut seed = options.seed;
        while started.elapsed() < Duration::from_secs(options.seconds) {
            let path = options.found.join(format!("{seed}.ttf"));
            std::fs::write(&path, font(seed))?;
            let mut r = Random::new(seed);
            let mut alike = true;
            for glyph in OUTLINES..GLYPHS {
                for place in [0, r.signed(0x4000), [-0x4000, 0x4000][r.below(2)]] {
                    alike &= ask(&mut sides, &path, glyph, Some(place))?;
                }
            }
            if alike {
                std::fs::remove_file(&path)?;
            }
            seed += 1;
        }
    }
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let asked: usize = counts.values().sum();
    ensure!(asked > 0, "nothing was compared");
    let differ: usize =
        counts.iter().filter(|(what, _)| what.ends_with("DIFFERENT")).map(|(_, count)| count).sum();
    let (asked, differ) = (asked + 2 * faults().len(), differ + wrong.len());
    let compared = Compared::of(Path::new("."), (asked, differ), known)?;
    compared.say()?;
    println!("{asked} color glyphs: {}", compared.shown());
    Ok(is_good && wrong.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn are_alike(ours: &[Op], theirs: &[Op]) -> bool {
        difference(ours, theirs, Gives { is_box: |a, b| a == b, alpha: 1.01 }).is_none()
    }

    fn tree(text: &str) -> Vec<Op> {
        of_tree(&serde_json::from_str(text).unwrap(), Matrix([1.0, 0.0, 0.0, 1.0, 0.0, 0.0])).unwrap()
    }

    fn engine(text: &str) -> Vec<Op> {
        of_engine(&serde_json::from_str(text).unwrap()).unwrap()
    }

    /// spec 064 FR5: the same paints are the same, whatever an engine puts around them, and every number that is another one is found.
    #[test]
    fn wrong_paints_are_refused() {
        let ours = tree(
            r#"["layers",[["glyph",4,["moved",[[2,1],[0,1],[0,1],[1,1],[10,1],[0,1]],["solid",[[255,1],[0,1],[0,1],[255,2]]]]], ["composite",7,["glyph",5,["solid",[0,0,9,255]]],["glyph",6,["solid",[0,9,0,255]]]]]]"#,
        );
        let right = r#"[["group",[1,0,0,1,0,0]],["glyph",[1,0,0,1,0,0],4],["solid",[2,0,0,1,10,0],[0,255,0,0,128]],["end",[1,0,0,1,0,0]],["mode",[1,0,0,1,0,0],3],
            ["group",[1,0,0,1,0,0]],["glyph",[1,0,0,1,0,0],6],["solid",[1,0,0,1,0,0],[0,0,9,0,255]],["end",[1,0,0,1,0,0]],
            ["group",[1,0,0,1,0,0]],["glyph",[1,0,0,1,0,0],5],["solid",[1,0,0,1,0,0],[1,0,0,9,255]],["end",[1,0,0,1,0,0]],["mode",[1,0,0,1,0,0],7],["mode",[1,0,0,1,0,0],3]]"#;
        assert!(are_alike(&ours, &engine(right)));
        for (from, to) in [
            (",4],", ",3],"),
            ("[2,0,0,1,10,0]", "[2,0,0,1,11,0]"),
            ("[0,255,0,0,128]", "[0,255,0,0,126]"),
            ("[0,255,0,0,128]", "[0,254,0,0,128]"),
            (",7],[", ",8],["),
            ("[0,0,9,0,255]", "[0,0,0,9,255]"),
        ] {
            assert!(right.contains(from));
            assert!(!are_alike(&ours, &engine(&right.replacen(from, to, 1))), "{from}");
        }
        assert!(of_engine(&serde_json::from_str(r#"[["error","why"]]"#).unwrap()).is_err());
        // a group that is put over what is before it is what is in it, and what cuts nothing is nothing
        assert_eq!(
            engine(
                r#"[["group",[1,0,0,1,0,0]],["glyph",[1,0,0,1,0,0],4],["end",[1,0,0,1,0,0]],["mode",[1,0,0,1,0,0],3]]"#
            ),
            Vec::new()
        );
    }

    /// spec 064 FR5: gradients as a font has them and as skrifa does, by hand: a linear one from x = 100 to 300 whose stops are at ¼ and ¾, circles, and a sweep from 90° to 180° with the whole line.
    #[test]
    fn gradients_from_0_to_1() {
        let line = |a: &str, b: &str| format!("0,[[[{a}],[0,0,0,255]],[[{b}],[255,0,0,255]]]");
        let engines = |ours: &str, theirs: &str| {
            are_alike(&all_moved(&tree(ours), false), &all_moved(&engine(&format!("[{theirs}]")), true))
        };
        let t = "[1,0,0,1,0,0]";
        let both = [
            (
                format!(r#"["linear",[100,0,300,50,100,80],{}]"#, line("[1,4]", "[3,4]")),
                format!(r#"["linear",{t},[150,0,250,0],{}]"#, line("0", "1")),
            ),
            (
                format!(r#"["radial",[0,0,10,100,0,50],{}]"#, line("[1,2]", "[1,1]")),
                format!(r#"["radial",{t},[50,0,30,100,0,50],{}]"#, line("0", "1")),
            ),
        ];
        for (ours, theirs) in &both {
            assert!(engines(ours, theirs), "{ours}");
        }
        assert!(!engines(&both[0].0, &both[0].1.replace("250", "251")));
        assert!(!engines(&both[1].0, &both[1].1.replace(",30,", ",31,")));
        let turned = r#"0,[[[0],[255,0,0,255]],[[1],[0,0,0,255]]]"#;
        let sweep = format!(r#"["sweep",[5,6,[1,2],[1,1]],{}]"#, line("0", "1"));
        assert!(engines(&sweep, &format!(r#"["sweep",{t},[5,6,180,270],{turned}]"#)));
        assert!(!engines(&sweep, &format!(r#"["sweep",{t},[5,6,180,270],{}]"#, line("0", "1"))));
    }

    /// spec 064 FR5: a font is the same for a seed.
    #[test]
    fn fonts_of_seeds() {
        assert_eq!(font(5), font(5));
        assert_ne!(font(5), font(6));
    }
}
