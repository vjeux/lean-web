//! Outlines of glyphs at any place on the axes (spec 064 FR2, FR3): `cargo xtask differential fonts/outlines`, the glyphs of all fonts of `font-corpus`, with the outlines of TrueType, `CFF ` and `CFF2` and
//! the variations of `gvar`, `HVAR`, `avar` and the blends of charstrings, and random TrueType outlines that vary (`made.rs`), in FreeType, skrifa, HarfBuzz and `lean-web-fonts`.
//!
//! No side is asked to fit anything to a grid. Ours are exact numbers in the units of the font. FreeType has 64ths of a pixel, and is asked for as many pixels per em as the font has units: it says where each
//! point is, on the curve or not, and so do we. skrifa and HarfBuzz give paths, which are compared contour by contour, wherever each begins. Rounding adds up in an engine, by at most [`FREETYPE`],
//! [`SKRIFA`] and [`HARFBUZZ`] units for a coordinate, and the largest of each is said at the end. Two rows of `docs/disagreements.md` are about what FreeType and skrifa round before that, and we are asked for
//! the same then (`Fonts.Rounding`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, ensure};
use conformance::{Compared, Worker};
use serde_json::{Value, json};

use crate::engines::{Options, Random, answer, freetype, harfbuzz, skrifa, worker};
use crate::{charstrings, made};

/// How far a coordinate of an engine can be from the exact one, in units of the font; in a font that nobody made eight times as far, where components are in each other with a matrix for each.
const FREETYPE: f64 = 2.0 / 64.0;
const SKRIFA: f64 = 2.0 / 64.0;
const HARFBUZZ: f64 = 1.0 / 256.0;
/// A line that is shorter than this can be there on one side alone: two points of an instance that are one for an engine can be two here. In a font that nobody made it is eight times as long, too.
const SHORT: f64 = 1.0 / 16.0;
/// The cases of `tests/profiles/` with the answers that an engine gives otherwise here: HarfBuzz has places of single precision, draws charstrings that count without what they count, and knows no FontMatrix;
/// and FreeType opens no font whose FDSelect has ranges of 32 bits.
const SINGLE: &str = "opentype/a-place-in-single-precision";
const COUNTS: &str = "cff/a-charstring-that-counts";
const SLANTS: &str = "cff/a-matrix-that-slants";
const LONG_RANGES: &str = "cff/ranges-of-32-bits";
/// How many glyphs are asked for at once.
const LOT: usize = 64;

pub fn main(arguments: &[String]) -> ExitCode {
    match Options::of(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("fonts-check compare outlines: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// # Fonts
/// What has to be known of a font to ask about it: its axes, each with its tag and its least, usual and largest value in 65536ths, its glyphs and its units.
#[derive(Clone, Debug)]
pub struct Font {
    pub path: PathBuf,
    pub glyphs: usize,
    pub units: i64,
    pub axes: Vec<(String, [i64; 3])>,
    /// Whether its outlines are charstrings.
    pub is_cff: bool,
    /// What it is, if it is one that nobody made.
    pub made: Option<charstrings::Made>,
}

impl Font {
    pub fn read(path: &Path) -> Result<Font> {
        let data = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let u16_at = |at: usize| data.get(at..at + 2).map(|b| i64::from(u16::from_be_bytes([b[0], b[1]])));
        let i32_at =
            |at: usize| data.get(at..at + 4).map(|b| i64::from(i32::from_be_bytes([b[0], b[1], b[2], b[3]])));
        let count = u16_at(4).context("no sfnt")? as usize;
        let table = |tag: &[u8]| {
            (0..count)
                .map(|k| 12 + 16 * k)
                .find(|&at| data.get(at..at + 4) == Some(tag))
                .and_then(|at| i32_at(at + 8))
                .map(|at| at as usize)
        };
        let (head, maxp) = (table(b"head").context("no head")?, table(b"maxp").context("no maxp")?);
        let mut axes = Vec::new();
        if let Some(fvar) = table(b"fvar") {
            let (first, count, size) = (
                u16_at(fvar + 4).context("cut")?,
                u16_at(fvar + 8).context("cut")?,
                u16_at(fvar + 10).context("cut")?,
            );
            for k in 0..count {
                let at = fvar + (first + k * size) as usize;
                let tag = String::from_utf8_lossy(data.get(at..at + 4).context("cut")?).into_owned();
                axes.push((
                    tag,
                    [
                        i32_at(at + 4).context("cut")?,
                        i32_at(at + 8).context("cut")?,
                        i32_at(at + 12).context("cut")?,
                    ],
                ));
            }
        }
        let is_cff = table(b"CFF ").or_else(|| table(b"CFF2")).is_some();
        Ok(Font {
            path: path.to_path_buf(),
            glyphs: u16_at(maxp + 4).context("cut")? as usize,
            units: u16_at(head + 18).context("cut")?,
            axes,
            is_cff,
            made: None,
        })
    }

    /// A place on the axes: an end, the middle, or any number of eighths between.
    pub fn place(&self, r: &mut Random) -> Vec<i64> {
        let any = |r: &mut Random, [least, usual, most]: [i64; 3]| match r.below(6) {
            0 => least,
            1 => usual,
            2 => most,
            _ => (least + r.below((most - least).max(1) as usize) as i64) >> 13 << 13,
        };
        self.axes.iter().map(|(_, values)| any(r, *values).clamp(values[0], values[2])).collect()
    }
}

/// Every font in a directory and below it, in the order of their names.
pub fn fonts_below(directory: &Path, found: &mut Vec<PathBuf>) -> Result<()> {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(directory)
        .with_context(|| format!("reading {}", directory.display()))?
        .map(|entry| Ok(entry?.path()))
        .collect::<Result<_>>()?;
    entries.sort();
    for path in entries {
        if path.is_dir() {
            fonts_below(&path, found)?;
        } else if path.extension().is_some_and(|e| e == "ttf" || e == "otf") {
            found.push(path);
        }
    }
    Ok(())
}

/// # Outlines
type Point = (f64, f64);

/// Points with what each is: on the curve, or for a curve of two or of three points; and the last one of each contour.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Points {
    points: Vec<(Point, u8)>,
    ends: Vec<usize>,
}

const ON: u8 = 1;
const CONIC: u8 = 0;
const CUBIC: u8 = 2;

impl Points {
    /// As FreeType has those of charstrings: of a contour that comes back to its first point that one alone, no line without a length, and no contour of one point.
    fn closed(&self) -> Points {
        let (mut out, mut first) = (Points::default(), 0);
        for &end in &self.ends {
            let mut own = self.points[first..=end].to_vec();
            first = end + 1;
            own.dedup_by(|b, a| a.1 == ON && a == b);
            if own.len() > 1 && own[0].1 == ON && own[own.len() - 1] == own[0] {
                own.pop();
            }
            if own.len() > 1 {
                out.points.extend(own);
                out.ends.push(out.points.len() - 1);
            }
        }
        out
    }
}

impl Points {
    /// The path of a glyph of charstrings: each contour begins on the curve, and two points beside it make a curve with the next one, or with the first.
    pub fn path(&self) -> Vec<Vec<Vec<f64>>> {
        let mut first = 0;
        let contour = |&end: &usize| {
            let own = &self.points[first..=end];
            first = end + 1;
            let mut all = vec![vec![own[0].0.0, own[0].0.1]];
            let mut before = Vec::new();
            for (p, kind) in own[1..].iter().chain([&own[0]]) {
                before.extend([p.0, p.1]);
                if *kind == ON {
                    all.push(std::mem::take(&mut before));
                }
            }
            all
        };
        self.ends.iter().map(contour).collect()
    }
}

/// A contour as curves, each with its first point: lines of two points, and curves of three and of four.
type Contour = Vec<Vec<Point>>;

fn distance(a: Point, b: Point) -> f64 {
    (a.0 - b.0).abs().max((a.1 - b.1).abs())
}

/// The contours of a path that are more than a point, each closed.
fn contours(path: &[Vec<Vec<f64>>]) -> Vec<Contour> {
    let mut all = Vec::new();
    for commands in path {
        let Some(start) = commands.first().filter(|start| start.len() == 2).map(|start| (start[0], start[1]))
        else {
            continue;
        };
        let (mut now, mut contour) = (start, Contour::new());
        let closing = vec![start.0, start.1];
        for command in commands[1..].iter().chain([&closing]) {
            let points: Vec<Point> =
                std::iter::once(now).chain(command.chunks(2).map(|p| (p[0], p[1]))).collect();
            if points.len() == 2 && points[0] == points[1] {
                continue;
            }
            now = points[points.len() - 1];
            contour.push(points);
        }
        if !contour.is_empty() {
            all.push(contour);
        }
    }
    all
}

/// How far two contours are from each other at most, wherever each of them begins; nothing if they are not made of the same lines and curves. The first points of curves follow from the ones before.
fn apart(a: &Contour, b: &Contour, most: f64, short: f64) -> Option<f64> {
    let is_short = |points: &Vec<Point>| points.len() == 2 && distance(points[0], points[1]) < short;
    let from = |k: usize| {
        let (mut i, mut j, mut far) = (0, 0, 0.0_f64);
        while i < a.len() || j < b.len() {
            let (x, y) = (a.get(i), if j < b.len() { b.get((j + k) % b.len()) } else { None });
            let one = x.zip(y).filter(|(x, y)| x.len() == y.len()).map(|(x, y)| {
                x.iter().zip(y).skip(1).fold(0.0, |far: f64, (p, q)| far.max(distance(*p, *q)))
            });
            if let Some(one) = one.filter(|one| *one <= most) {
                (i, j, far) = (i + 1, j + 1, far.max(one));
            } else if x.is_some_and(is_short) {
                i += 1;
            } else if y.is_some_and(is_short) {
                j += 1;
            } else {
                return None;
            }
        }
        Some(far)
    };
    // contours begin at the same point in most engines, and somewhere else in few glyphs
    from(0).or_else(|| {
        (1..b.len())
            .filter_map(from)
            .fold(None, |least: Option<f64>, far| Some(least.map_or(far, |least| least.min(far))))
    })
}

/// Where two contours that are not the same begin to differ: how far from each other their lines and curves are, where the second one is turned so that the most of them are the same.
fn differing(a: &Contour, b: &Contour) -> String {
    let far = |x: &Vec<Point>, y: &Vec<Point>| match x.len() == y.len() {
        true => x.iter().zip(y).skip(1).fold(0.0, |far: f64, (p, q)| far.max(distance(*p, *q))),
        false => f64::INFINITY,
    };
    let same =
        |k: usize| a.iter().enumerate().take_while(|(i, x)| far(x, &b[(i + k) % b.len()]) < 0.1).count();
    let k = (0..b.len()).max_by_key(|&k| same(k)).unwrap_or(0);
    let i = same(k).min(a.len() - 1);
    format!(
        "a contour of {} parts, and there {}: from the part {i}, {:?}, and there {:?}",
        a.len(),
        b.len(),
        &a[i..a.len().min(i + 2)],
        (i..i + 2).map(|i| &b[(i + k) % b.len()]).collect::<Vec<_>>()
    )
}

/// # Both sides
/// A glyph as each side has it: its advance, and its points or its path.
#[derive(Clone, Debug, Default)]
pub struct Ours {
    advance: Option<f64>,
    pub points: Points,
    path: Vec<Vec<Vec<f64>>>,
}

pub fn number(value: &Value) -> Result<f64> {
    match value.as_array() {
        Some(pair) if pair.len() == 2 => Ok(number(&pair[0])? / number(&pair[1])?),
        _ => value.as_f64().with_context(|| format!("no number: {value}")),
    }
}

pub fn array(value: &Value) -> Result<&Vec<Value>> {
    value.as_array().with_context(|| format!("no list: {value}"))
}

/// Our answer about a glyph. Its path has y downwards, and a point there is two fractions.
pub fn of_ours(glyph: &Value) -> Result<Ours> {
    let mut points = Points::default();
    for p in array(&glyph["points"])? {
        let kind = match p[2].as_str() {
            Some("on") => ON,
            Some("quadratic") => CONIC,
            _ => CUBIC,
        };
        points.points.push(((number(&p[0])?, number(&p[1])?), kind));
    }
    points.ends = array(&glyph["ends"])?
        .iter()
        .map(|end| end.as_u64().map(|end| end as usize).context("no end"))
        .collect::<Result<_>>()?;
    let mut path = Vec::new();
    for contour in array(&glyph["path"])? {
        let mut commands = Vec::new();
        for (k, command) in array(contour)?.iter().enumerate() {
            let all = if k == 0 { vec![command] } else { array(command)?.iter().collect() };
            let mut own = Vec::new();
            for point in all {
                own.extend([number(&point[0])?, -number(&point[1])?]);
            }
            commands.push(own);
        }
        path.push(commands);
    }
    Ok(Ours {
        advance: if glyph["advance"].is_null() { None } else { Some(number(&glyph["advance"])?) },
        points,
        path,
    })
}

/// The path of an engine: for each contour its first point, and the points of each line and curve.
pub fn of_path(glyph: &Value) -> Result<Vec<Vec<Vec<f64>>>> {
    array(&glyph["path"])?
        .iter()
        .map(|contour| {
            array(contour)?.iter().map(|command| array(command)?.iter().map(number).collect()).collect()
        })
        .collect()
}

pub fn of_freetype(glyph: &Value) -> Result<Points> {
    let mut points = Points::default();
    for p in array(&glyph["points"])? {
        points.points.push(((number(&p[0])? / 64.0, number(&p[1])? / 64.0), number(&p[2])? as u8));
    }
    points.ends = array(&glyph["ends"])?
        .iter()
        .map(|end| end.as_u64().map(|end| end as usize).context("no end"))
        .collect::<Result<_>>()?;
    Ok(points)
}

struct Sides {
    ours: Worker,
    freetype: Worker,
    skrifa: Worker,
    harfbuzz: Worker,
}

/// What was seen, by the engine.
#[derive(Default)]
struct Seen {
    counts: BTreeMap<String, usize>,
    /// How many other answers a case of `tests/profiles/` has as well, by its name.
    known: BTreeMap<&'static str, usize>,
    /// The largest distance of a coordinate, and the largest of an advance.
    far: BTreeMap<&'static str, [f64; 2]>,
    different: Vec<String>,
}

impl Seen {
    fn add(&mut self, other: Seen) {
        for (what, count) in other.counts {
            *self.counts.entry(what).or_default() += count;
        }
        for (case, count) in other.known {
            *self.known.entry(case).or_default() += count;
        }
        for (with, [a, b]) in other.far {
            let own = self.far.entry(with).or_default();
            *own = [own[0].max(a), own[1].max(b)];
        }
        self.different.extend(other.different);
    }
}

impl Seen {
    /// What is counted of an answer: whether it is the same, or another one that a case has as well.
    fn key(&mut self, with: &str, known: Option<&'static str>, is_same: bool, same: &str) -> String {
        match known {
            _ if is_same => format!("{with}: {same}"),
            Some(case) => {
                *self.known.entry(case).or_default() += 1;
                format!("{with}: another one, as in {case}")
            }
            None => format!("{with}: NOT {same}"),
        }
    }
}

/// A question: glyphs of a font at a place.
#[derive(Clone, Debug)]
struct Question {
    font: usize,
    first: usize,
    count: usize,
    place: Vec<i64>,
}

impl Sides {
    fn new(options: &Options) -> Result<Sides> {
        Ok(Sides {
            ours: options.ours(),
            freetype: worker(freetype(options.input("freetype")?)?),
            skrifa: worker(skrifa(options.input("skrifa")?)?),
            harfbuzz: worker(harfbuzz(options.input("harfbuzz")?)?),
        })
    }

    /// A font that nobody made, at some places. It stays where it is if something is not the same.
    fn made(&mut self, path: &Path, seed: u64, seen: &mut Seen) -> Result<()> {
        // every other one has charstrings
        let new = if seed % 2 == 0 {
            charstrings::Made { data: made::font(seed), ..charstrings::Made::default() }
        } else {
            charstrings::font(seed)
        };
        std::fs::write(path, &new.data)?;
        let (font, before, mut r) =
            (Font { made: Some(new), ..Font::read(path)? }, seen.different.len(), Random::new(seed));
        for k in 0..4 {
            let place = if k == 0 {
                font.axes.iter().map(|(_, values)| values[1]).collect()
            } else {
                font.place(&mut r)
            };
            self.compare(&font, &Question { font: 0, first: 0, count: font.glyphs, place }, seen)?;
        }
        if seen.different.len() == before {
            std::fs::remove_file(path)?;
        }
        Ok(())
    }

    /// Its lines at a place, for which each engine has a choice of its own among the numbers of a font (`Fonts.Metrics.LineChoice`).
    fn lines(&mut self, font: &Font, place: &[i64], axes: &[Value], seen: &mut Seen) -> Result<()> {
        let file = font.path.to_str().context("a path is not UTF-8")?;
        let places = place.iter().map(i64::to_string).collect::<Vec<_>>().join(",");
        for with in ["HarfBuzz", "FreeType", "skrifa"] {
            let ours: Value = answer(
                self.ours.ask(&json!({ "metrics": "all", "of": file, "axes": axes, "choice": with }))?,
            )?;
            let driver = match with {
                "HarfBuzz" => &mut self.harfbuzz,
                "FreeType" => &mut self.freetype,
                _ => &mut self.skrifa,
            };
            let theirs: Value = answer(driver.ask(&format!("lines|{file}|{places}"))?)?;
            let is_same = are_lines(with, &ours["lines"], &theirs)?;
            let has_long_ranges = font.made.as_ref().is_some_and(|made| made.has_long_ranges);
            let known = (with == "FreeType" && has_long_ranges).then_some(LONG_RANGES);
            let key = seen.key(with, known, is_same, "the same lines");
            *seen.counts.entry(key).or_default() += 1;
            if !is_same && known.is_none() {
                seen.different.push(format!(
                    "{file}: at {place:?}, {with}: lines {}, and there {theirs}",
                    ours["lines"]
                ));
            }
        }
        Ok(())
    }

    fn compare(&mut self, font: &Font, q: &Question, seen: &mut Seen) -> Result<()> {
        let file = font.path.to_str().context("a path is not UTF-8")?;
        let axes: Vec<Value> =
            font.axes.iter().zip(&q.place).map(|((tag, _), value)| json!([tag, value, 65536])).collect();
        if q.first == 0 {
            self.lines(font, &q.place, &axes, seen)?;
        }
        let glyphs: Vec<usize> = (q.first..q.first + q.count).collect();
        // where a font has whole numbers and nothing varies, nobody rounds but for an offset that is scaled, which no font of the corpus has
        let is_plain = !font.is_cff
            && !font.made.is_some()
            && font.axes.iter().zip(&q.place).all(|((_, values), value)| values[1] == *value);
        let mut ours = Vec::new();
        for rounding in
            [None, Some("FreeType"), Some("skrifa")].into_iter().take(if is_plain { 1 } else { 3 })
        {
            // no engine draws a flex as a line, a row of docs/disagreements.md
            let mut request = json!({ "glyphs": glyphs, "of": file, "axes": axes, "size": [font.units, 1], "curved": true });
            if let Some(rounding) = rounding {
                request["rounding"] = rounding.into();
            }
            let all: Value = answer(self.ours.ask(&request)?)?;
            let of = |own: &Value| {
                if own["fault"].is_null() && !own.is_null() { Ok(Some(of_ours(own)?)) } else { Ok(None) }
            };
            let glyphs = (0..q.count).map(|k| of(&all["glyphs"][k])).collect::<Result<Vec<_>>>()?;
            ours.push((all["place"].clone(), glyphs));
        }
        let list = |all: Vec<String>| all.join(",");
        let places = [
            list(q.place.iter().map(i64::to_string).collect()),
            list(array(&ours[0].0)?.iter().map(Value::to_string).collect()),
        ];
        let line = format!("outlines|{file}|{}|{}|{}|{}", q.first, q.count, places[0], places[1]);
        let theirs: [Value; 3] = [
            answer(self.harfbuzz.ask(&line)?)?,
            answer(self.freetype.ask(&line)?)?,
            answer(self.skrifa.ask(&line)?)?,
        ];
        for (e, (with, answer)) in ["HarfBuzz", "FreeType", "skrifa"].into_iter().zip(&theirs).enumerate() {
            let (place, mine) = &ours[if is_plain { 0 } else { e }];
            let is = |known: fn(&charstrings::Made) -> bool| font.made.as_ref().is_some_and(known);
            let steps = steps(place, &answer["place"])?;
            let known = match with {
                // FreeType does not open the font then
                "FreeType" if is(|made| made.has_long_ranges) => Some(LONG_RANGES),
                // it has single precision, and a map that nobody made can be steep
                "HarfBuzz" if steps == 1 || (2..=100).contains(&steps) && font.made.is_some() => Some(SINGLE),
                _ => None,
            };
            let key = seen.key(with, known, steps == 0, "the same place");
            *seen.counts.entry(key).or_default() += 1;
            if steps != 0 && known.is_none() {
                seen.different.push(format!(
                    "{file}: at {:?}, {with}: the place {place}, and there {}",
                    q.place, answer["place"]
                ));
            }
            for (k, glyph) in glyphs.iter().enumerate() {
                let verdict = verdict(with, font, mine[k].as_ref(), &answer["glyphs"][k])?;
                let known = match with {
                    "HarfBuzz" if is(|made| made.counts) => Some(COUNTS),
                    "HarfBuzz" if is(|made| made.can_turn) => Some(SLANTS),
                    "FreeType" if is(|made| made.has_long_ranges) => Some(LONG_RANGES),
                    _ => None,
                };
                let key = seen.key(with, known, verdict.is_ok(), "the same glyph");
                *seen.counts.entry(key).or_default() += 1;
                match verdict {
                    Ok([a, b]) => {
                        let far = seen.far.entry(with).or_default();
                        *far = [far[0].max(a), far[1].max(b)];
                    }
                    Err(why) if known.is_none() => {
                        let why = format!("{file}: glyph {glyph} at {:?}, {with}: {why}", q.place);
                        seen.different.push(why.chars().take(700).collect());
                    }
                    Err(_) => {}
                }
            }
        }
        Ok(())
    }
}

/// Whether the lines of an engine are ours: HarfBuzz has whole numbers of what is not one in an instance, and skrifa numbers of 32 bits. A font that one cannot read is one that the other cannot either.
fn are_lines(with: &str, ours: &Value, theirs: &Value) -> Result<bool> {
    if ours.is_null() || theirs.is_null() {
        return Ok(ours.is_null() == theirs.is_null());
    }
    let most = if with == "HarfBuzz" { 0.501 } else { 0.01 };
    let (ours, theirs) = (array(ours)?, array(theirs)?);
    ensure!(theirs.len() == 3 && ours.len() >= 3, "no lines: {ours:?}, {theirs:?}");
    let pairs = ours.iter().zip(theirs).map(|(a, b)| Ok((number(a)? - number(b)?).abs() <= most));
    Ok(pairs.collect::<Result<Vec<bool>>>()?.into_iter().all(|is| is))
}

/// How many steps of a number of 2.14 two normalized places are away from each other at most. HarfBuzz has none for a font that is where it is without one.
fn steps(ours: &Value, theirs: &Value) -> Result<i64> {
    let (ours, theirs) = (array(ours)?, array(theirs)?);
    let at = |all: &[Value], k: usize| all.get(k).and_then(Value::as_i64).unwrap_or(0);
    Ok((0..ours.len().max(theirs.len())).map(|k| (at(ours, k) - at(theirs, k)).abs()).max().unwrap_or(0))
}

/// How far an engine's glyph is from ours, and its advance; or what is not the same.
fn verdict(with: &str, font: &Font, ours: Option<&Ours>, theirs: &Value) -> Result<Result<[f64; 2], String>> {
    let ours = match (ours, theirs.is_null()) {
        (None, true) => return Ok(Ok([0.0; 2])),
        (None, false) => return Ok(Err("a fault here alone".into())),
        (Some(_), true) => return Ok(Err("no glyph there".into())),
        (Some(ours), false) => ours,
    };
    let most = match with {
        "FreeType" => FREETYPE,
        "skrifa" => SKRIFA,
        _ => HARFBUZZ,
    };
    // rounding grows with the matrices of components in each other, and with the numbers
    let largest =
        ours.points.points.iter().fold(4000.0, |largest: f64, (p, _)| largest.max(p.0.abs()).max(p.1.abs()));
    let most = if font.made.is_some() { most * 8.0 * largest / 4000.0 } else { most };
    // a glyph can be so small by its matrix that two points are in one place only once they are in 64ths, so that one side has a line more
    let is_small = with == "FreeType" && font.made.as_ref().is_some_and(|made| made.has_matrices);
    let far = if with == "FreeType" && !is_small {
        let of = |points: Points| if font.is_cff { points.closed() } else { points };
        let (ours, theirs) = (of(ours.points.clone()), of(of_freetype(theirs)?));
        let kinds = |p: &Points| p.points.iter().map(|p| p.1).collect::<Vec<_>>();
        if ours.ends != theirs.ends || kinds(&ours) != kinds(&theirs) {
            return Ok(Err(format!(
                "{} points with ends {:?}, and there {} with {:?}",
                ours.points.len(),
                ours.ends,
                theirs.points.len(),
                theirs.ends
            )));
        }
        let mut far = (0.0, String::new());
        for (k, (p, q)) in ours.points.iter().zip(&theirs.points).enumerate() {
            let one = distance(p.0, q.0);
            if one > far.0 {
                far = (one, format!("point {k}: {:?}, and there {:?}", p.0, q.0));
            }
        }
        let (far, how) = far;
        if far > most {
            return Ok(Err(how));
        }
        far
    } else {
        let short = if font.made.is_some() { 8.0 * SHORT } else { SHORT };
        let (mut ours, mut theirs) = if is_small {
            (contours(&ours.points.path()), contours(&of_freetype(theirs)?.path()))
        } else {
            (contours(&ours.path), contours(&of_path(theirs)?))
        };
        // skrifa has 16 bits before the point, for as many pixels as the font has units
        if with == "skrifa" && font.is_cff {
            let bits = |x: f64| (x + 32768.0).rem_euclid(65536.0) - 32768.0;
            ours.iter_mut().flatten().flatten().for_each(|p| *p = (bits(p.0), bits(p.1)));
        }
        // a contour that is as good as a point can be one on the other side, which is none
        let is_point = |contour: &Contour| {
            contour.iter().all(|points| points.len() == 2 && distance(points[1], contour[0][0]) < 2.0 * short)
        };
        let walk = |theirs: &[Contour]| {
            let (mut i, mut j, mut far) = (0, 0, 0.0_f64);
            while i < ours.len() || j < theirs.len() {
                let (a, b) = (ours.get(i), theirs.get(j));
                if let Some(one) = a.zip(b).and_then(|(a, b)| apart(a, b, most, short)) {
                    (i, j, far) = (i + 1, j + 1, far.max(one));
                } else if a.is_some_and(is_point) {
                    i += 1;
                } else if b.is_some_and(is_point) {
                    j += 1;
                } else {
                    let counts = format!("{} contours, and {} there", ours.len(), theirs.len());
                    return Err(a.zip(b).map_or(counts, |(a, b)| differing(a, b)));
                }
            }
            Ok(far)
        };
        let mut far = walk(&theirs);
        // HarfBuzz draws the first of two glyphs that `endchar` puts together before the second one, a row of docs/open-points.md
        for _ in 1..if with == "HarfBuzz" && font.made.is_some() && font.is_cff { theirs.len() } else { 0 } {
            if far.is_ok() {
                break;
            }
            theirs.rotate_left(1);
            far = walk(&theirs).or(far);
        }
        match far {
            Ok(far) => far,
            Err(why) => return Ok(Err(why)),
        }
    };
    // every engine has whole units, HarfBuzz none below 0 and from what its floats have, and for the two others we are asked for their numbers
    let advance = match (ours.advance, theirs["advance"].as_f64()) {
        (Some(a), Some(b)) => (if with == "HarfBuzz" { a.max(0.0) } else { a } - b).abs(),
        (None, None) => 0.0,
        other => return Ok(Err(format!("advance {other:?}"))),
    };
    if advance > if with == "HarfBuzz" { 0.5 + 1e-3 } else { 0.0 } {
        return Ok(Err(format!("an advance of {:?}, and there {}", ours.advance, theirs["advance"])));
    }
    Ok(Ok([far, advance]))
}

fn run(options: &Options) -> Result<bool> {
    let engines = ["freetype", "skrifa", "harfbuzz"].map(|name| options.version(name).map(str::to_string));
    let [a, b, c] = engines;
    println!("with FreeType {}, skrifa {} and HarfBuzz {}", a?, b?, c?);
    let mut paths = Vec::new();
    if options.cases.is_empty() {
        fonts_below(options.input("font-corpus")?, &mut paths)?;
    } else {
        paths.clone_from(&options.cases);
    }
    let fonts: Vec<Font> = paths.iter().map(|path| Font::read(path)).collect::<Result<_>>()?;
    ensure!(!fonts.is_empty(), "no font");
    let glyphs: usize = fonts.iter().map(|font| font.glyphs).sum();
    println!(
        "{} fonts with {glyphs} glyphs, {} of them variable",
        fonts.len(),
        fonts.iter().filter(|font| !font.axes.is_empty()).count()
    );
    println!("seed {}, {} seconds", options.seed, options.seconds);
    // every glyph as its font has it, and then the variable fonts at one place after the other
    let mut r = Random::new(options.seed);
    let mut questions = Vec::new();
    let round = |r: &mut Random, questions: &mut Vec<Question>, is_first: bool| {
        let from = questions.len();
        for (k, font) in fonts.iter().enumerate().filter(|(_, font)| is_first || !font.axes.is_empty()) {
            let usual: Vec<i64> = font.axes.iter().map(|(_, values)| values[1]).collect();
            let place = if is_first { usual } else { font.place(r) };
            questions.extend((0..font.glyphs).step_by(LOT).map(|first| Question {
                font: k,
                first,
                count: LOT.min(font.glyphs - first),
                place: place.clone(),
            }));
        }
        (from + 1..questions.len()).rev().for_each(|k| questions.swap(k, from + r.below(k + 1 - from)));
    };
    round(&mut r, &mut questions, true);
    let first = questions.len();
    for _ in 0..if fonts.iter().all(|font| font.axes.is_empty()) { 0 } else { 40 } {
        round(&mut r, &mut questions, false);
    }
    // the engines are compiled once, before anybody asks
    drop(Sides::new(options)?);
    std::fs::create_dir_all(&options.found)
        .with_context(|| format!("creating {}", options.found.display()))?;
    let (next, started) = (AtomicUsize::new(0), Instant::now());
    let (seen, made) = (Mutex::new(Seen::default()), AtomicUsize::new(0));
    let one = || -> Result<()> {
        let (mut sides, mut own) = (Sides::new(options)?, Seen::default());
        while started.elapsed() < Duration::from_secs(options.seconds) {
            // a lot of the corpus, and a font that nobody made
            if let Some(question) = questions.get(next.fetch_add(1, Ordering::Relaxed)) {
                sides.compare(&fonts[question.font], question, &mut own)?;
            }
            if options.cases.is_empty() {
                let seed = options.seed.wrapping_add(made.fetch_add(1, Ordering::Relaxed) as u64);
                sides.made(&options.found.join(format!("{seed}.ttf")), seed, &mut own)?;
            }
        }
        seen.lock().unwrap_or_else(std::sync::PoisonError::into_inner).add(own);
        Ok(())
    };
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..processors::share().div_ceil(2)).map(|_| scope.spawn(one)).collect();
        threads.into_iter().try_for_each(|thread| thread.join().expect("a question does not panic"))
    })?;
    let seen = seen.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    let asked = next.into_inner().min(questions.len());
    std::fs::write(options.found.join("different.txt"), seen.different.join("\n"))?;
    for with in ["FreeType", "skrifa", "HarfBuzz"] {
        let own = seen.different.iter().filter(|why| why.contains(&format!(", {with}: ")));
        own.take(15).for_each(|why| println!("{why}"));
    }
    seen.counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    for (with, [far, advance]) in &seen.far {
        println!("{with}: at most {:.2} 64ths of a unit away, and an advance {advance:.3} units", far * 64.0);
    }
    println!("{asked} lots of glyphs{}", if asked < first { ": not all glyphs of all fonts" } else { "" });
    println!("{} fonts that nobody made", made.into_inner());
    ensure!(asked > 0, "nothing was compared");
    let answers: usize = seen.counts.values().sum();
    let compared = Compared::of(Path::new("."), (answers, seen.different.len()), seen.known)?;
    compared.say()?;
    println!("{answers} glyphs, places and lines: {}", compared.shown());
    Ok(seen.different.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn square(x: f64) -> Vec<Vec<Vec<f64>>> {
        vec![vec![vec![0.0, 0.0], vec![x, 0.0], vec![x, x], vec![0.0, x, 0.0, 50.0], vec![0.0, 0.0]]]
    }

    /// spec 064 FR2, FR3: a path is the same wherever a contour of it begins and whether its last line is there, and another one when a point is away.
    #[test]
    fn wrong_outlines_are_refused() {
        let apart = |a: &Contour, b: &Contour, most: f64| apart(a, b, most, SHORT);
        let ours = contours(&square(100.0));
        let turned = contours(&[vec![
            vec![100.0, 100.0],
            vec![0.0, 100.0, 0.0, 50.0],
            vec![0.0, 0.0],
            vec![100.0, 0.0],
        ]]);
        assert_eq!(apart(&ours[0], &turned[0], 0.1), Some(0.0));
        assert_eq!(
            apart(&ours[0], &contours(&square(100.05))[0], 0.1).map(|far| (far * 100.0).round()),
            Some(5.0)
        );
        assert_eq!(apart(&ours[0], &contours(&square(101.0))[0], 0.1), None);
        // a curve in the place of a line, and a point of its own
        assert_eq!(
            apart(
                &ours[0],
                &contours(&[vec![vec![0.0, 0.0], vec![100.0, 0.0], vec![100.0, 100.0], vec![0.0, 50.0]]])[0],
                0.1
            ),
            None
        );
        // a line that is as good as a point, on either side
        let bent = contours(&[vec![
            vec![0.0, 0.0],
            vec![99.95, 0.0],
            vec![100.0, 0.0],
            vec![100.0, 100.0],
            vec![0.0, 100.0, 0.0, 50.0],
        ]]);
        assert_eq!(apart(&ours[0], &bent[0], 0.01), None);
        assert!(apart(&ours[0], &bent[0], 0.06).is_some() && apart(&bent[0], &ours[0], 0.06).is_some());
        assert!(contours(&[vec![vec![7.0, 7.0], vec![7.0, 7.0]]]).is_empty());
    }

    /// spec 064 FR2: a contour that comes back to its first point has that one alone in FreeType, and one point is no contour.
    #[test]
    fn contours_that_close() {
        let p = |x: f64| ((x, 0.0), ON);
        let all = Points {
            points: vec![p(1.0), p(2.0), p(3.0), p(1.0), p(9.0), p(4.0), ((5.0, 0.0), CUBIC)],
            ends: vec![3, 4, 6],
        };
        assert_eq!(
            all.closed(),
            Points { points: vec![p(1.0), p(2.0), p(3.0), p(4.0), ((5.0, 0.0), CUBIC)], ends: vec![2, 4] }
        );
    }
}
