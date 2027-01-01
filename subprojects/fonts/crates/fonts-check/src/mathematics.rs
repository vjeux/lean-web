//! `MATH` (spec 064 FR18): `cargo xtask differential fonts/mathematics`, glyphs of real fonts that have the table and of fonts whose table nobody wrote, in HarfBuzz (`harfbuzz_driver.cc`), which Chromium,
//! Firefox and WebKit for Linux read it with, and in `lean-web-fonts`: every constant, the corrections of a glyph and its place for an accent, its kerning at heights on both sides of each step, its
//! variants and its parts, with and without the corrections of a size. What a glyph grows to is not asked: HarfBuzz leaves that to its clients, and theorems of `Fonts.Math.Grow` say it here.
//! HarfBuzz has whole numbers: half of an advance and the correction of a size are cut there, and are taken for the same when the whole number is less than one unit away.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, ensure};
use conformance::{Compared, Worker};
use serde_json::{Value, json};

use crate::engines::{Options, Random, answer, harfbuzz, sfnt, u16s, worker};

/// The fonts of the inputs that have the table, but for `MathTestFontPretendToBeCambria.ttf`, for which HarfBuzz has two numbers of its own (`docs/disagreements.md`).
const REAL: &[(&str, &str)] = &[
    ("harfbuzz", "test/subset/data/fonts/STIXTwoMath-Regular.ttf"),
    ("harfbuzz", "test/subset/data/fonts/Caudex-Regular.ttf"),
    ("harfbuzz", "test/api/fonts/MathTestFontEmpty.otf"),
    ("harfbuzz", "test/api/fonts/MathTestFontFull.otf"),
    ("harfbuzz", "test/api/fonts/MathTestFontPartial1.otf"),
    ("harfbuzz", "test/api/fonts/MathTestFontPartial2.otf"),
    ("harfbuzz", "test/api/fonts/MathTestFontPartial3.otf"),
    ("harfbuzz", "test/api/fonts/MathTestFontPartial4.otf"),
    ("harfbuzz", "test/api/fonts/gsub-math-closure.ttf"),
    ("font-corpus", "dejavu/dejavu-fonts-ttf-2.37/ttf/DejaVuMathTeXGyre.ttf"),
    ("font-corpus", "dejavu/dejavu-fonts-ttf-2.37/ttf/DejaVuSans.ttf"),
    ("font-corpus", "dejavu/dejavu-fonts-ttf-2.37/ttf/DejaVuSerif.ttf"),
];

/// How many glyphs a font that is made has.
const GLYPHS: usize = 10;

pub fn main(arguments: &[String]) -> ExitCode {
    match Options::of(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("fonts-check compare mathematics: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Tables behind each other, each with its offset from a place on; an empty one has the offset 0.
fn behind(start: usize, parts: &[Vec<u8>]) -> (Vec<i64>, Vec<u8>) {
    let (mut offsets, mut data) = (Vec::new(), Vec::new());
    for part in parts {
        offsets.push(if part.is_empty() { 0 } else { (start + data.len()) as i64 });
        data.extend(part);
    }
    (offsets, data)
}

fn words(numbers: &[i64]) -> Vec<u8> {
    let mut out = Vec::new();
    u16s(&mut out, numbers);
    out
}

/// Some glyphs, in order.
fn glyphs(r: &mut Random) -> Vec<i64> {
    (0..GLYPHS as i64).filter(|_| r.below(2) == 0).collect()
}

/// A coverage table in one of its two formats.
fn coverage(r: &mut Random, glyphs: &[i64]) -> Vec<u8> {
    if r.below(2) == 0 {
        return words(&[&[1, glyphs.len() as i64], glyphs].concat());
    }
    let mut ranges: Vec<[i64; 3]> = Vec::new();
    for (k, &glyph) in glyphs.iter().enumerate() {
        match ranges.last_mut() {
            Some(last) if last[1] + 1 == glyph => last[1] = glyph,
            _ => ranges.push([glyph, glyph, k as i64]),
        }
    }
    words(&[&[2, ranges.len() as i64], &ranges.concat()[..]].concat())
}

/// A device table for some sizes from 8 to 15 pixels.
fn device(r: &mut Random) -> Vec<u8> {
    let first = 8 + r.below(4) as i64;
    let last = first + r.below(5) as i64;
    let format = 1 + r.below(3);
    let bits = 1 << format;
    let count = ((last - first + 1) as usize * bits).div_ceil(16);
    let mut out = vec![first, last, format as i64];
    out.extend((0..count).map(|_| r.below(0x10000) as i64));
    words(&out)
}

/// A table of words in which some values stand, with their device tables behind it.
struct Table {
    words: Vec<i64>,
    devices: Vec<(usize, Vec<u8>)>,
    parts: Vec<(usize, Vec<u8>)>,
}

impl Table {
    fn new() -> Table {
        Table { words: Vec::new(), devices: Vec::new(), parts: Vec::new() }
    }

    fn value(&mut self, r: &mut Random, value: i64, has_device: bool) {
        self.words.push(value);
        if has_device && r.below(3) == 0 {
            self.devices.push((self.words.len(), device(r)));
        }
        self.words.push(0);
    }

    /// An offset to a table, or 0 for an empty one.
    fn offset(&mut self, part: Vec<u8>) {
        if !part.is_empty() {
            self.parts.push((self.words.len(), part));
        }
        self.words.push(0);
    }

    fn bytes(mut self) -> Vec<u8> {
        let mut data = Vec::new();
        let start = 2 * self.words.len();
        for (at, part) in self.parts.into_iter().chain(self.devices) {
            self.words[at] = (start + data.len()) as i64;
            data.extend(part);
        }
        [words(&self.words), data].concat()
    }
}

/// A list of values for some glyphs. It can say that it has fewer than its coverage has, which the page forbids: the last glyph has no value then. HarfBuzz reads 0 for it, which is what a glyph without an
/// italics correction has, and no place for an accent, so that the list of those is always whole.
fn listed(r: &mut Random, can_lack: bool) -> Vec<u8> {
    let own = glyphs(r);
    let mut t = Table::new();
    t.offset(coverage(r, &own));
    t.words.push((own.len() - usize::from(can_lack && !own.is_empty() && r.below(5) == 0)) as i64);
    for _ in &own {
        let value = r.signed(900);
        t.value(r, value, true);
    }
    t.bytes()
}

fn kern(r: &mut Random) -> Vec<u8> {
    let mut heights: Vec<i64> = (0..r.below(5)).map(|_| r.signed(1000)).collect();
    heights.sort_unstable();
    heights.dedup();
    let mut t = Table::new();
    t.words.push(heights.len() as i64);
    heights.iter().for_each(|&h| t.value(r, h, false));
    for _ in 0..=heights.len() {
        let value = r.signed(200);
        t.value(r, value, true);
    }
    t.bytes()
}

fn kern_info(r: &mut Random) -> Vec<u8> {
    let own = glyphs(r);
    let mut t = Table::new();
    t.offset(coverage(r, &own));
    t.words.push(own.len() as i64);
    for _ in 0..4 * own.len() {
        let part = if r.below(3) == 0 { Vec::new() } else { kern(r) };
        t.offset(part);
    }
    t.bytes()
}

fn construction(r: &mut Random) -> Vec<u8> {
    let mut t = Table::new();
    let assembly = if r.below(3) == 0 {
        Vec::new()
    } else {
        let mut a = Table::new();
        let correction = r.signed(300);
        a.value(r, correction, true);
        let count = r.below(6);
        a.words.push(count as i64);
        for _ in 0..count {
            let numbers = [r.below(GLYPHS), r.below(400), r.below(400), r.below(1500), r.below(2)];
            a.words.extend(numbers.map(|n| n as i64));
        }
        a.bytes()
    };
    t.offset(assembly);
    let count = r.below(5);
    t.words.push(count as i64);
    for _ in 0..count {
        t.words.extend([r.below(GLYPHS) as i64, r.below(4000) as i64]);
    }
    t.bytes()
}

fn variants(r: &mut Random) -> Vec<u8> {
    let (up, along) = (glyphs(r), glyphs(r));
    let mut t = Table::new();
    t.words.push(r.below(300) as i64);
    t.offset(coverage(r, &up));
    t.offset(coverage(r, &along));
    t.words.extend([up.len() as i64, along.len() as i64]);
    for _ in 0..up.len() + along.len() {
        let part = if r.below(5) == 0 { Vec::new() } else { construction(r) };
        t.offset(part);
    }
    t.bytes()
}

/// `MATH` with each of its parts there or not.
fn math(r: &mut Random) -> Vec<u8> {
    let mut constants = Table::new();
    for _ in 0..4 {
        constants.words.push(r.below(3000) as i64);
    }
    for _ in 0..51 {
        let value = r.signed(1500);
        constants.value(r, value, true);
    }
    constants.words.push(r.signed(100));
    let info = {
        let mut t = Table::new();
        for k in 0..4 {
            let is_there = r.below(6) != 0;
            let part = match k {
                _ if !is_there => Vec::new(),
                2 => {
                    let own = glyphs(r);
                    coverage(r, &own)
                }
                3 => kern_info(r),
                _ => listed(r, k == 0),
            };
            t.offset(part);
        }
        t.bytes()
    };
    let parts =
        [constants.bytes(), info, variants(r)].map(|part| if r.below(8) == 0 { Vec::new() } else { part });
    let (offsets, data) = behind(10, &parts);
    [words(&[&[1, 0], &offsets[..]].concat()), data].concat()
}

fn font(seed: u64) -> Vec<u8> {
    let mut r = Random::new(seed);
    let units_per_em = [1000, 2048, 777][r.below(3)];
    let mut advances = Vec::new();
    (0..GLYPHS).for_each(|_| u16s(&mut advances, &[r.below(1500) as i64, 0]));
    let mut head = vec![1, 0, 0, 0, 0, 0, 0x5F0F, 0x3CF5, 0, units_per_em];
    head.extend([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 200, 0, 8, 2, 0, 0]);
    let hhea = [1, 0, 800, -200, 0, 500, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, GLYPHS as i64];
    let maxp = [1, 0, GLYPHS as i64, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0];
    sfnt(&mut [
        ("MATH", math(&mut r)),
        ("head", words(&head)),
        ("hhea", words(&hhea)),
        ("hmtx", advances),
        ("maxp", words(&maxp)),
        ("glyf", vec![0, 0]),
        ("loca", vec![0; 2 * (GLYPHS + 1)]),
    ])
}

/// Whether a fraction of ours is a whole number of HarfBuzz: the same, or one that is cut.
fn is_same(ours: &Value, theirs: &Value, is_cut: bool) -> Option<bool> {
    let pair = ours.as_array()?;
    let (n, d, whole) = (pair.first()?.as_i64()?, pair.get(1)?.as_i64()?, theirs.as_i64()?);
    Some(if is_cut { (n - whole * d).abs() < d } else { n == whole * d })
}

/// The first thing that is not the same, or nothing.
fn difference(ours: &Value, theirs: &Value, ppem: u64) -> Option<String> {
    let own = &ours["mathematics"];
    if own.is_null() || theirs.is_null() {
        return (own != theirs)
            .then(|| format!("{} there, {} in HarfBuzz", !own.is_null(), !theirs.is_null()));
    }
    if let Some(why) = own.get("fault") {
        return Some(why.to_string());
    }
    let zero = json!([0, 1]);
    let same = |what: &str, ours: &Value, theirs: &Value, is_cut: bool| -> Option<String> {
        let ours = if ours.is_null() { &zero } else { ours };
        (is_same(ours, theirs, is_cut) != Some(true)).then(|| format!("{what}: {ours}, HarfBuzz {theirs}"))
    };
    let all = |what: &str, ours: &Value, theirs: &Value| -> Option<String> {
        let theirs = theirs.as_array()?;
        // without the table every value is 0
        if !ours.is_null() && ours.as_array().map(Vec::len) != Some(theirs.len()) {
            return Some(format!("{what}: {ours}, HarfBuzz {theirs:?}"));
        }
        theirs
            .iter()
            .enumerate()
            .find_map(|(k, theirs)| same(&format!("{what} {k}"), &ours[k], theirs, ppem != 0))
    };
    let growing = |what: &str, ours: &Value, theirs: &Value| -> Option<String> {
        let none = json!({ "variants": [], "parts": [], "correction": null });
        let ours = if ours.is_null() { &none } else { ours };
        for list in ["variants", "parts"] {
            if ours[list] != theirs[list] {
                return Some(format!("{what}, {list}: {}, HarfBuzz {}", ours[list], theirs[list]));
            }
        }
        same(&format!("{what}, the correction"), &ours["correction"], &theirs["correction"], ppem != 0)
    };
    let least = if own["least"].is_null() { json!(0) } else { own["least"].clone() };
    all("constant", &own["constants"], &theirs["constants"])
        .or_else(|| same("italics correction", &own["italics"], &theirs["italics"], ppem != 0))
        .or_else(|| same("place for an accent", &own["accent"], &theirs["accent"], true))
        .or_else(|| {
            (own["extended"] != theirs["extended"]).then(|| format!("a shape that grew: {}", own["extended"]))
        })
        .or_else(|| {
            (0..4).find_map(|corner| {
                all(&format!("kerning at corner {corner}"), &own["kerns"][corner], &theirs["kerns"][corner])
            })
        })
        .or_else(|| growing("up", &own["growsUp"], &theirs["up"]))
        .or_else(|| growing("along", &own["growsAlong"], &theirs["along"]))
        .or_else(|| (least != theirs["up"]["least"]).then(|| format!("the least overlap: {least}")))
}

/// Both programs.
struct Sides {
    ours: Worker,
    theirs: Worker,
}

impl Sides {
    fn compare(&mut self, path: &Path, glyph: usize, ppem: u64, heights: &[i64]) -> Result<Option<String>> {
        let file = path.to_str().context("a path is not UTF-8")?;
        let list: Vec<String> = heights.iter().map(i64::to_string).collect();
        let theirs: Value =
            answer(self.theirs.ask(&format!("math|{file}|{ppem}|{glyph}|{}", list.join(",")))?)?;
        let mut request = json!({ "said": "mathematics", "of": file, "glyph": glyph, "heights": heights });
        if ppem != 0 {
            request["ppem"] = json!(ppem);
        }
        let ours: Value = answer(self.ours.ask(&request)?)?;
        Ok(difference(&ours, &theirs, ppem))
    }
}

/// How many glyphs a font has, by its `maxp`.
fn glyph_count(font: &[u8]) -> Option<usize> {
    let number = |at: usize| font.get(at..at + 2).map(|b| usize::from(u16::from_be_bytes([b[0], b[1]])));
    let row = (0..number(4)?).map(|k| 12 + 16 * k).find(|&row| font.get(row..row + 4) == Some(b"maxp"))?;
    number((number(row + 8)? << 16 | number(row + 10)?) + 4)
}

/// Heights around those at which a kerning can change.
fn heights(r: &mut Random) -> Vec<i64> {
    (0..8).map(|_| r.signed(1100)).chain([-32768, 0, 32767]).collect()
}

fn run(options: &Options) -> Result<bool> {
    let mut sides = Sides { ours: options.ours(), theirs: worker(harfbuzz(options.input("harfbuzz")?)?) };
    println!("with HarfBuzz {}", options.version("harfbuzz")?);
    std::fs::create_dir_all(&options.found)
        .with_context(|| format!("creating {}", options.found.display()))?;
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    let mut different = 0;
    let mut ask = |sides: &mut Sides,
                   kind: &'static str,
                   path: &Path,
                   glyph: usize,
                   ppem: u64,
                   heights: &[i64]|
     -> Result<bool> {
        *counts.entry(kind).or_default() += 1;
        let found = sides.compare(path, glyph, ppem, heights)?;
        if let Some(what) = &found {
            different += 1;
            println!("{}: glyph {glyph} at {ppem} pixels: {what}", path.display());
        }
        Ok(found.is_none())
    };
    for path in &options.cases {
        let mut r = Random::new(1);
        for glyph in 0..GLYPHS {
            let heights = heights(&mut r);
            (0..17).try_for_each(|ppem| {
                ask(&mut sides, "glyphs of cases", path, glyph, ppem, &heights).map(drop)
            })?;
        }
    }
    if options.cases.is_empty() {
        println!("seed {}, {} seconds", options.seed, options.seconds);
        let started = Instant::now();
        let real: Vec<(PathBuf, usize)> = REAL
            .iter()
            .map(|(input, file)| {
                let path = options.input(input)?.join(file);
                let font = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
                Ok((path, glyph_count(&font).context("no number of glyphs")?))
            })
            .collect::<Result<_>>()?;
        let mut seed = options.seed;
        while started.elapsed() < Duration::from_secs(options.seconds) {
            let mut r = Random::new(seed);
            for (path, count) in &real {
                let (glyph, ppem) = (r.below(*count), [0, 8 + r.below(12) as u64][r.below(2)]);
                let heights = heights(&mut r);
                ask(&mut sides, "glyphs of real fonts", path, glyph, ppem, &heights)?;
            }
            let path = options.found.join(format!("{seed}.ttf"));
            std::fs::write(&path, font(seed))?;
            let mut alike = true;
            for glyph in 0..GLYPHS {
                let heights = heights(&mut r);
                for ppem in [0, 8 + r.below(9) as u64] {
                    alike &=
                        ask(&mut sides, "glyphs of fonts that nobody made", &path, glyph, ppem, &heights)?;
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
    let compared = Compared::of(Path::new("."), (asked, different), [])?;
    compared.say()?;
    println!("{asked} glyphs: {}", compared.shown());
    Ok(different == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR18: every part of an answer that is another one is found, and a whole number is taken for a fraction only where HarfBuzz cuts it.
    #[test]
    fn wrong_mathematics_are_refused() {
        let theirs = json!({ "constants": [70, 55], "italics": 30, "accent": 178, "extended": true, "kerns": [[1, 2], [0, 0], [0, 0], [0, 0]],
            "up": { "variants": [[1, 900]], "parts": [[2, 0, 100, 500, 1]], "correction": 7, "least": 20 }, "along": { "variants": [], "parts": [], "correction": 0, "least": 20 } });
        let none = json!([[0, 1], [0, 1]]);
        let ours = json!({ "mathematics": { "constants": [[70, 1], [55, 1]], "italics": [30, 1], "accent": [357, 2], "extended": true, "kerns": [[[1, 1], [2, 1]], none, none, none],
            "growsUp": { "variants": [[1, 900]], "parts": [[2, 0, 100, 500, 1]], "correction": [7, 1] }, "growsAlong": null, "least": 20 } });
        assert_eq!(difference(&ours, &theirs, 0), None);
        for (at, wrong) in [
            ("/constants/1", json!(56)),
            ("/constants", json!([70, 55, 1])),
            ("/italics", json!(31)),
            ("/accent", json!(177)),
            ("/extended", json!(false)),
            ("/kerns/0/1", json!(3)),
            ("/kerns/3/0", json!(1)),
            ("/up/variants/0/1", json!(901)),
            ("/up/parts", json!([])),
            ("/up/correction", json!(8)),
            ("/up/least", json!(21)),
            ("/along/variants", json!([[1, 1]])),
        ] {
            let mut theirs = theirs.clone();
            *theirs.pointer_mut(at).unwrap() = wrong;
            assert!(difference(&ours, &theirs, 0).is_some(), "{at}");
        }
        assert!(difference(&json!({ "mathematics": null }), &theirs, 0).is_some());
        assert!(difference(&ours, &Value::Null, 0).is_some());
        assert!(difference(&json!({ "mathematics": { "fault": "why" } }), &theirs, 0).is_some());
        // a correction for a size is cut in HarfBuzz
        let mut cut = ours.clone();
        cut["mathematics"]["italics"] = json!([94, 3]);
        assert!(difference(&cut, &theirs, 0).is_some() && difference(&cut, &theirs, 12).is_some());
        cut["mathematics"]["italics"] = json!([91, 3]);
        assert!(difference(&cut, &theirs, 0).is_some() && difference(&cut, &theirs, 12).is_none());
    }

    /// spec 064 FR18: a font is the same for a seed.
    #[test]
    fn fonts_of_seeds() {
        assert_eq!(font(3), font(3));
        assert_ne!(font(3), font(4));
        assert_eq!(glyph_count(&font(3)), Some(GLYPHS));
    }
}
