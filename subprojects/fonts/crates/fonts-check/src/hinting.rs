//! Glyphs that instructions fitted to the grid (spec 064 FR4): `cargo xtask differential fonts/hinting`, the glyphs of all fonts of `font-corpus` with the outlines of TrueType, at any size and place on the
//! axes, in FreeType, skrifa and `lean-web-fonts`: each point in 64ths of a pixel, and the advance. For each of these fonts there is one that nobody made, with random programs, and one of the corpus in whose
//! programs somebody changed some bytes.
//!
//! FreeType runs the programs of a font in two ways, as its version 35, which knows no ClearType, and as 40. skrifa has the second one, which is what Chromium draws with. Both have several ways to draw
//! ([`MODES`]), which a program can ask for. Some questions have every instruction done a second time, as the pages say and not as the engine does it; what is not the same then has a line in the list of
//! disagreements ([`KNOWN`]).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, ensure};
use conformance::{Compared, Outcome, Worker};
use serde_json::{Value, json};

use crate::engines::{Options, Random, answer, freetype, skrifa, worker};
use crate::made::instructed;
use crate::outlines::{Font, fonts_below};
use crate::programs::mutate;

/// How many glyphs are asked for at once.
const LOT: usize = 32;

/// A way to draw: its name, whether it is FreeType's or skrifa's, how the driver is asked for it, and how we are: with the version that `GETINFO` answers, and what else it says.
type Mode = (&'static str, bool, &'static str, u32, &'static [&'static str]);

/// The ways to draw of both: for FreeType the version of its interpreter and the number of its target.
const MODES: &[Mode] = &[
    ("FreeType 35, black and white", true, "35|2", 35, &[]),
    ("FreeType 35, grays", true, "35|0", 35, &["gray"]),
    ("FreeType 40, black and white", true, "40|2", 40, &[]),
    ("FreeType 40, grays", true, "40|0", 40, &["stripes", "gray-stripes"]),
    ("FreeType 40, light grays", true, "40|1", 40, &["stripes", "gray-stripes"]),
    ("FreeType 40, stripes", true, "40|3", 40, &["stripes"]),
    ("FreeType 40, lying stripes", true, "40|4", 40, &["stripes", "vertical"]),
    ("skrifa, black and white", false, "mono", 40, &[]),
    ("skrifa, grays", false, "normal+symmetric", 40, &["stripes", "gray-stripes", "symmetric"]),
    ("skrifa, light grays", false, "light+symmetric", 40, &["stripes", "gray-stripes", "symmetric"]),
    ("skrifa, stripes", false, "lcd+symmetric", 40, &["stripes", "symmetric"]),
    ("skrifa, lying stripes", false, "vertical+symmetric", 40, &["stripes", "vertical", "symmetric"]),
    ("skrifa, grays without smoothing up and down", false, "normal", 40, &["stripes", "gray-stripes"]),
    (
        "skrifa, grays with linear advances",
        false,
        "normal+symmetric+linear",
        40,
        &["stripes", "gray-stripes", "symmetric", "linear"],
    ),
];

/// What engines do otherwise than the pages, for each part of a machine behind an instruction (`Fonts.TrueType.Engine.differences`): the instructions that show it, or all of them, and the case about it that
/// `docs/disagreements.md` has, or words of the row about it there, where that has no case, or in `docs/open-points.md`.
const KNOWN: &[(&str, &[&str], &str)] = &[
    ("goes on", &[], "`opentype/a-point-that-is-not-there`"),
    ("goes on", &["GETVARIATION", "127", "146"], "`opentype/the-place-on-an-axis`"),
    ("goes on", &["DEBUG", "NROUND"], "`opentype/a-number-that-is-not-rounded`"),
    ("goes on", &["IUP"], "`opentype/an-interpolation-with-another-zone`"),
    ("goes on", &["SROUND", "S45ROUND"], "the third number for the period of `SROUND`"),
    ("stops", &["PUSHB", "PUSHW", "NPUSHB", "NPUSHW"], "half more of the stack than `maxp` says"),
    (
        "stops",
        &["DUP", "DEPTH", "GPV", "GFV", "MPPEM", "MPS", "GETVARIATION", "CINDEX"],
        "half more of the stack than `maxp` says",
    ),
    ("stops", &["CALL", "LOOPCALL", "FDEF", "IDEF", "IF", "ELSE"], "32 functions inside of each other"),
    ("stops", &["JMPR", "JROT", "JROF"], "`opentype/a-jump-to-itself-with-nothing-left`"),
    ("stops", &["DEBUG", "SDS"], "`opentype/a-debug-call`"),
    ("stops", &["MINDEX"], "`opentype/a-far-element-of-the-stack`"),
    (
        "stops",
        &["ALIGNPTS", "ISECT", "SHP", "SHPIX", "FLIPPT", "FLIPRGON", "FLIPRGOFF"],
        "`opentype/a-point-that-a-shift-does-not-find`",
    ),
    (
        "points",
        &["MD", "MDRP", "IP", "IUP", "MDAP", "MIAP", "MIRP", "MSIRP", "ALIGNRP", "SCFS"],
        "`opentype/a-distance-in-units-of-the-font`",
    ),
    (
        "points",
        &["SHC", "SHP", "SHPIX", "DELTAP1", "DELTAP2", "DELTAP3"],
        "`opentype/a-move-near-a-right-angle`",
    ),
    ("points", &["SHZ"], "`opentype/a-zone-that-is-shifted`"),
    ("points", &["ALIGNPTS"], "`opentype/the-middle-between-two-points`"),
    ("points", &["ISECT"], "`opentype/lines-that-are-nearly-parallel`"),
    (
        "touched points",
        &["ALIGNPTS", "ALIGNRP", "IP", "MDAP", "MDRP", "MIAP", "MIRP", "MSIRP", "SCFS"],
        "`opentype/a-move-near-a-right-angle`",
    ),
    (
        "touched points",
        &["SHPIX", "DELTAP1", "DELTAP2", "DELTAP3"],
        "`opentype/a-shift-beside-the-twilight-zone`",
    ),
    ("touched points", &["SHZ"], "whether points are touched, and whether the phantom points go along"),
    ("points on the curve", &["FLIPPT", "FLIPRGON", "FLIPRGOFF"], "`opentype/a-flip-in-the-twilight-zone`"),
    (
        "zone 0",
        &["ALIGNPTS", "ALIGNRP", "IP", "ISECT", "MDAP", "MDRP", "SHP", "SHC", "SHZ"],
        "`opentype/a-distance-beyond-32-bits`",
    ),
    ("zone 0", &["DELTAP1", "DELTAP2", "DELTAP3", "SHPIX"], "`opentype/a-shift-beside-the-twilight-zone`"),
    ("zone 0", &["MIAP", "MIRP", "MSIRP", "SCFS"], "at the control value along the freedom vector"),
    (
        "origins in zone 0",
        &["MIAP", "MIRP", "MSIRP", "SCFS"],
        "at the control value along the freedom vector",
    ),
    ("stack", &["GC", "MD", "MPPEM", "RCVT"], "`opentype/a-distance-in-units-of-the-font`"),
    ("stack", &["ROUND", "ODD", "EVEN"], "`opentype/a-font-that-knows-stripes`"),
    ("stack", &["GETINFO"], "tells about turned and stretched glyphs"),
    ("stack", &["MPS"], "`opentype/the-size-in-points`"),
    ("stack", &["CINDEX", "MINDEX"], "`opentype/an-element-of-the-stack-that-is-not-there`"),
    (
        "stack",
        &[
            "MUL", "DIV", "ADD", "SUB", "ABS", "NEG", "MAX", "MIN", "FLOOR", "CEILING", "NROUND", "DUP",
            "SWAP", "ROLL", "RS",
        ],
        "`opentype/a-distance-beyond-32-bits`",
    ),
    ("control values", &["DELTAC1", "DELTAC2", "DELTAC3"], "`opentype/a-distance-in-units-of-the-font`"),
    ("control values", &["WCVTF", "WCVTP"], "`opentype/a-distance-in-units-of-the-font`"),
    ("vectors", &["SPVTL", "SFVTL", "SDPVTL"], "`opentype/a-vector-a-step-beside`"),
    ("vectors", &["SPVFS", "SFVFS"], "leave the vector that is there"),
    ("other variables", &["INSTCTRL"], "counts for the parts of a composite glyph that come behind it"),
    ("other variables", &["SROUND", "S45ROUND"], "`opentype/a-grid-of-45-degrees`"),
    ("other variables", &["SCANCTRL", "SCANTYPE"], "the last one that holds, in the order 8 to 13"),
    (
        "other variables",
        &["SDB", "SLOOP", "SRP0", "SRP1", "SRP2"],
        "`opentype/a-number-of-a-point-beyond-16-bits`",
    ),
    ("storage", &["CALL", "LOOPCALL"], "`opentype/a-function-for-strokes`"),
    ("next instruction", &["CALL", "LOOPCALL"], "`opentype/a-function-for-strokes`"),
    ("next instruction", &["JMPR", "JROT", "JROF"], "`opentype/a-jump-to-before-the-program`"),
];

/// Whether there is a row about what an instruction has otherwise. Its name has its flags behind it, and is a number where a font has defined the instruction, which is a call then.
fn is_known(instruction: &str, part: &str) -> bool {
    let name = instruction.split(' ').next().unwrap_or_default();
    let name = if name.parse::<u8>().is_ok() && part != "goes on" { "CALL" } else { name };
    KNOWN.iter().any(|(own, names, _)| *own == part && (names.is_empty() || names.contains(&name)))
}

pub fn main(arguments: &[String]) -> ExitCode {
    match Options::of(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("fonts-check compare hinting: {why:#}");
            ExitCode::from(2)
        }
    }
}

struct Sides {
    ours: Worker,
    freetype: Worker,
    skrifa: Worker,
}

/// What was seen, for each mode.
#[derive(Default)]
struct Seen {
    counts: BTreeMap<String, usize>,
    /// How many glyphs both sides have answered about.
    glyphs: usize,
    different: Vec<String>,
    /// How many instructions were held against those of the pages, and what these have otherwise, by the engine, the instruction and the part of the machine: the largest distance, how often, and where first.
    steps: usize,
    notes: BTreeMap<[String; 3], (i64, i64, String)>,
}

/// A question: glyphs of a font at a size, in 64ths of a pixel for an em across and up, and a place, in a mode.
#[derive(Clone, Debug)]
struct Question {
    first: usize,
    count: usize,
    size: [usize; 2],
    mode: usize,
    place: Vec<i64>,
    /// Whether each instruction is held against that of the pages.
    is_beside: bool,
}

fn whole(value: &Value) -> i64 {
    value.as_i64().unwrap_or(i64::MIN)
}

/// The contours of points as both engines walk along them, in 64ths: a place, and then a place for each line and two for each curve. One that begins beside the curve begins at its last point, or halfway to
/// it, and a middle is cut to a 64th.
pub fn path_of(points: &[Value], ends: &[Value]) -> Vec<Vec<Vec<i64>>> {
    let mut all = Vec::new();
    let mut first = 0;
    // a sum has 32 bits
    let half = |a: i64, b: i64| i64::from((a as i32).wrapping_add(b as i32) / 2);
    let middle = |a: [i64; 3], b: [i64; 3]| [half(a[0], b[0]), half(a[1], b[1]), 1];
    for end in ends {
        let Some(own) = points.get(first..=whole(end).max(0) as usize) else { break };
        first = whole(end).max(0) as usize + 1;
        let mut own: Vec<[i64; 3]> = own.iter().map(|p| [0, 1, 2].map(|k| whole(&p[k]))).collect();
        let Some((&start, &last)) = own.first().zip(own.last()) else { continue };
        let start = if start[2] == 1 {
            own.remove(0)
        } else if last[2] == 1 {
            own.pop();
            last
        } else {
            middle(last, start)
        };
        let mut contour = vec![vec![start[0], start[1]]];
        let mut control: Option<[i64; 3]> = None;
        for p in own {
            match (control, p[2] == 1) {
                (None, true) => contour.push(vec![p[0], p[1]]),
                (None, false) => control = Some(p),
                (Some(c), true) => {
                    contour.push(vec![c[0], c[1], p[0], p[1]]);
                    control = None;
                }
                (Some(c), false) => {
                    let m = middle(c, p);
                    contour.push(vec![c[0], c[1], m[0], m[1]]);
                    control = Some(p);
                }
            }
        }
        if let Some(c) = control {
            contour.push(vec![c[0], c[1], start[0], start[1]]);
        }
        all.push(contour);
    }
    all
}

/// The first thing that is not the same: how many points and contours there are, a point, or the advance.
fn difference(ours: &Value, theirs: &Value) -> Option<String> {
    match (ours["fault"].as_str(), theirs.is_null()) {
        (Some(_), true) => return None,
        (Some(why), false) => return Some(format!("a fault here alone: {why}")),
        (None, true) => return Some("no glyph there".into()),
        (None, false) => {}
    }
    // skrifa gives numbers with 24 bits, and so does a path of ours for it
    let is_path = theirs["path"].is_array();
    let advance = ours["advance"][0].as_f64().map(|x| if is_path { f64::from(x as f32) } else { x });
    let none = Vec::new();
    let a = ours["points"].as_array().unwrap_or(&none);
    let (theirs_advance, how) = if let Some(path) = theirs["path"].as_array() {
        let list = |value: &Value| value.as_array().cloned().unwrap_or_default();
        let their: Vec<Vec<Vec<f64>>> = path
            .iter()
            .map(|contour| {
                list(contour)
                    .iter()
                    .map(|part| list(part).iter().map(|x| x.as_f64().unwrap_or(f64::NAN) * 64.0).collect())
                    .collect()
            })
            .collect();
        let own: Vec<Vec<Vec<f64>>> = path_of(a, &list(&ours["ends"]))
            .iter()
            .map(|contour| {
                contour.iter().map(|part| part.iter().map(|&x| f64::from(x as f32)).collect()).collect()
            })
            .collect();
        let different =
            own.iter().flatten().zip(their.iter().flatten()).enumerate().find(|(_, (a, b))| a != b);
        let how = match different {
            _ if own.len() != their.len() => {
                Some(format!("{} contours, and {} there", own.len(), their.len()))
            }
            Some((k, (a, b))) => Some(format!("part {k}: {a:?}, and there {b:?}")),
            None => (own != their).then(|| "another number of parts".to_string()),
        };
        (theirs["advance"].as_f64().map(|x| x * 64.0), how)
    } else {
        let b = theirs["points"].as_array().unwrap_or(&none);
        let how = if a.len() != b.len() || ours["ends"] != theirs["ends"] {
            Some(format!("{} points, and {} there", a.len(), b.len()))
        } else {
            (0..a.len()).find(|&k| a[k] != b[k]).map(|k| {
                let all = a.iter().zip(b).filter(|(a, b)| a != b).count();
                let far = a
                    .iter()
                    .zip(b)
                    .flat_map(|(a, b)| (0..2).map(|i| (whole(&a[i]) - whole(&b[i])).abs()))
                    .max();
                format!(
                    "{all} of {} points, at most {} away: point {k}: {}, and there {}",
                    a.len(),
                    far.unwrap_or(0),
                    a[k],
                    b[k]
                )
            })
        };
        (theirs["advance"].as_f64(), how)
    };
    how.or_else(|| {
        (advance != theirs_advance)
            .then(|| format!("an advance of {advance:?}, and there {theirs_advance:?}"))
    })
}

impl Sides {
    fn new(options: &Options) -> Result<Sides> {
        Ok(Sides {
            ours: options.ours(),
            freetype: worker(freetype(options.input("freetype")?)?),
            skrifa: worker(skrifa(options.input("skrifa")?)?),
        })
    }

    fn compare(&mut self, font: &Font, q: &Question, seen: &mut Seen) -> Result<()> {
        let file = font.path.to_str().context("a path is not UTF-8")?;
        let (name, is_freetype, mode, version, how) = MODES[q.mode];
        let axes: Vec<Value> =
            font.axes.iter().zip(&q.place).map(|((tag, _), value)| json!([tag, value, 65536])).collect();
        let mut request = json!({
            "fit": [q.first, q.first + q.count - 1], "of": file, "size": q.size, "axes": axes, "version": version, "how": how,
            "rounding": if is_freetype { "FreeType" } else { "skrifa" }
        });
        if q.is_beside {
            request["beside"] = json!(true);
        }
        let ours: Value = match self.ours.ask(&request)? {
            // a program can go round a million times for each glyph
            Outcome::OutOfTime => {
                *seen.counts.entry(format!("{name}: no answer in time")).or_default() += q.count;
                return Ok(());
            }
            outcome => answer(outcome)?,
        };
        seen.steps += ours["steps"].as_u64().unwrap_or(0) as usize;
        for note in ours["notes"].as_array().into_iter().flatten() {
            let of = |k: usize| note[k].as_str().unwrap_or_default().to_string();
            let engine = name.split(' ').next().unwrap_or_default().trim_end_matches(',').to_string();
            let own = seen.notes.entry([engine, of(0), of(1)]).or_default();
            if own.0 < whole(&note[2]) || own.2.is_empty() {
                own.2 = format!(
                    "{name}: {file}: glyphs from {} at {:?}/64 pixels, {:?}",
                    q.first, q.size, q.place
                );
            }
            *own = (own.0.max(whole(&note[2])), own.1 + whole(&note[3]), std::mem::take(&mut own.2));
        }
        let list = |all: Vec<String>| all.join(",");
        let place = ours["place"]
            .as_array()
            .map(|all| list(all.iter().map(Value::to_string).collect()))
            .unwrap_or_default();
        let places = list(q.place.iter().map(i64::to_string).collect());
        let theirs: Value = if is_freetype {
            answer(self.freetype.ask(&format!(
                "hinted|{file}|{}|{}|{}|{}|{mode}|{places}|{place}",
                q.first, q.count, q.size[0], q.size[1]
            ))?)?
        } else {
            answer(
                self.skrifa
                    .ask(&format!("hinted|{file}|{}|{}|{}|{mode}|{place}", q.first, q.count, q.size[0]))?,
            )?
        };
        for k in 0..q.count {
            let how = difference(
                if ours["fault"].is_null() { &ours["glyphs"][k] } else { &ours },
                &theirs["glyphs"][k],
            );
            let key = match how {
                None => "alike",
                Some(why) => {
                    let what = format!(
                        "{name}: {file}: glyph {} at {:?}/64 pixels, {:?}: {why}",
                        q.first + k,
                        q.size,
                        q.place
                    );
                    seen.different.push(what.chars().take(500).collect());
                    "DIFFERENT"
                }
            };
            *seen.counts.entry(format!("{name}: {key}")).or_default() += 1;
        }
        seen.glyphs += q.count;
        Ok(())
    }
}

/// A font that nobody made, or one whose programs somebody changed, in a file that goes away with it unless something is different.
struct Written {
    font: Font,
    is_kept: bool,
}

impl Written {
    fn new(found: &Path, seed: u64, data: &[u8]) -> Result<Written> {
        let path = found.join(format!("{seed}.ttf"));
        std::fs::write(&path, data)?;
        Ok(Written { font: Font::read(&path)?, is_kept: false })
    }
}

impl Drop for Written {
    fn drop(&mut self) {
        if !self.is_kept {
            let _ = std::fs::remove_file(&self.font.path);
        }
    }
}

fn run(options: &Options) -> Result<bool> {
    println!("with FreeType {} and skrifa {}", options.version("freetype")?, options.version("skrifa")?);
    let mut paths: Vec<PathBuf> = Vec::new();
    if options.cases.is_empty() {
        fonts_below(options.input("font-corpus")?, &mut paths)?;
    } else {
        paths.clone_from(&options.cases);
    }
    let mut fonts: Vec<Font> = paths.iter().map(|path| Font::read(path)).collect::<Result<_>>()?;
    fonts.retain(|font| !font.is_cff);
    ensure!(!fonts.is_empty(), "no font");
    println!("{} fonts with {} glyphs", fonts.len(), fonts.iter().map(|font| font.glyphs).sum::<usize>());
    println!("seed {}, {} seconds", options.seed, options.seconds);
    drop(Sides::new(options)?);
    std::fs::create_dir_all(&options.found)
        .with_context(|| format!("creating {}", options.found.display()))?;
    let (next, started, seen) = (AtomicUsize::new(0), Instant::now(), Mutex::new(Seen::default()));
    let (found, is_case) = (options.found.as_path(), !options.cases.is_empty());
    let one = || -> Result<()> {
        let (mut sides, mut own) = (Sides::new(options)?, Seen::default());
        while started.elapsed() < Duration::from_secs(options.seconds) {
            let k = next.fetch_add(1, Ordering::Relaxed);
            let mut r = Random::new(options.seed.wrapping_add(k as u64));
            // for each font of the corpus one that nobody made, and one of the corpus with other programs
            let seed = options.seed.wrapping_add(k as u64);
            let whose = if is_case { 0 } else { k % 3 };
            let own_font = &fonts[r.below(fonts.len())];
            let first = LOT * r.below(own_font.glyphs.div_ceil(LOT));
            let made = match whose {
                1 => Some(Written::new(found, seed, &instructed(seed))?),
                2 if std::fs::metadata(&own_font.path)?.len() < 1_000_000 => {
                    let mut data = std::fs::read(&own_font.path)?;
                    mutate(&mut r, &mut data, first..own_font.glyphs.min(first + LOT));
                    Some(Written::new(found, seed, &data)?)
                }
                _ => None,
            };
            let font = made.as_ref().map_or(own_font, |made| &made.font);
            let usual = font.axes.iter().map(|(_, values)| values[1]).collect();
            let place = if r.below(2) == 0 { usual } else { font.place(&mut r) };
            let first = if whose == 1 { 0 } else { first };
            let mode = r.below(MODES.len());
            let size = 64 * [8 + r.below(25), 8 + r.below(25), 8 + r.below(120)][r.below(3)];
            let size = if r.below(20) == 0 {
                [64 + r.below(500), 64 * (100 + r.below(3000))][r.below(2)]
            } else {
                size
            };
            // one in four has a fraction, and one in eight pixels that are not square, which skrifa does not have
            let size = match r.below(8) {
                0 | 1 => [size + r.below(64); 2],
                2 if MODES[mode].1 => [size, size + 64 * r.below(20)],
                3 if MODES[mode].1 => [size + r.below(1000), size + r.below(1000)],
                _ => [size; 2],
            };
            let is_beside = r.below(16) == 0;
            let question =
                Question { first, count: LOT.min(font.glyphs - first), size, mode, place, is_beside };
            let before = own.different.len();
            sides.compare(font, &question, &mut own)?;
            if let Some(mut made) = made {
                let what = ["", "fonts that nobody made", "fonts with other programs"][whose];
                *own.counts.entry(what.to_string()).or_default() += 1;
                made.is_kept = own.different.len() > before;
            }
        }
        let mut seen = seen.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        own.counts.into_iter().for_each(|(what, count)| *seen.counts.entry(what).or_default() += count);
        seen.different.extend(own.different);
        seen.glyphs += own.glyphs;
        seen.steps += own.steps;
        for (what, (most, count, example)) in own.notes {
            let all = seen.notes.entry(what).or_default();
            if all.0 < most || all.2.is_empty() {
                all.2 = example;
            }
            *all = (all.0.max(most), all.1 + count, std::mem::take(&mut all.2));
        }
        Ok(())
    };
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..processors::share().div_ceil(2)).map(|_| scope.spawn(one)).collect();
        threads.into_iter().try_for_each(|thread| thread.join().expect("a question does not panic"))
    })?;
    let mut seen = seen.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    seen.different.sort();
    std::fs::write(options.found.join("different.txt"), seen.different.join("\n"))?;
    let step = seen.different.len().div_ceil(40).max(1);
    seen.different.iter().step_by(step).for_each(|why| println!("{why}"));
    seen.counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    println!("{:>9}  instructions beside those of the pages", seen.steps);
    let (mut without, mut kinds) = (0, BTreeMap::<String, BTreeMap<&str, i64>>::new());
    for ([engine, instruction, part], (most, count, example)) in &seen.notes {
        if is_known(instruction, part) {
            let name = instruction.split(' ').next().unwrap_or_default();
            *kinds.entry(format!("{engine}, {part}")).or_default().entry(name).or_default() += count;
        } else {
            without += usize::try_from(*count)?;
            println!("{count:>9}  without a row: {engine}, {instruction}: {part}, at most {most}: {example}");
        }
    }
    for (kind, all) in &kinds {
        let all: Vec<String> = all.iter().map(|(name, count)| format!("{name} {count}")).collect();
        println!("  {kind}: {}", all.join(", "));
    }
    // an instruction that an engine does otherwise than the pages, and that no row has, is as much a difference as a glyph
    let (glyphs, differ) = (seen.glyphs, seen.different.len() + without);
    ensure!(glyphs > 0, "nothing was compared");
    let compared = Compared::of(Path::new("."), (glyphs, differ), [])?;
    compared.say()?;
    println!("{glyphs} glyphs: {}", compared.shown());
    Ok(differ == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR4: what engines do otherwise than the pages with an instruction has its row.
    #[test]
    fn what_engines_do_otherwise_has_a_row() {
        let pages = ["../../../../docs/disagreements.md", "../../../../docs/open-points.md"];
        let own = Path::new(env!("CARGO_MANIFEST_DIR"));
        let all: String = pages
            .iter()
            .map(|page| std::fs::read_to_string(own.join(page)).expect("the page is there"))
            .collect();
        for (part, names, words) in KNOWN {
            assert_eq!(all.matches(words).count(), 1, "{part} of {names:?}: {words}");
        }
        assert!(is_known("MIRP 13", "points") && !is_known("MIRP 13", "stack") && is_known("ADD", "goes on"));
    }

    /// spec 064 FR4: a glyph is the same when each point, its kind, the contours and the advance are, and a fault is as good as no glyph.
    #[test]
    fn wrong_glyphs_are_refused() {
        let of = |x: i64, kind: i64, advance: i64| json!({"points": [[0, 0, 1], [x, 64, kind]], "ends": [1], "advance": [advance, 0]});
        let their = |x: i64, kind: i64, advance: i64| json!({"points": [[0, 0, 1], [x, 64, kind]], "ends": [1], "advance": advance});
        assert_eq!(difference(&of(64, 1, 128), &their(64, 1, 128)), None);
        for other in [their(65, 1, 128), their(64, 0, 128), their(64, 1, 64), Value::Null] {
            assert!(difference(&of(64, 1, 128), &other).is_some(), "{other}");
        }
        let path = |x: f64, advance: f64| json!({"path": [[[0.0, 0.0], [x, 1.0]]], "advance": advance});
        assert_eq!(difference(&of(64, 1, 128), &path(1.0, 2.0)), None);
        for other in [path(1.015625, 2.0), path(1.0, 1.0)] {
            assert!(difference(&of(64, 1, 128), &other).is_some(), "{other}");
        }
        // a number of skrifa has 24 bits: 2^30 + 1 is 2^30 there, and 2^30 + 128 is itself
        let far = (1_i64 << 30) as f64 / 64.0;
        assert_eq!(difference(&of((1 << 30) + 1, 1, (1 << 30) + 1), &path(far, far)), None);
        assert!(difference(&of(1 << 30, 1, (1 << 30) + 128), &path(far, far)).is_some());
        assert_eq!(difference(&json!({"fault": "a program"}), &Value::Null), None);
        assert!(difference(&json!({"fault": "a program"}), &their(64, 1, 128)).is_some());
    }

    /// spec 064 FR4: a path has a middle between two points beside the curve, and begins at a point on it.
    #[test]
    fn paths_of_points() {
        let points = |all: &[[i64; 3]]| all.iter().map(|p| json!(p)).collect::<Vec<Value>>();
        let path = path_of(&points(&[[0, 0, 0], [10, 0, 0], [10, 10, 1]]), &[json!(2)]);
        assert_eq!(path, [vec![vec![10, 10], vec![0, 0, 5, 0], vec![10, 0, 10, 10]]]);
        let path = path_of(&points(&[[0, 0, 1], [7, 0, 1]]), &[json!(1)]);
        assert_eq!(path, [vec![vec![0, 0], vec![7, 0]]]);
    }
}
