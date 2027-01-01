//! Embedded bitmaps (spec 064 FR21, FR5): `cargo xtask differential fonts/bitmaps`, fonts that nobody made, with every format of an index and of an image of `EBLC` and `EBDT`, or of
//! `CBLC` and `CBDT`, drawn by FreeType (`freetype_driver.c`, compiled with its pinned sources), by skrifa (`skrifa_driver.rs`, compiled with its pinned crates), which Chromium takes them
//! with, and by `lean-web-fonts`. A font has nothing that a row of `docs/disagreements.md` is about, so that each of them has to give what the text says; where they do something else that such
//! a row names, that is counted as the row, and not as a difference. A font that shows a difference is kept in `--found`, and `--case` runs such fonts again.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{DefaultHasher, Hasher as _};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Limits, Outcome, Program, Worker};
use serde::Deserialize;
use serde_json::{Value, json};

const FREETYPE_DRIVER: &str = include_str!("freetype_driver.c");
const SKRIFA_DRIVER: &str = include_str!("skrifa_driver.rs");

/// The modules of FreeType that the driver needs: TrueType's, and the tables of an sfnt with the names of glyphs.
const MODULES: &str = "FT_USE_MODULE( FT_Driver_ClassRec, tt_driver_class )\nFT_USE_MODULE( FT_Module_Class, sfnt_module_class )\nFT_USE_MODULE( FT_Module_Class, psnames_module_class )\n";

/// Its files in C, of which each includes the others of its module.
const FREETYPE_SOURCES: &[&str] = &[
    "src/base/ftbase.c",
    "src/base/ftinit.c",
    "src/base/ftsystem.c",
    "src/base/ftdebug.c",
    "src/base/ftbitmap.c",
    "src/base/ftglyph.c",
    "src/base/ftmm.c",
    "src/sfnt/sfnt.c",
    "src/truetype/truetype.c",
    "src/psnames/psnames.c",
    "src/gzip/ftgzip.c",
];

/// How many glyphs a font has.
const GLYPHS: usize = 12;

pub fn main(arguments: &[String]) -> ExitCode {
    match options(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("fonts-check compare bitmaps: {why:#}");
            ExitCode::from(2)
        }
    }
}

struct Options {
    runner: PathBuf,
    freetype: PathBuf,
    skrifa: PathBuf,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
}

fn options(arguments: &[String]) -> Result<Options> {
    let mut paths: HashMap<String, PathBuf> = HashMap::new();
    let (mut seed, mut seconds, mut cases) = (0, 60, Vec::new());
    let mut all = arguments.iter();
    while let Some(argument) = all.next() {
        let value = all.next().with_context(|| format!("{argument} needs a value"))?;
        let number = || value.parse::<u64>().with_context(|| format!("{argument} is a number"));
        match argument.as_str() {
            "--input" => {
                let (name, directory) = value.split_once('=').context("--input is <name>=<directory>")?;
                paths.insert(name.to_string(), directory.into());
            }
            "--runner" | "--found" => drop(paths.insert(argument.clone(), value.into())),
            "--seed" => seed = number()?,
            "--seconds" => seconds = number()?,
            "--case" => cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    let mut path = |name: &str| paths.remove(name).with_context(|| format!("no {name}"));
    Ok(Options {
        runner: path("--runner")?,
        found: path("--found")?,
        freetype: path("freetype")?,
        skrifa: path("skrifa")?,
        seed,
        seconds,
        cases,
    })
}

/// A directory beside this program for something that is compiled once, by what it is made of.
fn beside(what: &str, made_of: &impl std::hash::Hash) -> Result<PathBuf> {
    let mut key = DefaultHasher::new();
    made_of.hash(&mut key);
    let here = std::env::current_exe().context("where this program is")?;
    Ok(here.parent().context("a program is in a directory")?.join(format!("{what}-{:016x}", key.finish())))
}

fn ran(command: &mut Command) -> Result<()> {
    let output = command.output().with_context(|| format!("starting {command:?}"))?;
    ensure!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    Ok(())
}

/// FreeType with its driver, compiled once beside this program, each file on a processor of its own.
fn freetype(source: &Path) -> Result<Program> {
    let source = source.canonicalize().with_context(|| format!("no sources in {}", source.display()))?;
    let compiler = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let directory = beside("freetype", &(&compiler, &source, FREETYPE_DRIVER, MODULES, FREETYPE_SOURCES))?;
    let program = directory.join("driver");
    if !program.is_file() {
        eprintln!("compiling FreeType in {}", directory.display());
        let own = directory.with_extension(std::process::id().to_string());
        std::fs::create_dir_all(&own).with_context(|| format!("creating {}", own.display()))?;
        std::fs::write(own.join("driver.c"), FREETYPE_DRIVER)?;
        std::fs::write(own.join("modules.h"), MODULES)?;
        let mut files: Vec<PathBuf> = FREETYPE_SOURCES.iter().map(|file| source.join(file)).collect();
        files.push(own.join("driver.c"));
        let next = AtomicUsize::new(0);
        let object = |i: usize| own.join(format!("{i}.o"));
        let one = || -> Result<()> {
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(file) = files.get(i) else { return Ok(()) };
                let mut command = Command::new(&compiler);
                command.args([
                    "-O2",
                    "-w",
                    "-c",
                    "-DFT2_BUILD_LIBRARY",
                    "-DFT_CONFIG_MODULES_H=\"modules.h\"",
                ]);
                command
                    .arg(format!("-I{}", source.join("include").display()))
                    .arg(format!("-I{}", own.display()));
                ran(command.arg(file).arg("-o").arg(object(i)))?;
            }
        };
        std::thread::scope(|scope| {
            let threads: Vec<_> = (0..processors::share()).map(|_| scope.spawn(one)).collect();
            threads.into_iter().try_for_each(|thread| thread.join().expect("compiling does not panic"))
        })?;
        let linked = own.join("driver");
        ran(Command::new(&compiler).args((0..files.len()).map(object)).args(["-lm", "-o"]).arg(&linked))?;
        std::fs::create_dir_all(&directory)?;
        std::fs::rename(&linked, &program).with_context(|| format!("creating {}", program.display()))?;
        std::fs::remove_dir_all(&own).with_context(|| format!("removing {}", own.display()))?;
    }
    Ok(Program { path: program, args: Vec::new() })
}

/// skrifa with its driver, compiled once beside this program from the crates of its input, each in a directory of its name with what its archive has, so that nothing is fetched.
fn skrifa(source: &Path) -> Result<Program> {
    let source = source.canonicalize().with_context(|| format!("no crates in {}", source.display()))?;
    let (mut own, mut others) = (String::new(), String::new());
    let mut archives: Vec<PathBuf> =
        std::fs::read_dir(&source)?.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
    archives.sort();
    for archive in archives {
        let name =
            archive.file_name().and_then(|name| name.to_str()).context("a name is not UTF-8")?.to_string();
        let mut inside: Vec<PathBuf> =
            std::fs::read_dir(&archive)?.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
        inside.retain(|path| path.is_dir());
        let [path] = &inside[..] else { bail!("{} has not one crate", archive.display()) };
        let path = format!("{:?}", path.to_str().context("a path is not UTF-8")?);
        if name == "skrifa" {
            own += &format!("skrifa = {{ path = {path} }}\n");
        }
        others += &format!("{name} = {{ path = {path} }}\n");
    }
    ensure!(!own.is_empty(), "{} has no skrifa", source.display());
    let manifest = format!(
        "[package]\nname = \"driver\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[workspace]\n\n[dependencies]\n{own}\n[patch.crates-io]\n{others}"
    );
    let directory = beside("skrifa", &(&manifest, SKRIFA_DRIVER))?;
    let program = directory.join("driver");
    if !program.is_file() {
        eprintln!("compiling skrifa in {}", directory.display());
        let own = directory.with_extension(std::process::id().to_string());
        std::fs::create_dir_all(own.join("src")).with_context(|| format!("creating {}", own.display()))?;
        std::fs::write(own.join("Cargo.toml"), &manifest)?;
        std::fs::write(own.join("src/main.rs"), SKRIFA_DRIVER)?;
        let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
        let mut command = Command::new(cargo);
        command.args(["build", "--release", "--offline", "--quiet"]).current_dir(&own);
        ran(command.env("CARGO_TARGET_DIR", own.join("target")).env("RUSTFLAGS", "--cap-lints allow"))?;
        std::fs::create_dir_all(&directory)?;
        std::fs::rename(own.join("target/release/driver"), &program)
            .with_context(|| format!("creating {}", program.display()))?;
        std::fs::remove_dir_all(&own).with_context(|| format!("removing {}", own.display()))?;
    }
    Ok(Program { path: program, args: Vec::new() })
}

/// Numbers by xorshift, the same for a seed everywhere.
struct Random(u64);

impl Random {
    fn new(seed: u64) -> Random {
        let mut random = Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        for _ in 0..8 {
            random.below(2);
        }
        random
    }

    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }

    fn signed(&mut self, n: i64) -> i64 {
        self.below(2 * n as usize + 1) as i64 - n
    }
}

fn u16s(out: &mut Vec<u8>, numbers: &[i64]) {
    numbers.iter().for_each(|n| out.extend(((n & 0xFFFF) as u16).to_be_bytes()));
}

fn u32s(out: &mut Vec<u8>, numbers: &[i64]) {
    numbers.iter().for_each(|n| out.extend(((n & 0xFFFF_FFFF) as u32).to_be_bytes()));
}

/// The file of an sfnt with these tables, in the order of their tags.
fn sfnt(tables: &mut [(&str, Vec<u8>)]) -> Vec<u8> {
    tables.sort_by(|a, b| a.0.cmp(b.0));
    let mut out = Vec::new();
    u32s(&mut out, &[0x10000]);
    u16s(&mut out, &[tables.len() as i64, 0, 0, 0]);
    let (start, mut data) = (12 + 16 * tables.len(), Vec::new());
    for (tag, bytes) in tables.iter() {
        out.extend(tag.as_bytes());
        u32s(&mut out, &[0, (start + data.len()) as i64, bytes.len() as i64]);
        data.extend(bytes);
        data.resize(data.len().div_ceil(4) * 4, 0);
    }
    out.extend(data);
    out
}

/// A strike as the font has it: its size, its bits for a pixel, and the glyphs whose images are made of others.
#[derive(Clone, Debug)]
struct Strike {
    ppem: u64,
    composites: BTreeSet<usize>,
    /// Those of the formats 2, 5 and 7, whose rows do not begin with a new byte.
    packed: BTreeSet<usize>,
}

/// A font, and its strikes.
struct Made {
    bytes: Vec<u8>,
    strikes: Vec<Strike>,
}

/// A font with `EBLC` and `EBDT`, or `CBLC` and `CBDT` with 32 bits for a pixel: one strike or two, each with ranges of glyphs in each of the five formats of an index, and images of every
/// format that has no PNG. Nothing in it is what a row of `docs/disagreements.md` is about: small metrics are for text across and no advance is 0; the components of an image lie inside of it
/// and apart from each other, are images whose rows begin with a new byte, and are moved across only where a pixel is a bit; no image of the formats 2 and 7 has the length that FreeType takes
/// for rows that begin with a new byte; an index of the format 4 ends with 0xFFFF, which is no glyph; and there is no `EBSC`.
fn font(seed: u64, color: bool) -> Made {
    let mut random = Random::new(seed);
    loop {
        if let Some(made) = attempt(&mut random, color) {
            return made;
        }
    }
}

/// A font, or nothing where a component would have to be an image that is none of these.
fn attempt(r: &mut Random, color: bool) -> Option<Made> {
    let major = if color { 0x30000 } else { 0x20000 };
    let count = 1 + r.below(2);
    let mut data = Vec::new();
    u32s(&mut data, &[major]);
    let (mut heads, mut lists, mut strikes) = (Vec::new(), Vec::<Vec<u8>>::new(), Vec::new());
    for s in 0..count {
        let ppem = (8 + 5 * s + r.below(3)) as i64;
        let depth: usize = if color { 32 } else { [1, 1, 2, 4, 8][r.below(5)] };
        // images that can be components: each glyph with its width and height
        let mut leaves: Vec<(usize, usize, usize)> = Vec::new();
        let mut strike = Strike { ppem: ppem as u64, composites: BTreeSet::new(), packed: BTreeSet::new() };
        let mut ranges = Vec::new();
        let mut g = r.below(2);
        while g < GLYPHS {
            let last = (g + r.below(5)).min(GLYPHS - 1);
            ranges.push((g, last));
            g = last + 1 + r.below(2);
        }
        let (mut records, mut subtables) = (Vec::new(), Vec::<Vec<u8>>::new());
        for &(first, last) in &ranges {
            let index = 1 + r.below(5);
            let image = if index == 2 || index == 5 {
                5
            } else {
                let k = [1, 2, 6, 7, 8, 9][r.below(6)];
                if k > 7 && leaves.is_empty() { 1 } else { k }
            };
            let (cw, ch) = (1 + r.below(9), 1 + r.below(9));
            let ids: Vec<usize> = (first..=last).filter(|_| index < 4 || r.below(4) != 0).collect();
            let bits = |r: &mut Random, w: usize, h: usize, rows: bool| -> Vec<u8> {
                let n = if rows { (w * depth).div_ceil(8) * h } else { (w * depth * h).div_ceil(8) };
                (0..n).map(|_| r.below(256) as u8).collect()
            };
            let big = |r: &mut Random, w: usize, h: usize| -> Vec<u8> {
                let mut v = vec![h as u8, w as u8];
                (0..2)
                    .for_each(|_| v.extend([r.signed(9) as u8, r.signed(9) as u8, (1 + r.below(13)) as u8]));
                v
            };
            let common = big(r, cw, ch);
            let size = bits(r, cw, ch, false).len();
            let start = data.len();
            let mut offsets = Vec::new();
            for &glyph in &ids {
                offsets.push(data.len() - start);
                let (mut w, mut h) = (1 + r.below(9), 1 + r.below(9));
                while (image == 2 || image == 7)
                    && (w * h).div_ceil(8) < h * w.div_ceil(8)
                    && h * w.div_ceil(8) == (w * h * depth).div_ceil(8)
                {
                    (w, h) = (1 + r.below(9), 1 + r.below(9));
                }
                let advance = (1 + r.below(13)) as u8;
                let mut parts = Vec::new();
                if image > 7 {
                    for _ in 0..1 + r.below(3) {
                        let (c, pw, ph) = leaves[r.below(leaves.len())];
                        let dx = if depth == 1 { r.below(5) } else { 0 };
                        let _ = r.below(5);
                        // each under the one before it
                        let dy = if parts.is_empty() { 0 } else { h };
                        parts.push((c, dx, dy));
                        if parts.len() == 1 {
                            (w, h) = (pw + dx, ph);
                        } else {
                            (w, h) = (w.max(pw + dx), h + ph);
                        }
                    }
                    if w > 200 || h > 200 {
                        return None;
                    }
                    strike.composites.insert(glyph);
                }
                if [2, 5, 7].contains(&image) {
                    strike.packed.insert(glyph);
                }
                if (image == 1 || image == 6) && w < 10 && h < 10 {
                    leaves.push((glyph, w, h));
                }
                match image {
                    5 => data.extend(bits(r, cw, ch, false)),
                    1 | 2 => {
                        data.extend([h as u8, w as u8, r.signed(9) as u8, r.signed(9) as u8, advance]);
                        data.extend(bits(r, w, h, image == 1));
                    }
                    6 | 7 => {
                        data.extend(big(r, w, h));
                        data.extend(bits(r, w, h, image == 6));
                    }
                    _ => {
                        if image == 8 {
                            data.extend([h as u8, w as u8, r.signed(9) as u8, r.signed(9) as u8, advance, 0]);
                        } else {
                            data.extend(big(r, w, h));
                        }
                        u16s(&mut data, &[parts.len() as i64]);
                        for (c, dx, dy) in &parts {
                            u16s(&mut data, &[*c as i64]);
                            data.extend([*dx as u8, *dy as u8]);
                        }
                    }
                }
            }
            offsets.push(data.len() - start);
            let mut table = Vec::new();
            u16s(&mut table, &[index as i64, image as i64]);
            u32s(&mut table, &[start as i64]);
            let offsets: Vec<i64> = offsets.iter().map(|&o| o as i64).collect();
            match index {
                1 => u32s(&mut table, &offsets),
                2 => {
                    u32s(&mut table, &[size as i64]);
                    table.extend(&common);
                }
                3 => u16s(&mut table, &offsets),
                4 => {
                    u32s(&mut table, &[ids.len() as i64]);
                    for (k, offset) in offsets.iter().enumerate() {
                        u16s(&mut table, &[ids.get(k).map_or(0xFFFF, |&id| id as i64), *offset]);
                    }
                }
                _ => {
                    u32s(&mut table, &[size as i64]);
                    table.extend(&common);
                    u32s(&mut table, &[ids.len() as i64]);
                    u16s(&mut table, &ids.iter().map(|&id| id as i64).collect::<Vec<_>>());
                }
            }
            table.resize(table.len().div_ceil(4) * 4, 0);
            subtables.push(table);
            records.push((first, last));
        }
        let mut list = Vec::new();
        let mut at = 8 * records.len();
        for (k, (first, last)) in records.iter().enumerate() {
            u16s(&mut list, &[*first as i64, *last as i64]);
            u32s(&mut list, &[at as i64]);
            at += subtables[k].len();
        }
        subtables.iter().for_each(|table| list.extend(table));
        heads.push((list.len(), records.len(), records[0].0, records[records.len() - 1].1, ppem, depth));
        lists.push(list);
        strikes.push(strike);
    }
    let line = [9u8, (-3i8) as u8, 12, 1, 0, 0, 0, 0, 9, (-3i8) as u8, 0, 0];
    let mut location = Vec::new();
    u32s(&mut location, &[major, count as i64]);
    let mut at = 8 + 48 * count;
    for (k, &(size, records, first, last, ppem, depth)) in heads.iter().enumerate() {
        u32s(&mut location, &[at as i64, size as i64, records as i64, 0]);
        location.extend(line);
        location.extend(line);
        u16s(&mut location, &[first as i64, last as i64]);
        location.extend([ppem as u8, ppem as u8, depth as u8, 1]);
        at += lists[k].len();
    }
    lists.iter().for_each(|list| location.extend(list));
    let mut tables = vec![
        (if color { "CBLC" } else { "EBLC" }, location),
        (if color { "CBDT" } else { "EBDT" }, data),
        ("glyf", vec![0, 0]),
        ("loca", vec![0; 2 * (GLYPHS + 1)]),
    ];
    let mut cmap = Vec::new();
    u16s(&mut cmap, &[0, 1, 3, 10]);
    u32s(&mut cmap, &[12]);
    u16s(&mut cmap, &[12, 0]);
    u32s(&mut cmap, &[28, 0, 1, 0x61, 0x61 + GLYPHS as i64 - 1, 0]);
    let mut head = Vec::new();
    u16s(
        &mut head,
        &[1, 0, 0, 0, 0, 0, 0x5F0F, 0x3CF5, 0, 1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 200, 0, 8, 2, 0, 0],
    );
    let mut metrics = Vec::new();
    u16s(&mut metrics, &[1, 0, 800, -200, 0, 500, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]);
    let mut advances = Vec::new();
    u16s(&mut advances, &[500]);
    (0..GLYPHS).for_each(|_| u16s(&mut advances, &[0]));
    let mut maxp = Vec::new();
    u16s(&mut maxp, &[1, 0, GLYPHS as i64, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]);
    tables.extend([
        ("cmap", cmap),
        ("head", head),
        ("hhea", metrics.clone()),
        ("vhea", metrics),
        ("hmtx", advances.clone()),
        ("vmtx", advances),
        ("maxp", maxp),
    ]);
    Some(Made { bytes: sfnt(&mut tables), strikes })
}

/// What FreeType has for a glyph.
#[derive(Clone, Debug, Deserialize, PartialEq)]
struct FreeType {
    size: [u64; 2],
    across: [i64; 3],
    down: [i64; 3],
    pixels: Vec<u64>,
}

/// What skrifa has for a glyph.
#[derive(Clone, Debug, Deserialize, PartialEq)]
struct Skrifa {
    strike: f64,
    size: [u64; 2],
    place: [f64; 3],
    pixels: Vec<i64>,
}

/// What this library has for a glyph in one direction: the size of its strike, that of its image, its place if the metrics have one for that direction, and its pixels; or why it has none.
#[derive(Clone, Debug, PartialEq)]
enum Ours {
    None,
    Fault(String),
    Image { strike: u64, size: [u64; 2], place: Option<[i64; 3]>, pixels: Vec<u64> },
}

impl Ours {
    fn of(answer: &Value, color: bool) -> Result<Ours> {
        let own = &answer[if color { "colors" } else { "bitmap" }];
        if own.is_null() {
            return Ok(Ours::None);
        }
        if let Some(why) = own.get("fault") {
            return Ok(Ours::Fault(why.to_string()));
        }
        let numbers = |key: &str| -> Result<Vec<u64>> {
            own[key]
                .as_array()
                .with_context(|| format!("no {key}"))?
                .iter()
                .map(|n| n.as_u64().context("a number"))
                .collect()
        };
        let size = numbers("size")?;
        let place = match (own["bearing"].as_array(), own["advance"].as_i64()) {
            (Some(bearing), Some(advance)) => {
                let at = |k: usize| bearing.get(k).and_then(Value::as_i64).context("a bearing");
                Some([at(0)?, at(1)?, advance])
            }
            _ => None,
        };
        Ok(Ours::Image {
            strike: numbers("ppem")?[1],
            size: [size[0], size[1]],
            place,
            pixels: numbers("pixels")?,
        })
    }
}

/// What a glyph of a strike is to the comparison: of what kinds its image is.
struct Glyph<'a> {
    /// The strike whose size is asked for.
    strike: &'a Strike,
    /// All strikes of the font.
    strikes: &'a [Strike],
    glyph: usize,
    color: bool,
}

impl Glyph<'_> {
    /// Why skrifa cannot read the image that the strike of a size has for the glyph, if it cannot.
    fn unread(&self, ppem: u64) -> Option<&'static str> {
        let strike = self.strikes.iter().find(|strike| strike.ppem == ppem)?;
        if strike.composites.contains(&self.glyph) {
            Some("skrifa: no images made of others")
        } else if self.color && strike.packed.contains(&self.glyph) {
            Some("skrifa: CBDT of rows that do not begin with a new byte")
        } else {
            None
        }
    }
}

/// How FreeType's answer is different from ours, or nothing where they are alike, or a row of `docs/disagreements.md` that says so.
fn with_freetype(g: &Glyph, ours: &Ours, theirs: &Option<FreeType>, down: bool) -> Verdict {
    // an image without pixels, where the strike has none, is a glyph of white space that FreeType makes in a font that it takes to be without outlines
    let theirs = &theirs.clone().filter(|image| image.size != [0, 0]);
    match (ours, theirs) {
        (Ours::None, None) => Verdict::Alike,
        (Ours::Image { strike, .. }, None) if g.color && *strike != g.strike.ppem => {
            Verdict::Known("CBDT from the strike that fits best")
        }
        (Ours::Image { strike, size, place, pixels }, Some(theirs)) => {
            let their_place = if down { theirs.down } else { theirs.across };
            if *strike != g.strike.ppem {
                Verdict::Differs(format!("another strike: {strike}"))
            } else if *size != theirs.size {
                Verdict::Differs(format!("size {size:?}, FreeType {:?}", theirs.size))
            } else if place.is_some_and(|place| place != their_place) {
                Verdict::Differs(format!("place {place:?}, FreeType {their_place:?}"))
            } else if *pixels != theirs.pixels {
                Verdict::Differs("other pixels".into())
            } else {
                Verdict::Alike
            }
        }
        (ours, theirs) => Verdict::Differs(format!(
            "{ours:?}, FreeType {}",
            if theirs.is_some() { "an image" } else { "none" }
        )),
    }
}

/// The same for skrifa, for text across: it takes the strike that fits best, also of plain bitmaps, and has no images made of others, nor such of 32 bits whose rows do not begin with a new byte.
fn with_skrifa(g: &Glyph, ours: &Ours, theirs: &Option<Skrifa>) -> Verdict {
    // for an image that skrifa cannot read it has none, or one of another strike that it can read
    if let Ours::Image { strike, .. } = ours
        && let Some(why) = g.unread(*strike)
        && theirs.as_ref().is_none_or(|theirs| theirs.strike as u64 != *strike)
    {
        return Verdict::Known(why);
    }
    match (ours, theirs) {
        (Ours::None, None) => Verdict::Alike,
        (Ours::None, Some(theirs)) if !g.color && theirs.strike as u64 != g.strike.ppem => {
            Verdict::Known("skrifa: EBLC of another size")
        }
        (Ours::Image { strike, size, place, pixels }, Some(theirs)) => {
            let their_place = [theirs.place[0] as i64, theirs.place[1] as i64, theirs.place[2] as i64];
            let their_pixels: Vec<u64> = theirs.pixels.iter().map(|&p| p as u64).collect();
            if *strike != theirs.strike as u64 {
                Verdict::Differs(format!("strike {strike}, skrifa {}", theirs.strike))
            } else if *size != theirs.size {
                Verdict::Differs(format!("size {size:?}, skrifa {:?}", theirs.size))
            } else if place.is_some_and(|place| place != their_place) {
                Verdict::Differs(format!("place {place:?}, skrifa {their_place:?}"))
            } else if *pixels != their_pixels {
                Verdict::Differs("other pixels".into())
            } else {
                Verdict::Alike
            }
        }
        (ours, theirs) => Verdict::Differs(format!(
            "{ours:?}, skrifa {}",
            if theirs.is_some() { "an image" } else { "none" }
        )),
    }
}

#[derive(Clone, Debug, PartialEq)]
enum Verdict {
    Alike,
    /// What a row of `docs/disagreements.md` says.
    Known(&'static str),
    Differs(String),
}

fn answer<A>(outcome: Outcome<A>) -> Result<A> {
    match outcome {
        Outcome::Answer(answer) => Ok(answer),
        Outcome::OutOfTime => bail!("no answer in time"),
        Outcome::OutOfMemory(size) => bail!("no answer: {size} MB of memory"),
        Outcome::Broken(why) => bail!("no answer: {why}"),
    }
}

/// The three programs.
struct Sides {
    ours: Worker,
    freetype: Worker,
    skrifa: Worker,
}

impl Sides {
    /// Each question about a font, with how it ended for each of the other two.
    fn compare(&mut self, path: &Path, strikes: &[Strike], color: bool) -> Result<Vec<(String, Verdict)>> {
        let mut all = Vec::new();
        let file = path.to_str().context("a path is not UTF-8")?;
        for strike in strikes {
            let line = format!("{file}|{}|{GLYPHS}|{}", strike.ppem, u8::from(color));
            let theirs: Vec<Option<FreeType>> = answer(self.freetype.ask(&line)?)?;
            let others: Vec<Option<Skrifa>> = answer(self.skrifa.ask(&line)?)?;
            ensure!(theirs.len() == GLYPHS && others.len() == GLYPHS, "not an answer for each glyph");
            for glyph in 0..GLYPHS {
                let g = Glyph { strike, strikes, glyph, color };
                for down in [false, true] {
                    let request = json!({ "said": "all", "of": file, "size": strike.ppem, "glyph": glyph, "down": down });
                    let own = Ours::of(&answer(self.ours.ask(&request)?)?, color)?;
                    let side = if down { "down" } else { "across" };
                    all.push((format!("FreeType, {side}"), with_freetype(&g, &own, &theirs[glyph], down)));
                    if !down {
                        all.push(("skrifa".to_string(), with_skrifa(&g, &own, &others[glyph])));
                    }
                }
            }
        }
        Ok(all)
    }
}

fn run(options: &Options) -> Result<bool> {
    let limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 4096 };
    let mut sides = Sides {
        ours: Worker::new(Program { path: options.runner.clone(), args: Vec::new() }, limits),
        freetype: Worker::new(freetype(&options.freetype)?, limits),
        skrifa: Worker::new(skrifa(&options.skrifa)?, limits),
    };
    let version = |path: &Path| path.file_name().and_then(|name| name.to_str()).unwrap_or("?").to_string();
    println!("with FreeType {} and skrifa {}", version(&options.freetype), version(&options.skrifa));
    std::fs::create_dir_all(&options.found)
        .with_context(|| format!("creating {}", options.found.display()))?;
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut is_good = true;
    let mut count = |sides: &mut Sides, path: &Path, strikes: &[Strike], color: bool| -> Result<bool> {
        let mut alike = true;
        for (with, verdict) in sides.compare(path, strikes, color)? {
            let key = match &verdict {
                Verdict::Alike => format!("{with}: alike"),
                Verdict::Known(row) => format!("{with}: a row of docs/disagreements.md: {row}"),
                Verdict::Differs(how) => {
                    alike = false;
                    println!("{}: {with}: {how}", path.display());
                    format!("{with}: DIFFERENT")
                }
            };
            *counts.entry(key).or_default() += 1;
        }
        Ok(alike)
    };
    if !options.cases.is_empty() {
        for path in &options.cases {
            let name = path.file_stem().and_then(|name| name.to_str()).context("a name of a case")?;
            let (seed, kind) = name.split_once('-').context("a case is <seed>-<plain|color>")?;
            let color = kind == "color";
            is_good &= count(&mut sides, path, &font(seed.parse()?, color).strikes, color)?;
        }
    } else {
        println!("seed {}, {} seconds", options.seed, options.seconds);
        let started = Instant::now();
        let mut seed = options.seed;
        while started.elapsed() < Duration::from_secs(options.seconds) {
            for color in [false, true] {
                let made = font(seed, color);
                let path =
                    options.found.join(format!("{seed}-{}.ttf", if color { "color" } else { "plain" }));
                std::fs::write(&path, &made.bytes)?;
                let alike = count(&mut sides, &path, &made.strikes, color)?;
                is_good &= alike;
                if alike {
                    std::fs::remove_file(&path)?;
                }
            }
            seed += 1;
        }
    }
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let questions: usize = counts.values().sum();
    ensure!(questions > 0, "nothing was compared");
    println!("{questions} questions");
    Ok(is_good)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn image(strike: u64, place: Option<[i64; 3]>, pixels: &[u64]) -> Ours {
        Ours::Image { strike, size: [2, 1], place, pixels: pixels.to_vec() }
    }

    fn freetype(across: [i64; 3], pixels: &[u64]) -> Option<FreeType> {
        Some(FreeType { size: [2, 1], across, down: [0, 0, 0], pixels: pixels.to_vec() })
    }

    /// spec 064 FR21: every way in which an answer of FreeType or skrifa can be other than ours is found, and only what a row of docs/disagreements.md names is taken for that row.
    #[test]
    fn wrong_bitmaps_are_refused() {
        // glyph 3 is made of others in the strike of 10, and the rows of glyph 4 are one behind the other in that of 12
        let strikes = [
            Strike { ppem: 10, composites: [3].into(), packed: [4].into() },
            Strike { ppem: 12, composites: [].into(), packed: [5].into() },
        ];
        let of = |glyph: usize, color: bool| Glyph { strike: &strikes[0], strikes: &strikes, glyph, color };
        let (plain, color) = (of(1, false), of(1, true));
        let ours = image(10, Some([1, 2, 3]), &[0, 1]);
        assert_eq!(with_freetype(&plain, &ours, &freetype([1, 2, 3], &[0, 1]), false), Verdict::Alike);
        for wrong in [
            freetype([1, 2, 4], &[0, 1]),
            freetype([1, 2, 3], &[1, 1]),
            None,
            Some(FreeType { size: [1, 2], across: [1, 2, 3], down: [0; 3], pixels: vec![0, 1] }),
        ] {
            assert!(matches!(with_freetype(&plain, &ours, &wrong, false), Verdict::Differs(_)), "{wrong:?}");
        }
        assert!(matches!(
            with_freetype(&plain, &Ours::None, &freetype([1, 2, 3], &[0, 1]), false),
            Verdict::Differs(_)
        ));
        assert!(matches!(with_freetype(&plain, &Ours::Fault("a".into()), &None, false), Verdict::Differs(_)));
        // where the metrics have no place for the direction, the place is not compared; a picture from another strike is known only for colors
        assert_eq!(
            with_freetype(&plain, &image(10, None, &[0, 1]), &freetype([0, 0, 0], &[0, 1]), true),
            Verdict::Alike
        );
        assert!(matches!(with_freetype(&color, &image(12, None, &[0, 1]), &None, false), Verdict::Known(_)));
        assert!(matches!(
            with_freetype(&plain, &image(12, None, &[0, 1]), &None, false),
            Verdict::Differs(_)
        ));
        let empty = Some(FreeType { size: [0, 0], across: [0, 0, 4], down: [0, 0, 4], pixels: vec![] });
        assert_eq!(with_freetype(&color, &Ours::None, &empty, false), Verdict::Alike);
        assert!(matches!(with_freetype(&color, &ours, &empty, false), Verdict::Differs(_)));
        let skrifa = |strike: f64, pixels: &[i64]| {
            Some(Skrifa { strike, size: [2, 1], place: [1.0, 2.0, 3.0], pixels: pixels.to_vec() })
        };
        assert_eq!(with_skrifa(&plain, &ours, &skrifa(10.0, &[0, 1])), Verdict::Alike);
        for wrong in [skrifa(12.0, &[0, 1]), skrifa(10.0, &[1, 1]), None] {
            assert!(matches!(with_skrifa(&plain, &ours, &wrong), Verdict::Differs(_)), "{wrong:?}");
        }
        assert!(matches!(with_skrifa(&of(3, false), &ours, &None), Verdict::Known(_)));
        assert!(matches!(with_skrifa(&of(3, false), &ours, &skrifa(12.0, &[0, 1])), Verdict::Known(_)));
        assert!(matches!(with_skrifa(&of(3, false), &ours, &skrifa(10.0, &[1, 1])), Verdict::Differs(_)));
        assert!(matches!(with_skrifa(&of(4, true), &ours, &None), Verdict::Known(_)));
        assert!(matches!(with_skrifa(&of(4, false), &ours, &None), Verdict::Differs(_)));
        // what counts is the strike that the image is from, and not the one whose size is asked for
        let larger = image(12, Some([1, 2, 3]), &[0, 1]);
        assert!(matches!(with_skrifa(&of(5, true), &larger, &None), Verdict::Known(_)));
        assert!(matches!(with_skrifa(&of(4, true), &larger, &None), Verdict::Differs(_)));
        assert!(matches!(with_skrifa(&plain, &Ours::None, &skrifa(12.0, &[0, 1])), Verdict::Known(_)));
        assert!(matches!(with_skrifa(&plain, &Ours::None, &skrifa(10.0, &[0, 1])), Verdict::Differs(_)));
    }

    /// spec 064 FR21: the fonts are the same for a seed, and have what they say: each strike its glyphs, and composites only of images that are there.
    #[test]
    fn fonts_of_seeds() {
        let (one, two) = (font(7, false), font(7, false));
        assert_eq!(one.bytes, two.bytes);
        assert!(!one.strikes.is_empty() && one.strikes.len() <= 2);
        assert_ne!(font(7, true).bytes, one.bytes);
        assert!((0..200).any(|seed| font(seed, false).strikes.iter().any(|s| !s.composites.is_empty())));
    }
}
