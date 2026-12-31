//! `cargo xtask differential shaders/second-decoder`: blocks of compressed textures that nobody wrote, for the decoders of `Shaders.DataFormat` and for others that are read from the
//! tables of the same text by somebody else (spec 067 FR8).
//!
//! No browser on Linux has ETC1 or PVRTC1, and none shows what ASTC has of a high dynamic range. So these are here: `astc`, `etc` and `pvrtc`. Each number has to be the same as
//! the one that the Lean program takes. Where the text leaves a choice to whoever decodes, the program has to allow the other one too, and a number that no decoder can give it has to
//! refuse: without that a program that takes any number would be like all decoders.

pub mod astc;
mod etc;
mod pvrtc;

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Compared, Limits, Outcome, Program, Worker};
use numbers::Random;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

/// The name of the comparison.
pub const NAME: &str = "second-decoder";

/// The most differences that are kept.
const FINDS: usize = 20;
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 };

/// How many blocks stand beside each other in an image of a format whose blocks stand alone.
const BLOCKS: usize = 16;

/// More than the greatest number of 16 bits, so that no decoder gives it.
const TOO_MUCH: f32 = 70_000.0;

/// What a texel has of red, green, blue and alpha, or nothing where the text says that it can be anything.
type Texel = [Option<f32>; 4];

/// Which decoder of ASTC it is, where the text leaves that to whoever uses the format (§23.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The one that the Lean program takes.
    First,
    /// Another one that it has to allow.
    Last,
    /// One of a format with sRGB, which has no choice.
    Srgb,
}

/// What a block or an image gives: its texels along the rows, and what was in it, for the counts.
pub struct Decoded {
    kind: String,
    texels: Vec<Texel>,
}

/// The number that 16 bits stand for (§10.1).
fn half(bits: u32) -> f32 {
    let (exponent, mantissa) = (bits >> 10 & 31, (bits & 1023) as f32);
    let own = match exponent {
        0 => mantissa * 2f32.powi(-24),
        31 if mantissa == 0.0 => f32::INFINITY,
        31 => f32::NAN,
        _ => (1024.0 + mantissa) * 2f32.powi(exponent as i32 - 25),
    };
    if bits >> 15 & 1 == 1 { -own } else { own }
}

/// The linear number for one of sRGB (§13.3.1).
fn linear(x: f64) -> f64 {
    if x <= 0.04045 { x / 12.92 } else { ((x + 0.055) / 1.055).powf(2.4) }
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

pub fn unhex(digits: &str) -> Result<Vec<u8>> {
    let pairs = digits.as_bytes().chunks(2);
    pairs.map(|pair| Ok(u8::from_str_radix(std::str::from_utf8(pair)?, 16)?)).collect()
}

/// An image, by the name that the Lean program has for its format (`Shaders.Run.imageIn`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Case {
    format: String,
    width: usize,
    height: usize,
    data: String,
}

/// The two answers to a case: what was in it with how many blocks or images, and what differs.
struct Judged {
    kinds: Vec<String>,
    difference: Option<String>,
}

impl Case {
    /// A case by chance.
    fn new(random: &mut Random) -> Case {
        let mut bytes = |count: usize| (0..count).map(|_| (random.bits() >> 32) as u8).collect::<Vec<u8>>();
        match bytes(1)[0] % 16 {
            0 => Case {
                format: "etc1-rgb8unorm".into(),
                width: 4 * BLOCKS,
                height: 4,
                data: hex(&bytes(8 * BLOCKS)),
            },
            own @ 1..4 => {
                let sides = bytes(3);
                let (width, height) = (1 << (sides[0] % 7), 1 << (sides[1] % 7));
                let (columns, rows) = pvrtc::words(own == 1, width, height);
                let channels = if sides[2] % 4 == 0 { "rgb" } else { "rgba" };
                let format = format!("pvrtc1-{channels}-{}bpp", if own == 1 { 2 } else { 4 });
                Case { format, width, height, data: hex(&bytes(8 * columns * rows)) }
            }
            own => {
                let (width, height) = astc::FOOTPRINTS[usize::from(bytes(1)[0]) % astc::FOOTPRINTS.len()];
                let blocks = (0..BLOCKS).flat_map(|i| {
                    // Of the blocks by chance most are illegal: these are one of eight here, and one of eight has one color.
                    let mut block = || u128::from_le_bytes(std::array::from_fn(|_| bytes(1)[0]));
                    let own = match i % 8 {
                        0 => block(),
                        1 => block() >> 12 << 12 | 0xDFC | (block() & 1) << 9,
                        _ => std::iter::repeat_with(&mut block)
                            .find(|own| astc::is_legal(*own, (width, height)))
                            .unwrap_or_default(),
                    };
                    own.to_le_bytes()
                });
                let end = if own < 7 { "-srgb" } else { "" };
                Case {
                    format: format!("astc-{width}x{height}-unorm{end}"),
                    width: width * BLOCKS,
                    height,
                    data: hex(&blocks.collect::<Vec<u8>>()),
                }
            }
        }
    }

    /// The blocks, or the whole image where they do not stand alone.
    fn decoded(&self, choice: Choice) -> Result<Vec<Decoded>> {
        let data = unhex(&self.data)?;
        if let Some(size) = astc::footprint(&self.format) {
            let blocks = data.as_chunks::<16>().0.iter();
            return Ok(blocks.map(|own| astc::decode(u128::from_le_bytes(*own), size, choice)).collect());
        }
        let words = data.as_chunks::<8>().0;
        Ok(match self.format.as_str() {
            "etc1-rgb8unorm" => words.iter().map(|own| etc::decode(*own)).collect(),
            own if own.starts_with("pvrtc1") => {
                let words: Vec<u64> = words.iter().map(|own| u64::from_le_bytes(*own)).collect();
                let mut own = pvrtc::decode(own.ends_with("2bpp"), (self.width, self.height), &words);
                // The base format of `COMPRESSED_RGB_PVRTC_4BPPV1_IMG` and `COMPRESSED_RGB_PVRTC_2BPPV1_IMG` is RGB.
                if self.format.contains("-rgb-") {
                    own.texels.iter_mut().for_each(|texel| texel[3] = Some(1.0));
                }
                vec![own]
            }
            other => bail!("no second decoder for {other}"),
        })
    }

    /// The case as a question of the program.
    fn question(&self, ask: &str, given: Option<&[Texel]>) -> Value {
        let mut out = json!({
            "ask": ask, "format": self.format, "width": self.width, "height": self.height, "data": self.data
        });
        if let Some(given) = given {
            // Anything is any number.
            let bytes = given.iter().flatten().flat_map(|x| x.unwrap_or(0.5).to_le_bytes());
            out["given"] = hex(&bytes.collect::<Vec<u8>>()).into();
        }
        out
    }

    /// What the program takes is what the first decoder gives.
    fn as_taken(&self, own: &[Decoded], program: &mut Worker) -> Result<Option<String>> {
        Ok(match ask::<Image>(program, &self.question("image", None))? {
            Ok(theirs) => self.other_texel(own, &theirs.texels),
            Err(why) => Some(why),
        })
    }

    /// The first texel of the image that is another one than by the second decoder. Where that says that a number can be anything, any is taken.
    fn other_texel(&self, own: &[Decoded], theirs: &[[u32; 4]]) -> Option<String> {
        if theirs.len() != self.width * self.height {
            return Some(format!("{} texels", theirs.len()));
        }
        // How many texels stand in a row of a block.
        let one = own[0].texels.len() / self.height;
        let is_same = |ours: &Texel, given: &[u32; 4]| {
            ours.iter().zip(given).all(|(own, bits)| own.is_none_or(|own| own.to_bits() == *bits))
        };
        theirs.iter().enumerate().find_map(|(i, given)| {
            let (x, y) = (i % self.width, i / self.width);
            let ours = own[x / one].texels[y * one + x % one];
            let shown = given.map(f32::from_bits);
            (!is_same(&ours, given))
                .then(|| format!("the texel {x}, {y} is {shown:?}, and by the second decoder {ours:?}"))
        })
    }

    /// The program allows what another decoder gives, and not a number that none gives.
    fn as_allowed(&self, other: Vec<Decoded>, program: &mut Worker) -> Result<Option<String>> {
        let mut given: Vec<Texel> = other.into_iter().flat_map(|block| block.texels).collect();
        match ask::<Wrong>(program, &self.question("texels", Some(&given)))? {
            Err(why) => return Ok(Some(why)),
            Ok(Wrong { wrong }) if !wrong.is_empty() => {
                return Ok(Some(format!(
                    "{} numbers of another decoder are not allowed, such as {:?}",
                    wrong.len(),
                    wrong[0]
                )));
            }
            Ok(_) => {}
        }
        // Another place in each case.
        let places: Vec<usize> = (0..4 * given.len()).filter(|i| given[i / 4][i % 4].is_some()).collect();
        let by_data =
            self.data.bytes().fold(7, |own: usize, digit| own.wrapping_mul(31).wrapping_add(digit.into()));
        let Some(&place) = places.get(by_data % places.len().max(1)) else { return Ok(None) };
        given[place / 4][place % 4] = Some(TOO_MUCH);
        let refused = ask::<Wrong>(program, &self.question("texels", Some(&given)))?;
        let is_refused = refused.is_ok_and(|own| own.wrong.len() == 1);
        Ok((!is_refused)
            .then(|| format!("{TOO_MUCH} is taken as component {} of texel {}", place % 4, place / 4)))
    }

    /// Asks the program, and says what is not the same.
    fn judge(&self, program: &mut Worker) -> Result<Judged> {
        let is_srgb = self.format.ends_with("-srgb");
        let own = self.decoded(if is_srgb { Choice::Srgb } else { Choice::First })?;
        // All sizes of ASTC together.
        let family = match (self.format.split_once('-'), is_srgb) {
            (Some(("astc", _)), true) => "astc-srgb",
            (Some(("astc", _)), false) => "astc",
            _ => &self.format,
        };
        let kinds = own.iter().map(|block| format!("{family}, {}", block.kind)).collect();
        // What it takes of a power is one of two neighbors: there only the bounds are asked for.
        let mut difference = if is_srgb { None } else { self.as_taken(&own, program)? };
        // The words of PVRTC1 stand in no blocks.
        if difference.is_none() && !self.format.starts_with("pvrtc1") {
            difference = self.as_allowed(if is_srgb { own } else { self.decoded(Choice::Last)? }, program)?;
        }
        Ok(Judged { kinds, difference })
    }
}

/// The texels that the program takes, each as the bits of four numbers.
#[derive(Deserialize)]
struct Image {
    texels: Vec<[u32; 4]>,
}

/// The numbers that it does not allow.
#[derive(Deserialize)]
struct Wrong {
    wrong: Vec<Vec<i64>>,
}

/// An answer, or why there is none.
fn ask<A: DeserializeOwned>(program: &mut Worker, question: &Value) -> Result<Result<A, String>> {
    Ok(match program.ask(question)? {
        Outcome::Answer(answer) => Ok(answer),
        Outcome::Broken(why) => Err(format!("no answer: {why}")),
        Outcome::OutOfTime => bail!("no answer in time"),
        Outcome::OutOfMemory(size) => bail!("no answer: {size} MB of memory"),
    })
}

struct Options {
    program: Program,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
}

fn options(mut arguments: impl Iterator<Item = String>) -> Result<Options> {
    let name = arguments.next().unwrap_or_default();
    ensure!(name == NAME, "no comparison `{name}`: there is `{NAME}`");
    let (mut runner, mut found) = (None, None);
    let (mut seed, mut seconds, mut cases) = (0, 30, Vec::new());
    while let Some(argument) = arguments.next() {
        let value = arguments.next().with_context(|| format!("{argument} has no value"))?;
        let number = || value.parse().with_context(|| format!("`{value}` is no number"));
        match argument.as_str() {
            "--runner" => runner = Some(PathBuf::from(value)),
            "--found" => found = Some(PathBuf::from(value)),
            "--seed" => seed = number()?,
            "--seconds" => seconds = number()?,
            "--case" => cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    let program = Program { path: runner.context("no --runner <executable>")?, args: Vec::new() };
    Ok(Options { program, found: found.context("no --found <directory>")?, seed, seconds, cases })
}

fn run(options: &Options) -> Result<bool> {
    if !options.cases.is_empty() {
        let mut program = Worker::new(options.program.clone(), LIMITS);
        let mut is_good = true;
        for path in &options.cases {
            let shown = path.display();
            let text = std::fs::read_to_string(path).with_context(|| format!("reading {shown}"))?;
            let case: Case = serde_json::from_str(&text).with_context(|| format!("reading {shown}"))?;
            let ended = case.judge(&mut program)?.difference;
            is_good &= ended.is_none();
            println!("{shown}: {}", ended.as_deref().unwrap_or("alike"));
        }
        return Ok(is_good);
    }
    std::fs::create_dir_all(&options.found)?;
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    let (next, finds) = (AtomicU64::new(options.seed.wrapping_mul(1 << 32)), AtomicUsize::new(0));
    // What was in the blocks: a comparison is worth what it reaches.
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    let work = || -> Result<()> {
        let mut program = Worker::new(options.program.clone(), LIMITS);
        while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
            let seed = next.fetch_add(1, Ordering::Relaxed);
            let case = Case::new(&mut Random(seed));
            let Judged { kinds, difference } = case.judge(&mut program)?;
            if let Some(what) = difference {
                let path = options.found.join(format!("{seed}.json"));
                std::fs::write(&path, serde_json::to_string(&case)?)?;
                println!("{}: {}, {what}", path.display(), case.format);
                finds.fetch_add(1, Ordering::Relaxed);
            }
            let mut counts = counts.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            kinds.into_iter().for_each(|kind| *counts.entry(kind).or_default() += 1);
        }
        Ok(())
    };
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..processors::share()).map(|_| scope.spawn(work)).collect();
        workers.into_iter().try_for_each(|worker| {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the comparison ended"))?
        })
    })?;
    let counts = counts.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let (cases, differ) = (counts.values().sum(), finds.into_inner());
    ensure!(cases > 0, "nothing was compared");
    Compared::of(std::path::Path::new("."), (cases, differ), [])?.say()?;
    Ok(differ == 0)
}

/// The comparison, as `cargo xtask differential` calls it: 0 when all are alike, 1 when something is not, 2 when it could not run.
pub fn main(arguments: impl Iterator<Item = String>) -> ExitCode {
    match options(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR8: numbers of 16 bits by §10.1, at both ends of what is subnormal, and the greatest one.
    #[test]
    fn halves_are_read() {
        let of = [(0, 0.0), (1, 2f32.powi(-24)), (0x3FF, 1023.0 * 2f32.powi(-24)), (0x400, 2f32.powi(-14))];
        assert!(of.iter().all(|(bits, own)| half(*bits) == *own));
        assert_eq!([half(0x3C00), half(0xC000), half(0x7BFF)], [1.0, -2.0, 65504.0]);
        assert!(half(0x7C00) == f32::INFINITY && half(0xFC00) == f32::NEG_INFINITY && half(0x7C01).is_nan());
    }

    /// spec 004 FR6, spec 067 FR8: an image with one other number is refused, wherever it stands and in each format, also where it is off by one unit in the last place; and so is one with a texel less. What the second decoder
    /// says can be anything is taken as it comes.
    #[test]
    fn other_texels_are_refused() {
        let (mut refused, mut taken) = (0, 0);
        for seed in 0..200 {
            let case = Case::new(&mut Random(seed));
            let own = case.decoded(Choice::First).unwrap();
            let one = own[0].texels.len() / case.height;
            let texel =
                |i: usize| own[i % case.width / one].texels[i / case.width * one + i % case.width % one];
            let mut same: Vec<[u32; 4]> =
                (0..case.width * case.height).map(|i| texel(i).map(|x| x.map_or(1, f32::to_bits))).collect();
            assert_eq!(case.other_texel(&own, &same), None, "{}", case.format);
            for place in [0, seed as usize % same.len(), same.len() - 1] {
                let component = seed as usize % 4;
                same[place][component] ^= 1;
                let is_refused = case.other_texel(&own, &same).is_some();
                assert_eq!(is_refused, texel(place)[component].is_some(), "{}", case.format);
                if is_refused {
                    refused += 1
                } else {
                    taken += 1
                }
                same[place][component] ^= 1;
            }
            assert!(case.other_texel(&own, &same[1..]).is_some());
        }
        assert!(refused > 500 && taken > 0, "{refused} refused, {taken} taken");
    }

    /// spec 067 FR8: a case is the same for its seed, is read again as it was kept, and has as many texels as its image. All formats come.
    #[test]
    fn cases_have_their_texels() {
        let mut formats = std::collections::BTreeSet::new();
        for seed in 0..600 {
            let case = Case::new(&mut Random(seed));
            assert_eq!(case, Case::new(&mut Random(seed)));
            let kept: Case = serde_json::from_str(&serde_json::to_string(&case).unwrap()).unwrap();
            assert_eq!(kept, case);
            for choice in [Choice::First, Choice::Last, Choice::Srgb] {
                let count: usize = case.decoded(choice).unwrap().iter().map(|own| own.texels.len()).sum();
                assert_eq!(count, case.width * case.height, "{}", case.format);
            }
            formats.insert(case.format);
        }
        assert_eq!(formats.len(), 5 + 2 * astc::FOOTPRINTS.len());
    }
}
