//! What the comparisons with other engines share (spec 064 FR3, FR5, FR18, FR21): FreeType, skrifa and HarfBuzz, each compiled once from its pinned sources with a driver that is here, the options
//! of a comparison, and random numbers with the tables of a font that nobody made.

use std::collections::HashMap;
use std::hash::{DefaultHasher, Hasher as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Limits, Outcome, Program, Worker};

const FREETYPE_DRIVER: &str = include_str!("freetype_driver.c");
const HARFBUZZ_DRIVER: &str = include_str!("harfbuzz_driver.cc");
const SKRIFA_DRIVER: &str = include_str!("skrifa_driver.rs");

/// The modules of FreeType that the driver needs: TrueType's, those of CFF, and the tables of an sfnt with the names of glyphs.
const MODULES: &str = "FT_USE_MODULE( FT_Driver_ClassRec, tt_driver_class )\nFT_USE_MODULE( FT_Driver_ClassRec, cff_driver_class )\nFT_USE_MODULE( FT_Module_Class, psaux_module_class )\n\
FT_USE_MODULE( FT_Module_Class, psnames_module_class )\nFT_USE_MODULE( FT_Module_Class, pshinter_module_class )\nFT_USE_MODULE( FT_Module_Class, sfnt_module_class )\n";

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
    "src/cff/cff.c",
    "src/psaux/psaux.c",
    "src/pshinter/pshinter.c",
    "src/psnames/psnames.c",
    "src/gzip/ftgzip.c",
];

/// The options of `compare`, as `xtask/src/own_comparisons.rs` gives them.
pub struct Options {
    runner: PathBuf,
    pub found: PathBuf,
    inputs: HashMap<String, PathBuf>,
    pub seed: u64,
    pub seconds: u64,
    pub cases: Vec<PathBuf>,
}

impl Options {
    pub fn of(arguments: &[String]) -> Result<Options> {
        let (mut runner, mut found, mut inputs) = (None, None, HashMap::new());
        let (mut seed, mut seconds, mut cases) = (0, 60, Vec::new());
        let mut all = arguments.iter();
        while let Some(argument) = all.next() {
            let value = all.next().with_context(|| format!("{argument} needs a value"))?;
            let number = || value.parse::<u64>().with_context(|| format!("{argument} is a number"));
            match argument.as_str() {
                "--input" => {
                    let (name, directory) = value.split_once('=').context("--input is <name>=<directory>")?;
                    inputs.insert(name.to_string(), PathBuf::from(directory));
                }
                "--runner" => runner = Some(value.into()),
                "--found" => found = Some(value.into()),
                "--seed" => seed = number()?,
                "--seconds" => seconds = number()?,
                "--case" => cases.push(value.into()),
                _ => bail!("no option {argument}"),
            }
        }
        let (runner, found) = (runner.context("no --runner")?, found.context("no --found")?);
        Ok(Options { runner, found, inputs, seed, seconds, cases })
    }

    /// The directory of an input.
    pub fn input(&self, name: &str) -> Result<&Path> {
        Ok(self.inputs.get(name).with_context(|| format!("no --input {name}"))?)
    }

    /// The version of an input, as its directory says it.
    pub fn version(&self, name: &str) -> Result<&str> {
        self.input(name)?.file_name().and_then(|name| name.to_str()).context("no version")
    }

    /// The program of this library.
    pub fn ours(&self) -> Worker {
        worker(Program { path: self.runner.clone(), args: Vec::new() })
    }
}

/// A program that answers one line with another.
pub fn worker(program: Program) -> Worker {
    Worker::new(program, Limits { steps: 0, time: Duration::from_secs(60), memory: 4096 })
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
pub fn freetype(source: &Path) -> Result<Program> {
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
pub fn skrifa(source: &Path) -> Result<Program> {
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

/// HarfBuzz with its driver, compiled once beside this program.
pub fn harfbuzz(source: &Path) -> Result<Program> {
    let source = source.canonicalize().with_context(|| format!("no sources in {}", source.display()))?;
    let compiler = std::env::var("CXX").unwrap_or_else(|_| "c++".to_string());
    let directory = beside("harfbuzz", &(&compiler, &source, HARFBUZZ_DRIVER))?;
    let program = directory.join("driver");
    if !program.is_file() {
        eprintln!("compiling HarfBuzz in {}", directory.display());
        let own = directory.with_extension(std::process::id().to_string());
        std::fs::create_dir_all(&own).with_context(|| format!("creating {}", own.display()))?;
        std::fs::write(own.join("driver.cc"), HARFBUZZ_DRIVER)?;
        let linked = own.join("driver");
        let mut command = Command::new(&compiler);
        command
            .args(["-std=c++17", "-O1", "-w", "-DHB_NO_MT"])
            .arg(format!("-I{}", source.join("src").display()));
        command.arg(source.join("src/harfbuzz.cc")).arg(own.join("driver.cc"));
        ran(command.args(["-lm", "-o"]).arg(&linked))?;
        std::fs::create_dir_all(&directory)?;
        std::fs::rename(&linked, &program).with_context(|| format!("creating {}", program.display()))?;
        std::fs::remove_dir_all(&own).with_context(|| format!("removing {}", own.display()))?;
    }
    Ok(Program { path: program, args: Vec::new() })
}

pub fn answer<A>(outcome: Outcome<A>) -> Result<A> {
    match outcome {
        Outcome::Answer(answer) => Ok(answer),
        Outcome::OutOfTime => bail!("no answer in time"),
        Outcome::OutOfMemory(size) => bail!("no answer: {size} MB of memory"),
        Outcome::Broken(why) => bail!("no answer: {why}"),
    }
}

/// Numbers by xorshift, the same for a seed everywhere.
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        let mut random = Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        for _ in 0..8 {
            random.below(2);
        }
        random
    }

    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }

    pub fn signed(&mut self, n: i64) -> i64 {
        self.below(2 * n as usize + 1) as i64 - n
    }
}

pub fn u16s(out: &mut Vec<u8>, numbers: &[i64]) {
    numbers.iter().for_each(|n| out.extend(((n & 0xFFFF) as u16).to_be_bytes()));
}

pub fn u32s(out: &mut Vec<u8>, numbers: &[i64]) {
    numbers.iter().for_each(|n| out.extend(((n & 0xFFFF_FFFF) as u32).to_be_bytes()));
}

/// The file of an sfnt with these tables, in the order of their tags.
pub fn sfnt(tables: &mut [(&str, Vec<u8>)]) -> Vec<u8> {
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
