//! The implementations that the authors of the formats wrote, compiled from their pinned sources together with `driver.c` (spec 003 FR5, spec 062
//! FR5), and mbrotli with `mbrotli_driver.rs`. Only comparisons and the making of a suite's cases need them, and with them a C compiler (`CC`, or `cc`),
//! or cargo.

use std::hash::{DefaultHasher, Hash, Hasher as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Program, Worker};

use crate::case::answer;
use crate::node::LIMITS;

const DRIVER: &str = include_str!("driver.c");
const MBROTLI: &str = include_str!("mbrotli_driver.rs");

/// One of them: what `driver.c` calls it, the directories whose files in C are compiled, and those that files are included from.
pub struct Reference {
    name: &'static str,
    sources: &'static [&'static str],
    includes: &'static [&'static str],
    defines: &'static [&'static str],
}

pub const XXHASH: Reference = Reference { name: "XXHASH", sources: &[], includes: &["."], defines: &[] };
pub const ZLIB: Reference = Reference { name: "ZLIB", sources: &["."], includes: &["."], defines: &[] };
/// Without `BROTLI_EXPERIMENTAL` it refuses every serialized dictionary.
pub const BROTLI: Reference = Reference {
    name: "BROTLI",
    sources: &["c/common", "c/dec", "c/enc"],
    includes: &["c/include"],
    defines: &["-DBROTLI_EXPERIMENTAL"],
};

/// The zlib that WebKit's build for Linux takes from the system, as the pinned Ubuntu has it, in a directory of its own. Another system has another one, which writes other bytes: of zlib-ng's streams not one in 49 was Ubuntu's. None of the patches of the
/// package changes what this compiles to on x86-64 but for lengths below 0 in `crc32_combine64` and a write of `gzwrite` that fails, and WebKit calls neither.
pub fn zlib_of_the_system(source: &Path) -> Result<PathBuf> {
    let source = source.join("original/zlib-1.3.dfsg");
    let source = source.canonicalize().with_context(|| format!("no sources in {}", source.display()))?;
    let compiler = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    // What `debian/rules` has for this processor, and what `configure` finds on any Linux.
    let defines = [
        "-D_REENTRANT",
        "-DUNALIGNED_OK",
        "-DHAVE_UNISTD_H",
        "-DHAVE_STDARG_H",
        "-DHAVE_HIDDEN",
        "-D_LARGEFILE64_SOURCE=1",
    ];
    let flags = [&["-O3", "-w", "-fPIC", "-shared", "-Wl,-soname,libz.so.1"], &defines[..]].concat();
    let library = once("ubuntu-zlib", "libz.so.1", &(&compiler, &source, &flags), |own| {
        let library = own.join("libz.so.1");
        let map = format!("-Wl,--version-script,{}", source.join("zlib.map").display());
        run(Command::new(&compiler)
            .args(&flags)
            .arg(map)
            .args(sources_in(&source)?)
            .arg("-o")
            .arg(&library))?;
        Ok(library)
    })?;
    Ok(library.parent().context("a library is in a directory")?.to_path_buf())
}

/// The files in C of a directory, in the order of their names.
fn sources_in(directory: &Path) -> Result<Vec<PathBuf>> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut files: Vec<PathBuf> = entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
    files.retain(|file| file.extension().is_some_and(|ending| ending == "c"));
    files.sort();
    Ok(files)
}

impl Reference {
    /// The driver with the sources in a directory. It is compiled once, beside this program.
    pub fn build(&self, source: &Path) -> Result<Program> {
        let source = source.canonicalize().with_context(|| format!("no sources in {}", source.display()))?;
        let compiler = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
        let made_of = (&compiler, &source, self.name, self.defines, DRIVER);
        let path =
            once(&self.name.to_lowercase(), "driver", &made_of, |own| self.compile(&compiler, &source, own))?;
        Ok(Program { path, args: Vec::new() })
    }

    /// Compile every file in a directory, as many at a time as there are processors, and link them.
    fn compile(&self, compiler: &str, source: &Path, own: &Path) -> Result<PathBuf> {
        let driver = own.join("driver.c");
        std::fs::write(&driver, DRIVER)?;
        let mut files = vec![driver];
        for sources in self.sources {
            files.extend(sources_in(&source.join(sources))?);
        }
        let next = AtomicUsize::new(0);
        let object = |i: usize| own.join(format!("{i}.o"));
        let one = || -> Result<()> {
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(file) = files.get(i) else { return Ok(()) };
                let mut command = Command::new(compiler);
                command.args(["-O2", "-w", "-c"]).arg(format!("-D{}", self.name)).args(self.defines);
                command.args(
                    self.includes.iter().map(|include| format!("-I{}", source.join(include).display())),
                );
                run(command.arg(file).arg("-o").arg(object(i)))?;
            }
        };
        std::thread::scope(|scope| {
            let threads: Vec<_> = (0..processors::share()).map(|_| scope.spawn(one)).collect();
            threads.into_iter().try_for_each(|thread| thread.join().expect("compiling does not panic"))
        })?;
        let linked = own.join("driver");
        run(Command::new(compiler).args((0..files.len()).map(object)).args(["-lm", "-o"]).arg(&linked))?;
        Ok(linked)
    }
}

/// A program or a library that is made once and kept beside this program, as `file` in a directory with the number of what it is made of. `make` makes it in another one, and says
/// where it is then: it gets its name when all of it is there.
fn once(
    name: &str,
    file: &str,
    made_of: &impl Hash,
    make: impl FnOnce(&Path) -> Result<PathBuf>,
) -> Result<PathBuf> {
    let mut key = DefaultHasher::new();
    made_of.hash(&mut key);
    let here = std::env::current_exe().context("where this program is")?;
    let here = here.parent().context("a program is in a directory")?;
    let directory = here.join(format!("{name}-{:016x}", key.finish()));
    let program = directory.join(file);
    if !program.is_file() {
        eprintln!("compiling {name} in {}", directory.display());
        // Several of these programs may be started at once, and each compiles for itself then.
        let own = directory.with_extension(std::process::id().to_string());
        std::fs::create_dir_all(&own).with_context(|| format!("creating {}", own.display()))?;
        let made = make(&own)?;
        std::fs::create_dir_all(&directory)?;
        std::fs::rename(&made, &program).with_context(|| format!("creating {}", program.display()))?;
        std::fs::remove_dir_all(&own).with_context(|| format!("removing {}", own.display()))?;
    }
    Ok(program)
}

/// mbrotli, the only one that reads the framing format of RFC 9841 (§8), with its driver. The directory of its input has it and every crate that it
/// needs, each in one of its name with what its archive has, so nothing is fetched.
pub fn mbrotli(source: &Path) -> Result<Program> {
    let source = source.canonicalize().with_context(|| format!("no sources in {}", source.display()))?;
    let directories = |of: &Path| -> Result<Vec<PathBuf>> {
        let entries = std::fs::read_dir(of).with_context(|| format!("reading {}", of.display()))?;
        let mut found: Vec<PathBuf> = entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
        found.sort();
        Ok(found)
    };
    let (mut own, mut others) = (String::new(), String::new());
    for archive in directories(&source)? {
        let name =
            archive.file_name().and_then(|name| name.to_str()).context("a name is not UTF-8")?.to_string();
        let [path] = &directories(&archive)?[..] else { bail!("{} has not one crate", archive.display()) };
        let path = format!("{:?}", path.to_str().context("a path is not UTF-8")?);
        match name.as_str() {
            "mbrotli" => own = format!("{name} = {{ path = {path}, features = [\"experimental\"] }}\n"),
            _ => others += &format!("{name} = {{ path = {path} }}\n"),
        }
    }
    ensure!(!own.is_empty(), "no mbrotli in {}", source.display());
    let manifest = format!(
        "[package]\nname = \"driver\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[workspace]\n\n[dependencies]\n{own}\n[patch.crates-io]\n{others}"
    );
    let path = once("mbrotli", "driver", &(&manifest, MBROTLI), |own| {
        std::fs::create_dir_all(own.join("src"))?;
        std::fs::write(own.join("Cargo.toml"), &manifest)?;
        std::fs::write(own.join("src/main.rs"), MBROTLI)?;
        let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
        let mut command = Command::new(cargo);
        command.args(["build", "--release", "--offline", "--quiet"]).current_dir(own);
        run(command.env("CARGO_TARGET_DIR", own.join("target")))?;
        Ok(own.join("target/release/driver"))
    })?;
    Ok(Program { path, args: Vec::new() })
}

pub fn run(command: &mut Command) -> Result<()> {
    let shown = format!("{command:?}");
    let output = command.output().with_context(|| format!("starting {shown}"))?;
    ensure!(output.status.success(), "{shown}: {}", String::from_utf8_lossy(&output.stderr));
    Ok(())
}

/// A driver that runs.
pub struct Driver(Worker);

impl Driver {
    pub fn new(program: Program) -> Driver {
        Driver(Worker::new(program, LIMITS))
    }

    /// What it says to a question, both in words with spaces between them.
    pub fn ask(&mut self, question: &str) -> Result<String> {
        answer(self.0.ask(&question)?)
    }
}

/// Bytes as the driver has them.
pub fn word(bytes: &[u8]) -> String {
    match bytes {
        [] => "-".to_string(),
        bytes => bytes.iter().map(|byte| format!("{byte:02x}")).collect(),
    }
}

/// The bytes of a word of the driver.
pub fn unword(word: &str) -> Result<Vec<u8>> {
    if word == "-" { Ok(Vec::new()) } else { crate::case::read_hex(word) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5: bytes go to the driver as digits, and none as a dash.
    #[test]
    fn bytes_are_words() {
        assert_eq!((word(&[0, 0xab]), word(&[])), ("00ab".to_string(), "-".to_string()));
        assert_eq!((unword("00ab").unwrap(), unword("-").unwrap()), (vec![0, 0xab], Vec::new()));
        assert!(unword("0").is_err() && unword("xy").is_err());
    }
}
