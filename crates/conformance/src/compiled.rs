//! What a crate compiles of another program to compare with, once: FFmpeg, FreeType, mbrotli and others, which take up to two minutes each. All of it is in one directory beside the crates' programs, so
//! that a landing, where a suite can open only what its number has, can give it this one (`xtask/src/passed.rs`).

use std::hash::{DefaultHasher, Hash, Hasher as _};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};

/// The directory for all of it, beside the program that asks for it.
pub const COMPILED: &str = "compiled";

/// A program or a library as `file`, made when it is not there with the number of what it is made of. `make` makes it in a directory of its own and says where it is then: it gets its name when all of it
/// is there.
pub fn once(
    name: &str,
    file: &str,
    made_of: &impl Hash,
    make: impl FnOnce(&Path) -> Result<PathBuf>,
) -> Result<PathBuf> {
    let here = std::env::current_exe().context("where this program is")?;
    of_directory(&here.with_file_name(COMPILED), name, file, made_of, make)
}

fn of_directory(
    all: &Path,
    name: &str,
    file: &str,
    made_of: &impl Hash,
    make: impl FnOnce(&Path) -> Result<PathBuf>,
) -> Result<PathBuf> {
    let mut key = DefaultHasher::new();
    made_of.hash(&mut key);
    let directory = all.join(format!("{name}-{:016x}", key.finish()));
    let program = directory.join(file);
    if program.is_file() {
        return Ok(program);
    }
    eprintln!("compiling {name} in {}", directory.display());
    // Several of these programs may be started at once, and each compiles for itself then.
    let own = directory.with_extension(std::process::id().to_string());
    std::fs::create_dir_all(&own).with_context(|| format!("creating {}", own.display()))?;
    let made = make(&own)?;
    std::fs::create_dir_all(&directory).with_context(|| format!("creating {}", directory.display()))?;
    std::fs::rename(&made, &program).with_context(|| format!("creating {}", program.display()))?;
    std::fs::remove_dir_all(&own).with_context(|| format!("removing {}", own.display()))?;
    Ok(program)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR13: what is compared with is compiled once for what it is made of, and again for anything else. What could not be made is not there.
    #[test]
    fn what_is_compared_with_is_compiled_once() {
        let all = std::env::temp_dir().join(format!("lean-web-compiled-{}", std::process::id()));
        let of = |made_of: &str, text: Option<&str>| {
            of_directory(&all, "other", "driver", &made_of, |own| {
                let made = own.join("made");
                std::fs::write(&made, text.context("it does not compile")?)?;
                Ok(made)
            })
        };
        assert!(of("one", None).is_err());
        let one = of("one", Some("1")).unwrap();
        assert_eq!(of("one", None).unwrap(), one);
        let two = of("two", Some("2")).unwrap();
        let read = |path: &Path| std::fs::read_to_string(path).unwrap();
        assert!(one != two && read(&one) == "1" && read(&two) == "2");
        // Nothing is left of the making: a directory for each of the two, and no other.
        let names = std::fs::read_dir(&all).unwrap().count();
        assert_eq!(names, 2);
        assert!(std::fs::read_dir(&all).unwrap().all(|entry| entry.unwrap().path().extension().is_none()));
        std::fs::remove_dir_all(&all).unwrap();
    }
}
