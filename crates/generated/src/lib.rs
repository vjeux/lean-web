#![forbid(unsafe_code)]
//! How a generator keeps a directory of generated Lean (spec 003 FR8). The directory is the generator's alone: what it writes is there, as it writes
//! it, and nothing else. Lake builds every file below a `Gen/`, so one that another version of the text or of the generator has left would be built,
//! and could be imported, without anybody making it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};

/// What a generator makes for a directory: each file by its path in it, with `/` between its parts, and its text.
pub type Files = BTreeMap<String, String>;

/// What writing has changed: `28 Lean files, 3 changed, 1 removed`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Written {
    pub files: usize,
    pub changed: usize,
    pub removed: usize,
}

impl fmt::Display for Written {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Written { files, changed, removed } = self;
        write!(f, "{files} Lean files, {changed} changed")?;
        if *removed > 0 { write!(f, ", {removed} removed") } else { Ok(()) }
    }
}

/// These files, of which no two have one name.
pub fn files(all: impl IntoIterator<Item = (String, String)>) -> Result<Files> {
    let mut files = Files::new();
    for (name, text) in all {
        ensure!(!files.contains_key(&name), "`{name}` is written twice");
        files.insert(name, text);
    }
    Ok(files)
}

/// Whether the directory is as `write` would leave it. What is not is printed, a line for each file.
pub fn is_right(directory: &Path, files: &Files) -> Result<bool> {
    let wrong = check(directory, files)?;
    wrong.iter().for_each(|line| println!("{line}"));
    Ok(wrong.is_empty())
}

/// Says to `gen --check` in which file it is kept that every change of what this generator reads was tried, with this program and these texts. Without it, nothing is kept.
pub const TRIED: &str = "LEAN_WEB_TRIED";

/// Whether every single change of what is read is noticed. `try_all` changes each and says whether; what it found is not asked again while the generator, its data and its texts are the same, for a page or a comment changes nothing of it.
pub fn is_tried(try_all: impl FnOnce() -> Result<bool>) -> Result<bool> {
    is_kept(std::env::var_os(TRIED).map(PathBuf::from).as_deref(), try_all)
}

fn is_kept(kept: Option<&Path>, try_all: impl FnOnce() -> Result<bool>) -> Result<bool> {
    if let Some(kept) = kept.filter(|kept| kept.is_file()) {
        println!(
            "every change of what is read is noticed, as was tried with the same program and the same texts: {}",
            kept.display()
        );
        return Ok(true);
    }
    let is_all_noticed = try_all()?;
    if let Some(kept) = kept.filter(|_| is_all_noticed) {
        std::fs::create_dir_all(kept.parent().context("a file is in a directory")?)?;
        std::fs::write(kept, "").with_context(|| format!("writing {}", kept.display()))?;
    }
    Ok(is_all_noticed)
}

/// Have these files in the directory, and no others. One that is right already keeps its time, so that Lake does not build it again.
pub fn write(directory: &Path, files: &Files) -> Result<Written> {
    let mut written = Written { files: files.len(), ..Written::default() };
    // First what is in the way: a file where a directory has to be.
    for name in there(directory)?.iter().filter(|name| !files.contains_key(*name)) {
        let path = directory.join(name);
        std::fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?;
        written.removed += 1;
    }
    for name in files.keys() {
        ensure!(is_inside(name), "`{name}` is no path of a file in {}", directory.display());
    }
    remove_empty(directory)?;
    for (name, text) in files {
        let path = directory.join(name);
        if std::fs::read_to_string(&path).is_ok_and(|old| old == *text) {
            continue;
        }
        let parent = path.parent().context("a file is in a directory")?;
        std::fs::create_dir_all(parent).with_context(|| format!("creating {}", parent.display()))?;
        std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
        written.changed += 1;
    }
    Ok(written)
}

/// What in the directory is not as `write` would leave it, a line for each file; none when all is well.
pub fn check(directory: &Path, files: &Files) -> Result<Vec<String>> {
    let there = there(directory)?;
    let all: BTreeSet<&String> = there.iter().chain(files.keys()).collect();
    let wrong = |name: &&String| -> Option<String> {
        let path = directory.join(name);
        let what = match files.get(*name) {
            None => "is here, and its generator does not write it",
            Some(_) if !there.contains(*name) => "is not here, and its generator writes it",
            Some(text) if std::fs::read_to_string(&path).is_ok_and(|old| old == *text) => return None,
            Some(_) => "is not what its generator writes",
        };
        Some(format!("{} {what}", path.display()))
    };
    Ok(all.iter().filter_map(wrong).collect())
}

/// Whether a name is a path that goes down only.
fn is_inside(name: &str) -> bool {
    !name.is_empty() && name.split('/').all(|part| !matches!(part, "" | "." | ".."))
}

/// The files below a directory, by their paths in it; none when it is not there.
pub fn there(directory: &Path) -> Result<BTreeSet<String>> {
    let mut found = BTreeSet::new();
    let mut open = vec![PathBuf::new()];
    while let Some(inside) = open.pop() {
        let place = directory.join(&inside);
        if inside == Path::new("") && !place.exists() {
            break;
        }
        for entry in std::fs::read_dir(&place).with_context(|| format!("reading {}", place.display()))? {
            let entry = entry?;
            let inside = inside.join(entry.file_name());
            match entry.file_type()?.is_dir() {
                true => open.push(inside),
                false => {
                    let name =
                        inside.to_str().with_context(|| format!("{} is not UTF-8", inside.display()))?;
                    found.insert(name.to_string());
                }
            }
        }
    }
    Ok(found)
}

/// Remove the directories below one that have nothing in them.
fn remove_empty(directory: &Path) -> Result<()> {
    if !directory.is_dir() {
        return Ok(());
    }
    for entry in std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))? {
        let entry = entry?;
        if entry.file_type()?.is_dir() {
            remove_empty(&entry.path())?;
            if std::fs::read_dir(entry.path())?.next().is_none() {
                std::fs::remove_dir(entry.path())
                    .with_context(|| format!("removing {}", entry.path().display()))?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR8, spec 004 FR10: the changes of what a generator reads are tried once for the same program and the same texts. That something was not noticed is never kept, and neither is an error; and without a file every check tries them.
    #[test]
    fn changes_are_tried_once() {
        let place = std::env::temp_dir().join(format!("lean-web-tried-{}", std::process::id()));
        let kept = place.join("net-gen-0123");
        let count = std::cell::Cell::new(0);
        let ask = |kept: Option<&Path>, is_noticed: Result<bool>| {
            is_kept(kept, || {
                count.set(count.get() + 1);
                is_noticed
            })
        };
        assert!(!ask(Some(&kept), Ok(false)).unwrap());
        assert!(ask(Some(&kept), Err(anyhow::anyhow!("no text"))).is_err());
        assert!(ask(Some(&kept), Ok(true)).unwrap());
        assert!(ask(Some(&kept), Ok(false)).unwrap(), "what was tried is kept");
        assert!(
            !ask(Some(&place.join("net-gen-4567")), Ok(false)).unwrap(),
            "another program or another text"
        );
        assert!(!ask(None, Ok(false)).unwrap());
        std::fs::remove_dir_all(&place).unwrap();
        assert_eq!(count.get(), 5);
    }

    /// spec 003 FR8: after a generator has written, its directory has what it makes and nothing else, whatever was there before; the check names each
    /// file that is another one, is not there, or is there and made by nobody; and a file that is right is not written again.
    #[test]
    fn a_directory_has_what_its_generator_writes() {
        let place = std::env::temp_dir().join(format!("lean-web-generated-{}", std::process::id()));
        let directory = place.join("Gen");
        let files = |all: &[(&str, &str)]| -> Files {
            all.iter().map(|(name, text)| (name.to_string(), text.to_string())).collect()
        };
        let first = files(&[("A.lean", "a"), ("V1/B.lean", "b"), ("V1/Deep/C.lean", "c")]);
        assert_eq!(check(&directory, &first).unwrap().len(), 3);
        assert_eq!(write(&directory, &first).unwrap().to_string(), "3 Lean files, 3 changed");
        assert_eq!(check(&directory, &first).unwrap(), Vec::<String>::new());
        let time = || std::fs::metadata(directory.join("A.lean")).unwrap().modified().unwrap();
        let before = time();
        // Another version: a directory goes, a file takes the place of another directory, and one stays as it is.
        let second = files(&[("A.lean", "a"), ("V2/B.lean", "other"), ("V1", "a file now")]);
        let wrong = check(&directory, &second).unwrap();
        let at = |name: &str| directory.join(name).display().to_string();
        let expected = [
            format!("{} is not here, and its generator writes it", at("V1")),
            format!("{} is here, and its generator does not write it", at("V1/B.lean")),
            format!("{} is here, and its generator does not write it", at("V1/Deep/C.lean")),
            format!("{} is not here, and its generator writes it", at("V2/B.lean")),
        ];
        assert_eq!(wrong, expected);
        assert_eq!(write(&directory, &second).unwrap(), Written { files: 3, changed: 2, removed: 2 });
        assert_eq!(check(&directory, &second).unwrap(), Vec::<String>::new());
        assert_eq!(time(), before);
        std::fs::write(directory.join("A.lean"), "by hand").unwrap();
        let wrong = check(&directory, &second).unwrap();
        assert_eq!(wrong, [format!("{} is not what its generator writes", at("A.lean"))]);
        assert_eq!(write(&directory, &second).unwrap().to_string(), "3 Lean files, 1 changed");
        assert!(super::files([("A".to_string(), String::new()), ("A".to_string(), String::new())]).is_err());
        // Nothing to write leaves nothing, and nobody writes outside of the directory.
        assert_eq!(
            write(&directory, &Files::new()).unwrap().to_string(),
            "0 Lean files, 0 changed, 3 removed"
        );
        assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 0);
        for name in ["../A.lean", "/A.lean", "", "a//b", "./a"] {
            assert!(write(&directory, &files(&[(name, "x")])).is_err(), "{name}");
        }
        assert!(!place.join("A.lean").exists());
        std::fs::remove_dir_all(&place).unwrap();
    }
}
