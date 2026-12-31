//! What a program of Node reaches, kept beside the source that it was found in (spec 021 FR25). clang reads some 500 files of C++ for it, for more than ten minutes of processor time and with a process for each processor, and each count
//! of the units asks for it again. It hangs on four things, and nothing else can be read there: the source of Node and the package with clang, both by the hash that they are pinned with; what is refused; and the modules here that
//! ask clang and read what it says, by their words (`MODULES`). So the answer is the same as long as these are, whoever asks and in whatever checkout.

use std::collections::BTreeSet;
use std::fs::{self, File};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use sha2::{Digest as _, Sha256};

use crate::functions::Program;

/// The modules that decide what is found: those that `functions` is made from, and the files that these have in them.
const MODULES: [(&str, &str); 7] = [
    ("functions", include_str!("functions.rs")),
    ("clang", include_str!("clang.rs")),
    ("config", include_str!("config.rs")),
    ("files", include_str!("files.rs")),
    ("preprocess", include_str!("preprocess.rs")),
    ("token", include_str!("token.rs")),
    ("linux-x64.h", include_str!("linux-x64.h")),
];

/// How the names of these files begin. They stand beside the directory of the source and have a point in front, so that nobody takes one for a version.
const NAME: &str = ".reached-";

/// How many of them stay: the branches of several lanes have other programs.
const MOST: usize = 12;

/// What `find` finds of a source with a package of clang, or what it has found before. Where nobody knows the hash of one of them, or where nothing can be written, it is found each time.
pub fn reached(
    package: &Path,
    source: &Path,
    refused: &BTreeSet<String>,
    find: impl Fn() -> Result<Program>,
) -> Result<Program> {
    match place(package, source, refused)? {
        Some(place) => kept(&place, find),
        None => find(),
    }
}

/// Where it is: a file for each source, package, list of what is refused and text of these modules.
fn place(package: &Path, source: &Path, refused: &BTreeSet<String>) -> Result<Option<PathBuf>> {
    let whole = |path: &Path| path.canonicalize().with_context(|| format!("no {}", path.display()));
    let (package, source) = (whole(package)?, whole(source)?);
    let (Some(of_package), Some(of_source)) = (versions::stamp(&package), versions::stamp(&source)) else {
        return Ok(None);
    };
    let mut all = format!("{of_package}\n{of_source}\n");
    refused.iter().for_each(|place| all += &format!("{place}\n"));
    MODULES.iter().for_each(|(name, text)| all += &format!("\n{name}\n{text}"));
    let name: String = Sha256::digest(all).iter().take(12).map(|byte| format!("{byte:02x}")).collect();
    Ok(source.parent().map(|around| around.join(format!("{NAME}{name}.json"))))
}

/// What is in this file, or what is found now, which is in it then. Whoever comes second waits for the first.
fn kept(place: &Path, find: impl Fn() -> Result<Program>) -> Result<Program> {
    let read = || -> Option<Program> { serde_json::from_str(&fs::read_to_string(place).ok()?).ok() };
    if let Some(program) = read() {
        return Ok(program);
    }
    // The lock goes when the program that has it ends, however that ends.
    let Ok(lock) = File::create(place.with_extension("lock")) else { return find() };
    let _ = lock.lock();
    if let Some(program) = read() {
        return Ok(program);
    }
    let program = find()?;
    // There whole, or not at all.
    let part = place.with_extension(format!("part-{}", std::process::id()));
    let written = fs::write(&part, serde_json::to_string(&program)?).and_then(|()| fs::rename(&part, place));
    if written.is_ok() {
        forget_old(place);
    }
    Ok(program)
}

/// Those that were written last stay.
fn forget_old(place: &Path) {
    let Some(around) = place.parent() else { return };
    let is_ours = |path: &PathBuf| {
        let name = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
        name.starts_with(NAME) && name.ends_with(".json")
    };
    let all = fs::read_dir(around).into_iter().flatten().flatten().map(|entry| entry.path()).filter(is_ours);
    let mut all: Vec<_> =
        all.filter_map(|path| Some((fs::metadata(&path).ok()?.modified().ok()?, path))).collect();
    all.sort();
    for (_, old) in all.iter().rev().skip(MOST) {
        let _ = fs::remove_file(old).and_then(|()| fs::remove_file(old.with_extension("lock")));
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::functions::Reached;

    /// spec 021 FR25: what is kept goes by the words of every module that decides it: none of them names another one of this crate that is not in the list, or has a file in it that is not.
    #[test]
    fn what_is_kept_goes_by_all_that_decides_it() {
        let names: Vec<&str> = MODULES.iter().map(|(name, _)| *name).collect();
        for (name, text) in MODULES {
            for (_, rest) in ["include_str!(", "include_bytes!("]
                .iter()
                .flat_map(|own| text.split(own).skip(1).map(move |rest| (own, rest)))
            {
                let file = rest.trim_start_matches(['\n', ' ', '"']).split('"').next().unwrap_or("");
                assert!(names.contains(&file), "{name} has `{file}` in it, which is not in MODULES");
            }
            for (_, rest) in text.match_indices("crate::").map(|(at, own)| (at, &text[at + own.len()..])) {
                let used: Vec<&str> = match rest.strip_prefix('{') {
                    Some(all) => all
                        .split('}')
                        .next()
                        .unwrap_or("")
                        .split(',')
                        .map(|own| own.trim().split("::").next().unwrap_or(""))
                        .collect(),
                    None => {
                        vec![rest.split(|c: char| !(c.is_alphanumeric() || c == '_')).next().unwrap_or("")]
                    }
                };
                for used in used.into_iter().filter(|used| !used.is_empty()) {
                    assert!(names.contains(&used), "{name} uses `{used}`, which is not in MODULES");
                }
            }
        }
    }

    /// spec 021 FR25, spec 004 FR10: what clang says of a source is asked for once for each source, each package of clang and each list of what is refused, and what comes back is what was found. One that is broken is found
    /// again; and where nobody knows what a source is, nothing is kept.
    #[test]
    fn what_clang_says_is_asked_for_once() {
        let base = std::env::temp_dir().join(format!("lean-web-reached-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let (package, source) = (base.join("zig/1"), base.join("node/2"));
        for (directory, hash) in [(&package, "sha256:a"), (&source, "sha256:b")] {
            fs::create_dir_all(directory).unwrap();
            fs::write(versions::stamp_path(directory), hash).unwrap();
        }
        let asked = Cell::new(0);
        let find = || {
            asked.set(asked.get() + 1);
            let mut program = Program::default();
            let names = ["f".to_string()].into();
            program.functions.insert(
                "src/a.cc:1".into(),
                Reached { names, file: format!("{}", asked.get()), ..Reached::default() },
            );
            program.of_node.insert("node::X".into(), ("src/a.cc".into(), true));
            Ok(program)
        };
        let ask = |refused: &[&str]| {
            let refused = refused.iter().map(ToString::to_string).collect();
            let program = reached(&package, &source, &refused, find).unwrap();
            assert_eq!(program.of_node["node::X"], ("src/a.cc".to_string(), true));
            assert!(program.functions["src/a.cc:1"].names.contains("f"));
            program.functions["src/a.cc:1"].file.clone()
        };
        assert_eq!([ask(&[]), ask(&[]), ask(&["x"]), ask(&["x"]), ask(&[])], ["1", "1", "2", "2", "1"]);
        // Another package of clang, and another source at the same place.
        fs::write(versions::stamp_path(&package), "sha256:c").unwrap();
        assert_eq!([ask(&[]), ask(&[])], ["3", "3"]);
        fs::write(versions::stamp_path(&source), "sha256:d").unwrap();
        assert_eq!([ask(&[]), ask(&[])], ["4", "4"]);
        for entry in fs::read_dir(base.join("node")).unwrap().flatten() {
            if entry.path().extension().is_some_and(|kind| kind == "json") {
                fs::write(entry.path(), "{").unwrap();
            }
        }
        assert_eq!([ask(&[]), ask(&[])], ["5", "5"]);
        fs::remove_file(versions::stamp_path(&source)).unwrap();
        assert_eq!([ask(&[]), ask(&[])], ["6", "7"]);
        fs::remove_dir_all(&base).unwrap();
    }
}
