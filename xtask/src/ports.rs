//! Which modules follow another program's source, under which license, and where its notice is (spec 003 FR14): algorithms come only from programs under BSD, MIT, Apache 2.0, zlib, the
//! FreeType License, the PSF License or the Unicode License, each with its notice in `spec-data/<implementation>/<version>/LICENSE.md`.
//!
//! `xtask/ports.toml` lists each module that does, with the program, its version, the files that it follows and the license that the header of each file names. A module whose text names a source
//! file of a program (`SkScan_AAAPath.cpp`, `cmsgamma.c`, `iccread.rs` in backquotes) and is in no entry is refused, with the entry to write; so is a license that is none of these, and a program
//! without its notice. An entry that says `open` names what is asked of whom: it is said, and fails nothing (Jan 1 2027, files of Firefox under the MPL, which vjeux is asked about). Tests, `Gen/`
//! and modules that name only the system's headers (`errno.h`) or our own crates (`crates/…/src/…`) follow no program.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result};
use serde::Deserialize;

use crate::tree::{Finding, Tree};

/// The list.
pub const FILE: &str = "xtask/ports.toml";

/// The licenses that are named often, so that an entry's own stands beside them: by vjeux's word of Jan 1 2027 a part that is converted into Lean is our own work derived from the program, whatever
/// its license, and stays here with a link to the revision that it was converted from (spec 003 FR14). So nothing is refused for its license any more.
pub const ALLOWED: [&str; 9] = [
    "BSD-2-Clause",
    "BSD-3-Clause",
    "MIT",
    "Apache-2.0",
    "Zlib",
    "FTL",
    "PSF-2.0",
    "Unicode-3.0",
    "Unicode-DFS-2016",
];

/// How a source file ends.
const SOURCES: [&str; 7] = [".cpp", ".cc", ".c", ".rs", ".wuffs", ".mm", ".h"];

/// Headers of the system and of the C library, which every program includes: naming one follows nobody.
const OF_THE_SYSTEM: [&str; 16] = [
    "errno.h",
    "fcntl.h",
    "math.h",
    "pthread.h",
    "semaphore.h",
    "stdio.h",
    "stdlib.h",
    "string.h",
    "sys/stat.h",
    "unistd.h",
    "uchar.h",
    "wingdi.h",
    "stdint.h",
    "stddef.h",
    "limits.h",
    "time.h",
];

/// The list as it is committed: an entry for each program and version, with its modules.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ports {
    #[serde(default, rename = "port")]
    pub ports: Vec<Port>,
    /// Modules that name a source file of a program and follow nothing of it, each with those files and why: a file that a text names as an example, or where a program keeps what the module
    /// says of it.
    #[serde(default)]
    pub mentions: BTreeMap<String, Mention>,
    /// Inputs under a license that may not be followed and that a generator reads, each with what is asked of whom: they are said and fail nothing.
    #[serde(default)]
    pub open_inputs: BTreeMap<String, String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Mention {
    pub files: Vec<String>,
    pub why: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Port {
    /// The program, as `external.toml` names its input.
    pub program: String,
    pub version: String,
    /// The license that the headers of its files name, by its SPDX name.
    pub license: String,
    /// Where its notice is: `spec-data/<implementation>/<version>/LICENSE.md`, of the main project or of a sub-project.
    pub notice: String,
    /// The modules, each with the files of the program that it follows.
    pub modules: BTreeMap<String, Vec<String>>,
    /// What is asked of whom, or who is to write the notice, while the license is none of those that are allowed or the notice is not there, and what is not known while a module has no file; the entry
    /// is said and fails nothing then. One that has nothing wrong any more has to lose the line.
    pub open: Option<String>,
}

impl Ports {
    fn of(tree: &Tree) -> Result<Ports> {
        let Some(text) = tree.files.get(FILE) else { return Ok(Ports::default()) };
        toml::from_str(text).with_context(|| format!("reading {FILE}"))
    }
}

/// The source files of programs that a module names in backquotes.
pub fn named_sources(text: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for piece in text.split('`').skip(1).step_by(2) {
        let word = piece
            .split(|c: char| c.is_whitespace() || matches!(c, ':' | ',' | '(' | ')'))
            .next()
            .unwrap_or_default();
        let is_source = SOURCES.iter().any(|end| word.ends_with(end)) && word.len() > 3;
        let is_ours = word.starts_with("crates/") || word.starts_with("xtask/") || word.contains("://");
        if is_source && !is_ours && !OF_THE_SYSTEM.contains(&word) {
            found.insert(word.to_string());
        }
    }
    found
}

/// Whether a module is looked at: Lean of a library, no test, and nothing that a generator writes.
fn is_looked_at(path: &str) -> bool {
    let name = path.rsplit('/').next().unwrap_or_default().trim_end_matches(".lean");
    path.ends_with(".lean") && !path.contains("/Gen/") && !path.contains("/Test/") && !name.ends_with("Test")
}

/// What is wrong with the list and with the modules, and what is open.
pub fn check(tree: &Tree) -> Result<(Vec<Finding>, Vec<String>)> {
    let ports = Ports::of(tree)?;
    let (mut found, mut open) = (Vec::new(), Vec::new());
    let mut listed: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for port in &ports.ports {
        let what = format!("{} {}", port.program, port.version);
        let mut wrong = Vec::new();
        if !tree.files.contains_key(&port.notice) {
            wrong.push(format!("{what}: its notice {} is not there (spec 003 FR14)", port.notice));
        }
        // Nobody can look such a module up, so somebody has to say what is not known of it.
        let without: Vec<&str> = port
            .modules
            .iter()
            .filter(|(_, files)| files.is_empty())
            .map(|(module, _)| module.as_str())
            .collect();
        if !without.is_empty() {
            wrong.push(format!(
                "{what}: no file is named that {} follows (spec 003 FR14)",
                without.join(", ")
            ));
        }
        match (&port.open, wrong.is_empty()) {
            (Some(asked), false) => {
                open.push(format!("{}: {asked}; {} modules", wrong.join("; "), port.modules.len()))
            }
            (Some(_), true) => found.push(Finding::new(
                FILE,
                0,
                format!("{what} has nothing open any more: its `open` goes"),
            )),
            (None, _) => found.extend(wrong.into_iter().map(|why| Finding::new(FILE, 0, why))),
        }
        for (module, files) in &port.modules {
            if !tree.files.contains_key(module) {
                found.push(Finding::new(FILE, 0, format!("{what}: {module} is no module here")));
            }
            listed.entry(module).or_default().extend(files.iter().map(String::as_str));
        }
    }
    for (module, mention) in &ports.mentions {
        if !tree.files.contains_key(module) {
            found.push(Finding::new(FILE, 0, format!("{module} is no module here, and its mention goes")));
        }
        if mention.why.trim().is_empty() {
            found.push(Finding::new(
                FILE,
                0,
                format!("{module}: a mention says why it follows nothing of these files"),
            ));
        }
        listed.entry(module).or_default().extend(mention.files.iter().map(String::as_str));
    }
    for (path, text) in tree.files.iter().filter(|(path, _)| is_looked_at(path)) {
        let named = named_sources(text);
        let own = listed.get(path.as_str());
        let left: Vec<&String> = named
            .iter()
            .filter(|file| {
                own.is_none_or(|own| {
                    !own.iter().any(|listed| listed.ends_with(file.as_str()) || file.ends_with(listed))
                })
            })
            .collect();
        if !left.is_empty() {
            let files = left.iter().map(|file| format!("\"{file}\"")).collect::<Vec<_>>().join(", ");
            let message = format!(
                "it names source files of a program that no entry of {FILE} has: add `\"{path}\" = [{files}]` to the modules of that program's entry, with its license and notice, or to `[mentions]` with why it follows nothing of them (spec 003 FR14)"
            );
            found.push(Finding::new(path, 0, message));
        }
    }
    Ok((found, open))
}

/// The inputs that the list says are open, with what is asked.
pub fn open_inputs(tree: &Tree) -> Result<BTreeMap<String, String>> {
    Ok(Ports::of(tree)?.open_inputs)
}

/// The inputs of `external.toml` under the LGPL or the GPL, which a generator reads: what it writes is made of their text. Words under the MPL are allowed as data, with their notice (FR14).
pub fn check_inputs(
    tree: &Tree,
    of_generators: &BTreeSet<String>,
    open: &BTreeMap<String, String>,
) -> Vec<Finding> {
    let Some(text) = tree.files.get("external.toml") else { return Vec::new() };
    let Ok(all) = text.parse::<toml::Table>() else { return Vec::new() };
    let mut found = Vec::new();
    for (input, entry) in &all {
        let Some(versions) = entry.get("versions").and_then(toml::Value::as_table) else { continue };
        for (version, own) in versions {
            let license = own.get("license").and_then(toml::Value::as_str).unwrap_or_default();
            // Words of texts under the MPL are allowed as data (FR14's first part), with their notice; the LGPL and the GPL are not.
            let is_copyleft = ["LGPL", "GPL"].iter().any(|word| license.contains(word))
                && !license.contains(" or ")
                && !license.contains(" OR ");
            if is_copyleft && of_generators.contains(input) && !open.contains_key(input) {
                let message = format!(
                    "{input} {version} is under {license}, and a generator reads it: what it writes is made of its text (spec 003 FR14)"
                );
                found.push(Finding::new("external.toml", 0, message));
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR14: a module that names a source file of a program is in an entry of the list, whose license is allowed and whose notice is there; one whose license is not is open where the entry says
    /// so, and refused otherwise. What names the system's headers or our own crates follows nobody, and neither do tests.
    #[test]
    fn what_follows_a_program_is_listed_with_its_license() {
        let module =
            ("lib/Raster/Skia/Scan.lean", "/-! `SkScan::AntiFillPath` (`src/core/SkScan_AntiPath.cpp`) -/\n");
        let system = ("lib/NodeHost/C.lean", "/-! `errno.h` and `crates/notation/src/bulk.rs` -/\n");
        let test = ("lib/Raster/Skia/ScanTest.lean", "/-! `SkScan.cpp` -/\n");
        let notice = ("subprojects/raster/spec-data/skia/m159/LICENSE.md", "# Skia\n");
        let entry = |license: &str, open: &str| {
            format!(
                "[[port]]\nprogram = \"skia\"\nversion = \"m159\"\nlicense = \"{license}\"\nnotice = \"subprojects/raster/spec-data/skia/m159/LICENSE.md\"\n{open}[port.modules]\n\"lib/Raster/Skia/Scan.lean\" = [\"src/core/SkScan_AntiPath.cpp\"]\n"
            )
        };
        let of = |files: &[(&str, &str)]| {
            let (found, open) = check(&Tree::of(files)).unwrap();
            (found.iter().map(ToString::to_string).collect::<Vec<_>>(), open)
        };
        let (found, _) = of(&[module, system, test]);
        assert!(
            found.len() == 1
                && found[0].contains("\"lib/Raster/Skia/Scan.lean\" = [\"src/core/SkScan_AntiPath.cpp\"]"),
            "{found:?}"
        );
        let good = entry("BSD-3-Clause", "");
        assert_eq!(of(&[module, system, test, notice, (FILE, &good)]), (vec![], vec![]));
        let (found, _) = of(&[module, (FILE, &good)]);
        assert!(found.len() == 1 && found[0].contains("its notice"), "{found:?}");
        let copyleft = entry("MPL-2.0", "");
        let (found, _) = of(&[module, notice, (FILE, &copyleft)]);
        assert!(found.len() == 1 && found[0].contains("is under MPL-2.0, and only"), "{found:?}");
        let asked = entry("MPL-2.0", "open = \"asked vjeux, Jan 1 2027\"\n");
        let (found, open) = of(&[module, notice, (FILE, &asked)]);
        assert!(found.is_empty() && open.len() == 1 && open[0].contains("asked vjeux"), "{found:?} {open:?}");
        // What is open is so while something is wrong; a notice that is missing is as open as a license.
        let (found, open) = of(&[module, (FILE, &entry("BSD-3-Clause", "open = \"raster writes it\"\n"))]);
        assert!(found.is_empty() && open[0].contains("its notice"), "{found:?} {open:?}");
        let (found, _) =
            of(&[module, notice, (FILE, &entry("BSD-3-Clause", "open = \"raster writes it\"\n"))]);
        assert!(found.len() == 1 && found[0].contains("nothing open any more"), "{found:?}");
        assert!(named_sources("`SkScan.cpp`, `a.rs:12`, and `errno.h`").len() == 2);
        // Of a module that follows a program by nobody knows which file the entry says so, or it is refused.
        let plain = ("lib/Raster/Skia/Scan.lean", "/-! As Skia has it. -/\n");
        let unknown =
            |open: &str| entry("BSD-3-Clause", open).replace("[\"src/core/SkScan_AntiPath.cpp\"]", "[]");
        let (found, _) = of(&[plain, notice, (FILE, &unknown(""))]);
        assert!(found.len() == 1 && found[0].contains("no file is named that lib/Raster"), "{found:?}");
        let (found, open) = of(&[plain, notice, (FILE, &unknown("open = \"it is not recorded\"\n"))]);
        assert!(found.is_empty() && open.len() == 1 && open[0].contains("it is not recorded"), "{found:?}");
        // A module that only names a file says so, and why.
        let mention = format!(
            "[mentions.\"lib/Raster/Skia/Scan.lean\"]\nfiles = [\"src/core/SkScan_AntiPath.cpp\"]\nwhy = \"{}\"\n",
            "as an example"
        );
        assert_eq!(of(&[module, (FILE, &mention)]).0, [""; 0]);
        let (found, _) = of(&[module, (FILE, &mention.replace("as an example", ""))]);
        assert!(found.len() == 1 && found[0].contains("says why"), "{found:?}");
    }

    /// spec 003 FR14: an input under a license that may not be followed and that a generator reads is refused; one that may be taken under another license beside it is not.
    #[test]
    fn a_generator_reads_no_copyleft() {
        let toml = "[a]\nused-by = [\"gen\"]\n[a.versions.\"1\"]\nlicense = \"LGPL-2.1\"\n\n[b]\n[b.versions.\"1\"]\nlicense = \"FTL or GPL-2.0-or-later\"\n\n[c]\n[c.versions.\"1\"]\nlicense = \"MPL-2.0\"\n";
        let tree = Tree::of(&[("external.toml", toml)]);
        let of = |names: &[&str]| {
            check_inputs(&tree, &names.iter().map(ToString::to_string).collect(), &BTreeMap::new())
        };
        assert_eq!(of(&["a"]).len(), 1);
        assert!(of(&["b"]).is_empty() && of(&["c"]).is_empty() && of(&[]).is_empty());
        let asked = [("a".to_string(), "asked vjeux".to_string())].into();
        assert!(check_inputs(&tree, &["a".to_string()].into(), &asked).is_empty());
    }
}
