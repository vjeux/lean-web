//! Which modules follow another program's source, under which license, where its notice is, and whether each leads to the files that it was converted from (spec 003 FR14).
//!
//! `xtask/ports.toml` lists each module that does, with the program, its version, the files that it follows and the license that the header of each file names. A module whose text names a source
//! file of a program (`SkScan_AAAPath.cpp`, `cmsgamma.c`, `iccread.rs` in backquotes) and is in no entry is refused, with the entry to write; so is a program without its notice. An entry that says
//! `open` names what is asked of whom or what is not known: it is said, and fails nothing. Tests, `Gen/` and modules that name only the system's headers (`errno.h`) or our own crates
//! (`crates/…/src/…`) follow no program. Which files have no link yet is said and refused nowhere, until the modules that were there on Jan 1 2027 have theirs.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result};
use serde::Deserialize;

use crate::tree::{Finding, Tree};

/// The list.
pub const FILE: &str = "xtask/ports.toml";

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
    /// Directories in which every module has its links: a module there that follows a file without one is refused.
    #[serde(default)]
    pub linked: Vec<String>,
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

/// What stands in front of a revision in the address of a file: GitHub's and GitLab's, googlesource's, and searchfox's.
const BEFORE_A_REVISION: [&str; 6] = ["blob", "tree", "raw", "blame", "+", "rev"];

/// Whether an address leads to this file at a revision that stays: a commit by its hash, or a tag, which has the version of the entry in its name as `VER-2-15-0` has `2-15-0`. What a branch is called has less: `main`, `trunk`, `HEAD`, OpenSSL's `openssl-3.5`, Skia's
/// `chrome/m159`.
fn leads_to(address: &str, file: &str, version: &str) -> bool {
    let parts: Vec<&str> = address.split(['/', '?', '#', '=', ':']).collect();
    let name = file.rsplit('/').next().unwrap_or(file);
    let revision = parts.iter().position(|part| BEFORE_A_REVISION.contains(part)).map(|at| &parts[at + 1..]);
    let Some(revision) = revision.filter(|_| parts.contains(&name)) else { return false };
    let revision =
        revision.strip_prefix(&["refs", "tags"]).unwrap_or(revision).first().copied().unwrap_or_default();
    let is_commit = revision.len() >= 7 && revision.bytes().all(|byte| byte.is_ascii_hexdigit());
    // Each project writes a version in its own way: `release-78-3`, `FIREFOX_162_0_2_RELEASE`.
    let plain = |text: &str| -> String {
        text.chars().map(|c| if ['.', '_'].contains(&c) { '-' } else { c }).collect()
    };
    is_commit || plain(revision).contains(&plain(version))
}

/// The files that a module follows and to which it has no such link.
fn without_links<'a>(text: &str, files: &'a [String], version: &str) -> Vec<&'a str> {
    let ends = |c: char| c.is_whitespace() || "()<>`\",;".contains(c);
    let address = |at: usize| text[at..].split(ends).next().unwrap_or_default().trim_end_matches('.');
    let addresses: Vec<&str> = text.match_indices("https://").map(|(at, _)| address(at)).collect();
    let has_one = |file: &&str| addresses.iter().any(|address| leads_to(address, file, version));
    files.iter().map(String::as_str).filter(|file| !has_one(file)).collect()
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

/// What is wrong with the list and with the modules, and what is open; and, if somebody wants these names, which files have no link.
pub fn check(tree: &Tree, names: bool) -> Result<(Vec<Finding>, Vec<String>)> {
    let ports = Ports::of(tree)?;
    let (mut found, mut open) = (Vec::new(), Vec::new());
    let mut listed: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    // The modules without a link, by the program that they follow, and how many follow one.
    let (mut all_without, mut followed): (BTreeMap<&str, Vec<String>>, usize) = (BTreeMap::new(), 0);
    for port in &ports.ports {
        let what = format!("{} {} ({})", port.program, port.version, port.license);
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
            match tree.files.get(module) {
                None => found.push(Finding::new(FILE, 0, format!("{what}: {module} is no module here"))),
                Some(text) => {
                    let left = without_links(text, files, &port.version);
                    if !left.is_empty() {
                        if ports.linked.iter().any(|place| module.starts_with(place.as_str())) {
                            let message = format!(
                                "it follows {} of {what} without a link to it at a commit or a tag, and `linked` in {FILE} says that every module there has its links (spec 003 FR14)",
                                left.join(", ")
                            );
                            found.push(Finding::new(module, 0, message));
                        }
                        let name = module.split_once("lean/").map_or(&module[..], |(_, name)| name);
                        let of = all_without.entry(&port.program).or_default();
                        of.push(format!("{name} ({})", left.join(", ")));
                    }
                }
            }
            followed += 1;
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
    let count: usize = all_without.values().map(Vec::len).sum();
    if count > 0 {
        open.push(format!(
            "{count} of {followed} modules follow a file of a program without a link to it at a commit or a tag (spec 003 FR14); nothing is refused for that yet, and `cargo xtask files --links` names them"
        ));
        if names {
            let of = |(program, modules): (&str, Vec<String>)| format!("  {program}: {}", modules.join("; "));
            open.extend(all_without.into_iter().map(of));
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
            let (found, open) = check(&Tree::of(files), true).unwrap();
            (found.iter().map(ToString::to_string).collect::<Vec<_>>(), open)
        };
        let (found, _) = of(&[module, system, test]);
        assert!(
            found.len() == 1
                && found[0].contains("\"lib/Raster/Skia/Scan.lean\" = [\"src/core/SkScan_AntiPath.cpp\"]"),
            "{found:?}"
        );
        let good = entry("BSD-3-Clause", "");
        let text = module.1.replace("-/", "https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_AntiPath.cpp -/");
        let linked = (module.0, &text[..]);
        assert_eq!(of(&[linked, system, test, notice, (FILE, &good)]), (vec![], vec![]));
        // Without a link it is said where one is missing.
        let (found, open) = of(&[module, notice, (FILE, &good)]);
        assert!(found.is_empty() && open[0].starts_with("1 of 1 modules"), "{found:?} {open:?}");
        assert_eq!(open[1], "  skia: lib/Raster/Skia/Scan.lean (src/core/SkScan_AntiPath.cpp)");
        let (found, _) = of(&[module, (FILE, &good)]);
        assert!(found.len() == 1 && found[0].contains("its notice"), "{found:?}");
        let copyleft = entry("MPL-2.0", "");
        // By vjeux's word of Jan 1 2027 a license is no reason to refuse: what is converted stays, with its notice and the revision that it was converted from.
        assert_eq!(of(&[linked, system, test, notice, (FILE, &copyleft)]), (vec![], vec![]));
        let asked = entry("MPL-2.0", "open = \"asked vjeux, Jan 1 2027\"\n");
        let (found, open) = of(&[linked, notice, (FILE, &asked)]);
        assert!(
            found.len() == 1 && found[0].contains("nothing open any more") && open.is_empty(),
            "{found:?} {open:?}"
        );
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

    /// spec 003 FR14: in a directory where every module has its links, one that follows a file without a link is refused, also when it links to another file; elsewhere it is only said.
    #[test]
    fn where_modules_have_their_links_one_without_is_refused() {
        let to = "https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/";
        let text = format!("/-! Strokes. {to}src/core/SkStroke.cpp -/\n");
        let notice = ("subprojects/raster/spec-data/skia/m159/LICENSE.md", "# Skia\n");
        let refused = |linked: &str, text: &str, files: &str| {
            let list = format!(
                "{linked}[[port]]\nprogram = \"skia\"\nversion = \"m159\"\nlicense = \"BSD-3-Clause\"\nnotice = \"{}\"\n[port.modules]\n\"lib/Raster/Side.lean\" = [{files}]\n",
                notice.0
            );
            let tree = Tree::of(&[("lib/Raster/Side.lean", text), notice, (FILE, &list)]);
            check(&tree, false).unwrap().0.iter().map(ToString::to_string).collect::<Vec<_>>()
        };
        let (one, two) = ("\"src/core/SkStroke.cpp\"", "\"src/core/SkStroke.cpp\", \"src/core/SkStroke.h\"");
        let here = "linked = [\"lib/Raster/\"]\n";
        assert_eq!(refused(here, &text, one), [""; 0]);
        for (text, files) in [(&text[..], two), ("/-! Strokes. -/\n", one)] {
            let found = refused(here, text, files);
            assert!(found.len() == 1 && found[0].contains("without a link"), "{found:?}");
            assert_eq!(refused("linked = [\"lib/Images/\"]\n", text, files), [""; 0]);
            assert_eq!(refused("", text, files), [""; 0]);
        }
    }

    /// spec 003 FR14: a link leads to the file at a commit, or at a tag that has the entry's version in its name; a branch goes on, and what it has tomorrow nobody has converted.
    #[test]
    fn a_link_leads_to_a_revision_that_stays() {
        let leads = |address: &str, version: &str| leads_to(address, "src/png.c", version);
        for (address, version) in [
            ("https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L120", "1.6.40"),
            ("https://github.com/freetype/freetype/blob/VER-2-15-0/src/png.c", "2-15-0"),
            (
                "https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/image/png.c",
                "162.0.2",
            ),
            (
                "https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/png.c",
                "m159",
            ),
            (
                "https://source.chromium.org/chromium/chromium/src/+/refs/tags/159.0.8154.112:third_party/png.c",
                "159.0.8154.112",
            ),
            (
                "https://searchfox.org/mozilla-central/rev/240969af5975604545e2a230c17bcb3868808f45/image/png.c",
                "162.0.2",
            ),
        ] {
            assert!(leads(address, version), "{address}");
        }
        for (address, version) in [
            ("https://github.com/pnggroup/libpng/blob/master/png.c", "1.6.40"),
            ("https://github.com/pnggroup/libpng/blob/libpng16/png.c", "1.6.40"),
            ("https://github.com/openssl/openssl/blob/openssl-3.5/png.c", "3.5.10"),
            ("https://skia.googlesource.com/skia/+/refs/heads/chrome/m159/src/png.c", "m159"),
            ("https://source.chromium.org/chromium/chromium/src/+/main:third_party/png.c", "159.0.8154.112"),
            ("https://github.com/pnggroup/libpng/blob/v1.6.40/pngread.c", "1.6.40"),
            ("https://github.com/pnggroup/libpng", "1.6.40"),
        ] {
            assert!(!leads(address, version), "{address}");
        }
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
