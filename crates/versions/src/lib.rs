#![forbid(unsafe_code)]
//! Every upstream input, its versions, and the version sets that pick one of each (spec 003 FR7,
//! FR12). This is the one place that answers "which version of this input, and where is it": no
//! tool reads `external.toml` or `versions.toml` by itself.
//!
//! ```no_run
//! # fn main() -> anyhow::Result<()> {
//! let versions = versions::Versions::load(std::path::Path::new("."))?;
//! let latest = versions.set("latest")?;
//! let spec = latest.directory("ecma262")?.join("spec.html");
//! # Ok(())
//! # }
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use serde::Deserialize;

/// The set that every command uses unless told otherwise (spec 003 FR12).
pub const DEFAULT_SET: &str = "latest";

/// `external.toml` and `versions.toml`, read and checked against each other.
#[derive(Clone, Debug)]
pub struct Versions {
    root: PathBuf,
    inputs: BTreeMap<String, Input>,
    sets: BTreeMap<String, Picks>,
}

/// A set of `versions.toml`.
#[derive(Clone, Debug, Default, Deserialize)]
struct Picks {
    /// The versions that the profiles have where that is another one: an engine brings its own Unicode, and answers by
    /// it until its next release does. Where the engines bring different ones, all of them.
    #[serde(default)]
    profiles: BTreeMap<String, Own>,
    #[serde(flatten)]
    inputs: BTreeMap<String, String>,
}

/// The version of an input that all engines of a set bring, or one for each that brings another one.
#[derive(Clone, Debug, Deserialize)]
#[serde(untagged)]
enum Own {
    One(String),
    Several(Vec<String>),
}

impl Own {
    fn all(&self) -> &[String] {
        match self {
            Own::One(version) => std::slice::from_ref(version),
            Own::Several(versions) => versions,
        }
    }
}

/// One upstream input: a table of `external.toml`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Input {
    pub title: String,
    /// The `cargo xtask` command lines that read it. `fetch` brings the inputs of the commands
    /// that exist.
    #[serde(default)]
    pub used_by: Vec<String>,
    /// `people`, for a text that nobody but people read: `fetch` brings it when it is named.
    pub read_by: Option<String>,
    /// How long its server keeps a version, when that is not for good. Then a version may be gone, and what uses
    /// it says that it goes without.
    pub kept_for: Option<String>,
    /// What a text names as a part of it and is not in the version's directory, and why: `examples/*`.
    #[serde(default)]
    pub without: BTreeMap<String, String>,
    pub latest: Latest,
    pub versions: BTreeMap<String, Version>,
}

/// How to find an input's newest published version: a listing, and what a version looks like in it.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case", untagged)]
pub enum Latest {
    /// A web page; the newest version is the greatest that `pattern` matches.
    Page { page: String, pattern: String },
    /// The tags of a git repository; the same.
    Tags { tags: String, pattern: String },
    /// An input without releases: the newest commit of a git repository, on its main branch or on the one named.
    Head { head: String, branch: Option<String> },
    /// An input that never changes, and why: a new edition of it is another input.
    Fixed { fixed: String },
}

/// One version of an input: where it comes from and how to know it is the right one.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Version {
    /// A git repository; `commit` is the commit.
    pub git: Option<String>,
    pub commit: Option<String>,
    /// The parts of the repository to take; all of it without any.
    #[serde(default)]
    pub paths: Vec<String>,
    /// Files to download, by the name each gets in the version's directory.
    #[serde(default)]
    pub files: BTreeMap<String, String>,
    /// Archives (`tar`, compressed or not, or `zip`) to download, by the directory each is unpacked in.
    #[serde(default)]
    pub archives: BTreeMap<String, String>,
    /// Where a person gets it, when nothing can be downloaded: it is sold, or handed out by a form. Then `files` has the hash of each file in the
    /// place of its address, `sha256:…`.
    pub by_hand: Option<String>,
    /// The SHA-256 of what is in the version's directory, as `cargo xtask fetch` computes it.
    pub hash: String,
    pub license: String,
}

/// One version of every input.
#[derive(Clone, Copy, Debug)]
pub struct VersionSet<'a> {
    versions: &'a Versions,
    pub name: &'a str,
    picks: &'a Picks,
}

impl Versions {
    /// Read both files at the root of the checkout.
    pub fn load(root: &Path) -> Result<Versions> {
        let read =
            |name: &str| asked::known::read(root.join(name)).with_context(|| format!("reading {name}"));
        Versions::parse(root, &read("external.toml")?, &read("versions.toml")?)
    }

    /// Read both files from their text.
    pub fn parse(root: &Path, external: &str, sets: &str) -> Result<Versions> {
        let inputs = toml::from_str(external).context("reading external.toml")?;
        let sets = toml::from_str(sets).context("reading versions.toml")?;
        let versions = Versions { root: root.to_path_buf(), inputs, sets };
        versions.check()?;
        Ok(versions)
    }

    fn check(&self) -> Result<()> {
        for (name, input) in &self.inputs {
            ensure!(is_plain(name), "external.toml: `{name}` cannot be a directory name");
            match &input.read_by {
                None => ensure!(!input.used_by.is_empty(), "external.toml: {name} is used by no command"),
                Some(who) => ensure!(
                    who == "people" && input.used_by.is_empty(),
                    "external.toml: {name} is `read-by = \"people\"`, or `used-by` commands"
                ),
            }
            if let Latest::Fixed { fixed } = &input.latest {
                ensure!(!fixed.trim().is_empty(), "external.toml: {name} is fixed, and does not say why");
            }
            for (part, why) in &input.without {
                ensure!(
                    !why.trim().is_empty(),
                    "external.toml: {name} is without `{part}`, and does not say why"
                );
            }
            ensure!(!input.versions.is_empty(), "external.toml: {name} has no version");
            for (version, pin) in &input.versions {
                ensure!(is_plain(version), "external.toml: {name} `{version}` cannot be a directory name");
                pin.check().with_context(|| format!("external.toml: {name} {version}"))?;
            }
        }
        ensure!(
            self.sets.contains_key(DEFAULT_SET),
            "versions.toml has no set `{DEFAULT_SET}` (spec 003 FR12)"
        );
        for (set, picks) in &self.sets {
            for (input, own) in &picks.profiles {
                let all = own.all();
                // Two engines can bring the same one, and then each has its place in the list; but a list of one version alone is none.
                let is_list = matches!(own, Own::Several(_));
                let several = all.iter().collect::<BTreeSet<_>>().len();
                ensure!(
                    several > usize::from(is_list),
                    "versions.toml: the profiles of {set} have {input} in no version, or a list where one is enough"
                );
            }
            let of_profiles =
                picks.profiles.iter().flat_map(|(input, own)| own.all().iter().map(move |one| (input, one)));
            for (input, version) in picks.inputs.iter().chain(of_profiles) {
                let known = self.inputs.get(input).is_some_and(|i| i.versions.contains_key(version));
                ensure!(
                    known,
                    "versions.toml: {set} picks {input} {version}, which external.toml does not have"
                );
            }
            for input in self.inputs.keys() {
                ensure!(picks.inputs.contains_key(input), "versions.toml: {set} picks no version of {input}");
            }
        }
        Ok(())
    }

    /// All of them: whoever asks for that sees each new pin.
    pub fn inputs(&self) -> impl Iterator<Item = (&str, &Input)> {
        asked::note("pins");
        self.inputs.iter().map(|(name, input)| (name.as_str(), input))
    }

    pub fn sets(&self) -> impl Iterator<Item = VersionSet<'_>> {
        asked::note("pins");
        self.all_sets()
    }

    fn all_sets(&self) -> impl Iterator<Item = VersionSet<'_>> {
        self.sets.iter().map(|(name, picks)| VersionSet { versions: self, name, picks })
    }

    pub fn set(&self, name: &str) -> Result<VersionSet<'_>> {
        self.all_sets().find(|s| s.name == name).with_context(|| {
            let names: Vec<&str> = self.sets.keys().map(String::as_str).collect();
            format!("no version set `{name}` in versions.toml; there is {}", names.join(", "))
        })
    }

    /// Every version of an input that `external.toml` keeps, whatever the sets pick, with where it is
    /// after `cargo xtask fetch`: for what works on all of them, such as the transcribed editions. One that is not there is given too, for not
    /// all of them are needed; one that is there and is not what is pinned is an error.
    pub fn every(&self, input: &str) -> Result<Vec<(&str, PathBuf)>> {
        asks_for(input);
        let found =
            self.inputs.get(input).with_context(|| format!("external.toml has no input `{input}`"))?;
        let of = |version: &String| -> Result<PathBuf> {
            Ok(self.if_there(input, version)?.unwrap_or(self.directory(input, version)))
        };
        found.versions.keys().map(|version| Ok((version.as_str(), of(version)?))).collect()
    }

    /// A number for what a reader asks for with `pin <input>`: what is pinned of an input in any version, and which of these each set has. Without a name it is for `pins`, all of this of every input. What is
    /// there of one is another question, `input <name> <version>`: machines have others.
    pub fn number_of(&self, input: Option<&str>) -> u64 {
        let is_asked = |name: &str| input.is_none_or(|input| input == name);
        let mut all: Vec<String> = Vec::new();
        for (name, own) in self.inputs.iter().filter(|(name, _)| is_asked(name)) {
            all.push(format!("{name} {own:?}"));
        }
        for (set, Picks { profiles, inputs }) in &self.sets {
            for (name, version) in inputs.iter().filter(|(name, _)| is_asked(name)) {
                all.push(format!("{set} {name} {version} {:?}", profiles.get(name)));
            }
        }
        asked::number_of(&all)
    }

    /// Where a version is, for whoever can do without one that has not been fetched: none then, and an error when what is there is something
    /// else than what is pinned. Of a text that nobody can fetch (`by-hand`) an older copy counts as none: nobody who has it is stopped by a
    /// newer pin.
    pub fn if_there(&self, input: &str, version: &str) -> Result<Option<PathBuf>> {
        match self.fetched(input, version) {
            Err(_) if self.is_by_hand(input, version) => Ok(None),
            fetched => self.directory(input, version).is_dir().then_some(fetched).transpose(),
        }
    }

    fn is_by_hand(&self, input: &str, version: &str) -> bool {
        let pin = self.inputs.get(input).and_then(|found| found.versions.get(version));
        pin.is_some_and(|pin| pin.by_hand.is_some())
    }

    /// Whether an input may be missing where it is asked for with others: its server does not keep its versions, or each person gets a copy of
    /// their own. Whoever goes without it says so.
    pub fn may_be_gone(&self, input: &str) -> bool {
        asks_for(input);
        self.inputs.get(input).is_some_and(|found| {
            found.kept_for.is_some() || found.versions.values().any(|pin| pin.by_hand.is_some())
        })
    }

    /// Where a version of an input is after `cargo xtask fetch`: `external/<input>/<version>`. A pin can get more files under the same version, and then two commits mean two trees by one name. So
    /// where another tree has that place, one with the hash that is pinned here is taken from beside it (`beside`).
    pub fn directory(&self, input: &str, version: &str) -> PathBuf {
        asks_for(input);
        let place = asked::place(self.root.join("external").join(input).join(version));
        let pin = self.inputs.get(input).and_then(|found| found.versions.get(version));
        let is_of = |directory: &Path, pin: &Version| stamp(directory).is_some_and(|hash| hash == pin.hash);
        match pin {
            Some(pin) if !is_of(&place, pin) => {
                Some(beside(&place, &pin.hash)).filter(|own| is_of(own, pin)).unwrap_or(place)
            }
            _ => place,
        }
    }

    /// Where `fetch` puts a version, whatever is there.
    pub fn own_place(&self, input: &str, version: &str) -> PathBuf {
        self.root.join("external").join(input).join(version)
    }

    /// The same for whoever reads it: an error when it has not been fetched, and when what is there is something else than what is pinned.
    /// A pin can change under the same version, when files are added to it, and then the old copy is still there.
    pub fn fetched(&self, input: &str, version: &str) -> Result<PathBuf> {
        asks_for(input);
        asked::note(&format!("input {input} {version}"));
        let pin = self.inputs.get(input).and_then(|found| found.versions.get(version));
        let pin = pin.with_context(|| format!("external.toml has no version {version} of `{input}`"))?;
        let directory = self.directory(input, version);
        ensure!(directory.is_dir(), "{input} {version} is not fetched; {}", to_get(input, pin));
        ensure!(
            stamp(&directory).is_some_and(|hash| hash == pin.hash),
            "{input} {version} is here, but not as external.toml pins it; {}",
            to_get(input, pin)
        );
        Ok(directory)
    }
}

/// Say that a reader of texts asks for an input (`Versions::number_of`).
fn asks_for(input: &str) {
    asked::note(&format!("pin {input}"));
}

/// What to do to have a version of an input.
pub fn to_get(input: &str, pin: &Version) -> String {
    match &pin.by_hand {
        None => format!("run `cargo xtask fetch {input}`"),
        Some(page) => {
            format!("get your own copy from {page}, and run `cargo xtask fetch {input} --from <file>`")
        }
    }
}

/// Where a tree of a version is while another one has the place `external/<input>/<version>`, for checkouts that share `external/` are at many commits: `external/.others/<input>/<hash>/<version>`,
/// with its hash beside it like any other. Its directory is called by the version there too, for that is how readers know which one they have.
pub fn beside(place: &Path, hash: &str) -> PathBuf {
    let name = |path: Option<&Path>| path.and_then(Path::file_name).unwrap_or_default().to_os_string();
    let external = place.parent().and_then(Path::parent).unwrap_or(Path::new(""));
    let hash = hash.trim_start_matches("sha256:");
    external.join(OTHERS).join(name(place.parent())).join(hash).join(name(Some(place)))
}

/// The directory of these, in `external/`.
const OTHERS: &str = ".others";

/// The file beside a version's directory that has the hash of what was brought there.
pub fn stamp_path(directory: &Path) -> PathBuf {
    let mut name = directory.file_name().unwrap_or_default().to_os_string();
    name.push(".sha256");
    directory.with_file_name(name)
}

/// The hash of what was brought to a version's directory; none if nobody has looked.
pub fn stamp(directory: &Path) -> Option<String> {
    let hash = std::fs::read_to_string(stamp_path(directory)).ok()?;
    directory.is_dir().then(|| hash.trim().to_string())
}

impl<'a> VersionSet<'a> {
    /// The version of `input` this set picks.
    pub fn version(&self, input: &str) -> Result<&'a str> {
        asks_for(input);
        let version = self.picks.inputs.get(input);
        version.map(String::as_str).with_context(|| format!("external.toml has no input `{input}`"))
    }

    /// The version of `input` that the profiles of this set have: the set's own, or the one that the engines bring
    /// (`[<set>.profiles]`). An error where they bring different ones: then there is no version of all profiles.
    pub fn version_of_profiles(&self, input: &str) -> Result<&'a str> {
        match self.versions_of_profiles(input)?[..] {
            [one] => Ok(one),
            _ => bail!("the engines bring several versions of {input}, and no one is that of all profiles"),
        }
    }

    /// The same where the engines can bring different ones: all of them.
    pub fn versions_of_profiles(&self, input: &str) -> Result<Vec<&'a str>> {
        asks_for(input);
        match self.picks.profiles.get(input) {
            None => Ok(vec![self.version(input)?]),
            Some(own) => Ok(own.all().iter().map(String::as_str).collect()),
        }
    }

    /// Where the set's version is after `cargo xtask fetch`. An error if it is not there as it is pinned.
    pub fn directory(&self, input: &str) -> Result<PathBuf> {
        self.versions.fetched(input, self.version(input)?)
    }

    /// The same for whoever can do without it: none when it has not been fetched.
    pub fn if_there(&self, input: &str) -> Result<Option<PathBuf>> {
        self.versions.if_there(input, self.version(input)?)
    }

    /// Where the profiles' version is.
    pub fn directory_of_profiles(&self, input: &str) -> Result<PathBuf> {
        self.versions.fetched(input, self.version_of_profiles(input)?)
    }

    /// The versions of the profiles that are not the set's own, each once, in the order of the engines that bring them.
    pub fn other_versions_of_profiles(&self, input: &str) -> Result<Vec<&'a str>> {
        let own = self.version(input)?;
        let mut seen = BTreeSet::from([own]);
        let all = self.versions_of_profiles(input)?.into_iter();
        Ok(all.filter(|version| seen.insert(version)).collect())
    }

    /// Where these are.
    pub fn others_of_profiles(&self, input: &str) -> Result<Vec<PathBuf>> {
        let others = self.other_versions_of_profiles(input)?.into_iter();
        others.map(|version| self.versions.fetched(input, version)).collect()
    }

    /// Every input with the version this set picks, and with those that its profiles have where these are others, each once.
    pub fn picks(&self) -> impl Iterator<Item = (&'a str, &'a str, &'a Version)> {
        asked::note("pins");
        let Picks { inputs: own, profiles } = self.picks;
        let of_profiles =
            profiles.iter().flat_map(|(input, own)| own.all().iter().map(move |one| (input, one)));
        let others: BTreeSet<_> =
            of_profiles.filter(|(input, version)| own.get(*input) != Some(*version)).collect();
        self.pins(own.iter().chain(others))
    }

    /// Every input once, with the version this set picks for itself.
    pub fn own(&self) -> impl Iterator<Item = (&'a str, &'a str, &'a Version)> {
        asked::note("pins");
        self.pins(self.picks.inputs.iter())
    }

    fn pins(
        &self,
        picked: impl Iterator<Item = (&'a String, &'a String)>,
    ) -> impl Iterator<Item = (&'a str, &'a str, &'a Version)> {
        let inputs = &self.versions.inputs;
        picked
            .map(move |(input, version)| (input.as_str(), version.as_str(), &inputs[input].versions[version]))
    }
}

impl Version {
    /// The address of each file; none of a text that a person gets, for which `files` has hashes.
    pub fn addresses(&self) -> impl Iterator<Item = &String> {
        self.files.values().filter(|_| self.by_hand.is_none())
    }

    fn check(&self) -> Result<()> {
        match (&self.git, &self.commit) {
            (Some(_), Some(commit)) => ensure!(is_hex(commit, 40), "`{commit}` is not a full commit hash"),
            (None, None) => ensure!(self.paths.is_empty(), "`paths` without `git`"),
            _ => bail!("`git` and `commit` go together"),
        }
        let sources = usize::from(self.git.is_some()) + self.files.len() + self.archives.len();
        ensure!(sources > 0, "nothing to fetch: no `git`, `files` or `archives`");
        let mut names = self.files.keys().chain(self.archives.keys());
        ensure!(names.all(|name| is_plain(name)), "the name of a file or an archive is one path component");
        let is_hash = |text: &str| text.strip_prefix("sha256:").is_some_and(|hash| is_hex(hash, 64));
        if self.by_hand.is_some() {
            ensure!(
                self.git.is_none() && self.archives.is_empty(),
                "with `by-hand`, `files` has what there is"
            );
        }
        let of_files = self.files.values().filter(|_| self.by_hand.is_none());
        for url in self.git.iter().chain(of_files).chain(self.archives.values()).chain(&self.by_hand) {
            ensure!(url.starts_with("https://"), "`{url}` is not an https address");
        }
        for hash in self.files.values().filter(|_| self.by_hand.is_some()).chain([&self.hash]) {
            ensure!(is_hash(hash), "`{hash}` is not `sha256:` and 64 hex digits");
        }
        ensure!(!self.license.trim().is_empty(), "no license");
        Ok(())
    }
}

fn is_hex(text: &str, length: usize) -> bool {
    text.len() == length && text.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// One path component, without surprises on any system.
fn is_plain(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('.')
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
}

#[cfg(test)]
mod tests {
    use super::*;

    const EXTERNAL: &str = r#"
        [spec]
        title = "A spec"
        used-by = ["gen"]
        latest = { tags = "https://example.com/spec", pattern = "refs/tags/es{version}" }
        [spec.versions.es2026]
        git = "https://example.com/spec"
        commit = "0123456789012345678901234567890123456789"
        hash = "sha256:0123456789012345678901234567890123456789012345678901234567890123"
        license = "MIT"
        [spec.versions.es2025]
        files = { "spec.html" = "https://example.com/2025.html" }
        hash = "sha256:0123456789012345678901234567890123456789012345678901234567890123"
        license = "MIT"
    "#;
    const SETS: &str = "latest = { spec = \"es2026\" }\nold = { spec = \"es2025\" }\n";

    fn parse(external: &str, sets: &str) -> Result<Versions> {
        Versions::parse(Path::new("/checkout"), external, sets)
    }

    /// spec 003 FR12, FR16: `latest` always exists, in this repository's files and by rule.
    #[test]
    fn versions_toml_has_latest() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let versions = Versions::load(&root).unwrap();
        assert_eq!(versions.set(DEFAULT_SET).unwrap().name, "latest");
        assert!(parse(EXTERNAL, "old = { spec = \"es2025\" }").is_err());
    }

    /// spec 003 FR12, FR16: a set picks one version of every input, and only versions that are listed.
    #[test]
    fn sets_pick_every_input() {
        let versions = parse(EXTERNAL, SETS).unwrap();
        assert_eq!(versions.set("latest").unwrap().version("spec").unwrap(), "es2026");
        assert_eq!(versions.set("old").unwrap().version("spec").unwrap(), "es2025");
        assert!(versions.set("older").is_err());
        for sets in
            ["latest = {}", "latest = { spec = \"es2024\" }", "latest = { spec = \"es2026\", x = \"1\" }"]
        {
            assert!(parse(EXTERNAL, sets).is_err(), "`{sets}` was accepted");
        }
    }

    /// spec 003 FR7, FR16: an input can be a text that people read and no command does, and one that never changes.
    #[test]
    fn texts_are_for_people_and_can_be_fixed() {
        let external = EXTERNAL.replace("used-by = [\"gen\"]", "read-by = \"people\"");
        let tags = "{ tags = \"https://example.com/spec\", pattern = \"refs/tags/es{version}\" }";
        let versions =
            parse(&external.replace(tags, "{ fixed = \"an RFC does not change\" }"), SETS).unwrap();
        let (_, spec) = versions.inputs().next().unwrap();
        assert!(spec.used_by.is_empty() && spec.read_by.as_deref() == Some("people"));
        assert!(matches!(&spec.latest, Latest::Fixed { fixed } if fixed == "an RFC does not change"));
        // A text that a branch of a repository publishes (`gh-pages`) is as new as that branch.
        let versions = parse(
            &external.replace(tags, "{ head = \"https://example.com/spec\", branch = \"gh-pages\" }"),
            SETS,
        );
        let versions = versions.unwrap();
        let (_, spec) = versions.inputs().next().unwrap();
        assert!(matches!(&spec.latest, Latest::Head { branch: Some(branch), .. } if branch == "gh-pages"));
    }

    /// spec 003 FR12, FR16: a set has one version of an input, and can have another one for the profiles, whose engines
    /// bring their own; both are fetched.
    #[test]
    fn profiles_have_versions_of_their_own() {
        let versions =
            parse(EXTERNAL, "[latest]\nspec = \"es2026\"\n[latest.profiles]\nspec = \"es2025\"\n").unwrap();
        let set = versions.set("latest").unwrap();
        assert_eq!(
            (set.version("spec").unwrap(), set.version_of_profiles("spec").unwrap()),
            ("es2026", "es2025")
        );
        let picked: Vec<_> = set.picks().map(|(input, version, _)| (input, version)).collect();
        assert_eq!(picked, [("spec", "es2026"), ("spec", "es2025")]);
        // Who reads a text once, to count it for example, takes the set's own.
        let own: Vec<_> = set.own().map(|(input, version, _)| (input, version)).collect();
        assert_eq!(own, [("spec", "es2026")]);
        let same = parse(EXTERNAL, SETS).unwrap();
        assert_eq!(same.set("latest").unwrap().version_of_profiles("spec").unwrap(), "es2026");
        assert_eq!(same.set("latest").unwrap().picks().count(), 1);
        for profiles in ["spec = \"es2024\"", "other = \"es2025\""] {
            let sets = format!("[latest]\nspec = \"es2026\"\n[latest.profiles]\n{profiles}\n");
            assert!(parse(EXTERNAL, &sets).is_err(), "`{profiles}` was accepted");
        }
    }

    /// spec 003 FR12, FR7: where each engine brings another version, a set names them all, and all are fetched; then no version is that of all profiles.
    #[test]
    fn engines_can_bring_different_versions() {
        let several = "[latest]\nspec = \"es2026\"\n[latest.profiles]\nspec = [\"es2026\", \"es2025\"]\n";
        let versions = parse(EXTERNAL, several).unwrap();
        let set = versions.set("latest").unwrap();
        assert!(set.version_of_profiles("spec").is_err());
        assert_eq!(set.versions_of_profiles("spec").unwrap(), ["es2026", "es2025"]);
        let picked: Vec<_> = set.picks().map(|(input, version, _)| (input, version)).collect();
        assert_eq!(picked, [("spec", "es2026"), ("spec", "es2025")]);
        // Two of three can bring the same one, which is fetched once.
        let shared = several.replace("\"es2025\"]", "\"es2025\", \"es2025\"]");
        let versions = parse(EXTERNAL, &shared).unwrap();
        let set = versions.set("latest").unwrap();
        assert_eq!(set.versions_of_profiles("spec").unwrap(), ["es2026", "es2025", "es2025"]);
        assert_eq!(set.other_versions_of_profiles("spec").unwrap(), ["es2025"]);
        assert_eq!(set.picks().count(), 2);
        let none =
            ["spec = \"es2024\"", "other = \"es2025\"", "spec = []", "spec = [\"es2025\", \"es2024\"]"];
        for profiles in none.into_iter().chain(["spec = [\"es2025\", \"es2025\"]"]) {
            let sets = format!("[latest]\nspec = \"es2026\"\n[latest.profiles]\n{profiles}\n");
            assert!(parse(EXTERNAL, &sets).is_err(), "`{profiles}` was accepted");
        }
    }

    /// spec 003 FR7, FR16: every version says where it comes from, its exact commit or address, its hash
    /// and its license.
    #[test]
    fn incomplete_pins_are_refused() {
        assert!(parse(EXTERNAL, SETS).is_ok());
        for (from, to) in [
            ("license = \"MIT\"", ""),
            ("license = \"MIT\"", "license = \"\""),
            ("commit = \"0123456789012345678901234567890123456789\"", ""),
            ("commit = \"0123456789", "commit = \"main"),
            ("sha256:0123", "sha256:"),
            ("https://example.com/2025.html", "http://example.com/2025.html"),
            ("\"spec.html\"", "\"../spec.html\""),
            ("used-by = [\"gen\"]", "used-by = []"),
            ("used-by = [\"gen\"]", "read-by = \"nobody\""),
            ("used-by = [\"gen\"]", "used-by = [\"gen\"]\nread-by = \"people\""),
            (
                "{ tags = \"https://example.com/spec\", pattern = \"refs/tags/es{version}\" }",
                "{ fixed = \" \" }",
            ),
            ("title =", "titel ="),
            ("used-by = [\"gen\"]", "used-by = [\"gen\"]\nwithout = { \"a.html\" = \"\" }"),
        ] {
            assert!(EXTERNAL.contains(from), "no `{from}`");
            assert!(parse(&EXTERNAL.replacen(from, to, 1), SETS).is_err(), "`{from}` → `{to}` was accepted");
        }
    }

    /// spec 003 FR7: of a text that nobody can fetch the pin says where a person gets it, and the hash of each file in the place of its address.
    #[test]
    fn a_text_can_be_for_each_person_to_get() {
        let hash = format!("sha256:{}", "a".repeat(64));
        let by_hand = "by-hand = \"https://example.com/shop\"\n        files = { \"spec.html\" = ";
        let fetched = "files = { \"spec.html\" = \"https://example.com/2025.html\"";
        let of = |from: &str, to: &str| parse(&EXTERNAL.replacen(from, to, 1), SETS);
        let versions = of(fetched, &format!("{by_hand}\"{hash}\"")).unwrap();
        let missing = versions.set("old").unwrap().directory("spec").unwrap_err().to_string();
        assert!(
            missing.contains("https://example.com/shop") && missing.contains("fetch spec --from <file>"),
            "{missing}"
        );
        assert!(of(fetched, &format!("{by_hand}\"https://example.com/2025.html\"")).is_err());
        assert!(of(fetched, &format!("files = {{ \"spec.html\" = \"{hash}\"")).is_err());
        assert!(of(fetched, &format!("{}\"{hash}\"", by_hand.replace("https", "http"))).is_err());
        assert!(of("commit =", "by-hand = \"https://example.com/shop\"\n        commit =").is_err());
        assert!(versions.may_be_gone("spec") && !parse(EXTERNAL, SETS).unwrap().may_be_gone("spec"));

        // A copy of what was pinned before is none, and no error for whoever can do without it. Of what `fetch` brings it is one.
        let root = std::env::temp_dir().join(format!("versions-by-hand-{}", std::process::id()));
        for (pin, is_error) in [(format!("{by_hand}\"{hash}\""), false), (fetched.to_string(), true)] {
            let external = EXTERNAL.replacen(fetched, &pin, 1);
            let versions = Versions::parse(&root, &external, SETS).unwrap();
            let there = versions.directory("spec", "es2025");
            std::fs::create_dir_all(&there).unwrap();
            std::fs::write(stamp_path(&there), &hash).unwrap();
            assert_eq!(versions.if_there("spec", "es2025").is_err(), is_error);
            assert!(
                versions
                    .fetched("spec", "es2025")
                    .unwrap_err()
                    .to_string()
                    .contains("not as external.toml pins it")
            );
            std::fs::write(
                stamp_path(&there),
                format!("sha256:{}\n", "0123456789".repeat(7).get(..64).unwrap()),
            )
            .unwrap();
            assert_eq!(versions.if_there("spec", "es2025").unwrap(), Some(there));
            std::fs::remove_dir_all(&root).unwrap();
            assert_eq!(versions.if_there("spec", "es2025").unwrap(), None);
        }
    }

    /// spec 003 FR7: a version is in `external/<input>/<version>/`, and using one that was not
    /// fetched says how to fetch it.
    #[test]
    fn versions_have_directories() {
        let versions = parse(EXTERNAL, SETS).unwrap();
        assert_eq!(versions.directory("spec", "es2025"), Path::new("/checkout/external/spec/es2025"));
        let every: Vec<_> = versions.every("spec").unwrap().into_iter().map(|(version, _)| version).collect();
        assert_eq!(every, ["es2025", "es2026"]);
        assert!(versions.every("other").is_err());
        let missing = versions.set("latest").unwrap().directory("spec").unwrap_err().to_string();
        assert!(missing.contains("cargo xtask fetch spec"), "{missing}");
    }

    /// spec 003 FR7: nobody reads what is something else than what is pinned, or what nobody has looked at. The same version can be pinned
    /// again with more files, and the old copy stays until it is fetched.
    #[test]
    fn what_is_read_is_what_is_pinned() {
        let root = std::env::temp_dir().join(format!("lean-web-versions-{}", std::process::id()));
        let versions = Versions::parse(&root, EXTERNAL, SETS).unwrap();
        let read = || versions.set("latest").unwrap().directory("spec").map_err(|why| why.to_string());
        assert!(read().unwrap_err().contains("is not fetched"));
        assert_eq!(versions.set("latest").unwrap().if_there("spec").unwrap(), None);
        let directory = versions.directory("spec", "es2026");
        std::fs::create_dir_all(&directory).unwrap();
        let pinned = &versions.inputs().next().unwrap().1.versions["es2026"].hash;
        let old = format!("sha256:{}", "f".repeat(64));
        for (stamped, is_read) in [(None, false), (Some(&old), false), (Some(pinned), true)] {
            if let Some(hash) = stamped {
                std::fs::write(stamp_path(&directory), format!("{hash}\n")).unwrap();
            }
            assert_eq!(versions.every("spec").is_ok(), is_read);
            // Who can do without it is told as well.
            assert_eq!(
                versions.set("latest").unwrap().if_there("spec").is_ok_and(|there| there.is_some()),
                is_read
            );
            match read() {
                Ok(there) => assert!(is_read && there == directory),
                Err(why) => assert!(!is_read && why.contains("cargo xtask fetch spec"), "{why}"),
            }
        }
        // Another commit means another tree by the same name. Each reads its own, whichever of the two has the place, and nobody takes one that says another hash.
        let external = EXTERNAL.replace(&pinned[..], &old);
        let other = Versions::parse(&root, &external, SETS).unwrap();
        let read = |versions: &Versions| {
            versions.set("latest").unwrap().directory("spec").map_err(|why| why.to_string())
        };
        assert!(read(&other).unwrap_err().contains("not as external.toml pins it"));
        let others = beside(&directory, &old);
        assert_eq!(others, root.join("external/.others/spec").join("f".repeat(64)).join("es2026"));
        std::fs::create_dir_all(&others).unwrap();
        assert!(read(&other).is_err());
        std::fs::write(stamp_path(&others), format!("{pinned}\n")).unwrap();
        assert!(read(&other).is_err());
        std::fs::write(stamp_path(&others), format!("{old}\n")).unwrap();
        assert_eq!((read(&other).unwrap(), read(&versions).unwrap()), (others, directory));
        std::fs::remove_dir_all(&root).unwrap();
    }
}
