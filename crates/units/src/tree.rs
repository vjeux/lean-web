//! What the repository says of texts: the places that the comments of its libraries cite, and what they quote.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use anyhow::{Context as _, Result, ensure};
use processors::in_parallel;

use crate::beside::Beside;
use crate::citations::{Citation, Cited, citations, text_of_a_file};
use crate::lean;
use crate::marked;
use crate::rules::{self, Rules};
use crate::sentences::{Quotation, Quoted, SHORT, placed, quotations};

/// What a module is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Role {
    Library,
    /// Examples, proofs that wrong versions are refused, and programs that run test vectors: of a text they show nothing but
    /// its examples.
    Test,
}

/// The page of what the texts leave open.
const OPEN_POINTS: &str = "docs/open-points.md";

/// What is known of one text, of one section of it, or of one rule.
#[derive(Clone, Debug, Default)]
pub struct Told {
    /// Where it is cited: the files, with the lines of the comments.
    pub by: BTreeMap<Role, BTreeSet<String>>,
}

impl Told {
    /// Where it is, `<path>:<line>` of each comment.
    pub fn places(&self) -> Vec<&str> {
        self.by.values().flatten().map(String::as_str).collect()
    }

    pub fn is_by(&self, role: Role) -> bool {
        self.by.contains_key(&role)
    }
}

/// The comments of a directory with `lean/`, `subprojects/*/lean/` and `docs/open-points.md`.
#[derive(Default)]
pub struct Tree {
    /// By the text and the section.
    places: BTreeMap<(String, Option<String>), Told>,
    errata: BTreeMap<u32, Told>,
    /// The sections that are cited without a rule of theirs: all that they say.
    wholes: BTreeMap<(String, String), Told>,
    /// The rules of a section that are named, by the text, the section and the number.
    rules: BTreeMap<(String, String, usize), Told>,
    /// The text and the comment, for each that names rules in fewer words than it takes to say what they ask for: who has not the text would
    /// not know what it means.
    silent: BTreeSet<(String, String)>,
    /// The text, the comment and what it calls a rule, `rule 3`, for each that stands behind no section.
    stray: BTreeSet<(String, String, String)>,
    /// The files of rules, by the text and its version.
    files_of_rules: BTreeMap<String, BTreeMap<String, Rules>>,
    /// The directories that have a file of marks or of readings, `spec-data/<text>/<version>`, by both names.
    marked: BTreeMap<(String, String), PathBuf>,
    /// The sections that the page of open points names.
    open: BTreeSet<(String, String)>,
    /// What each text is quoted with: the quotations of every comment that names it, or that is in a file about it.
    quotations: BTreeMap<String, Vec<Quotation>>,
    /// The quotations that name a place right behind them, of tests too: where each comment is, the quotation, and the places.
    pub placed: Vec<(String, String, Vec<Citation>)>,
    /// Those of them that name a section without its text, which is of the last one that the comment has named then: where the comment is, and the quotation.
    pub(crate) without_a_text: BTreeSet<(String, String)>,
    /// The places that a decision of a spec leaves out by name, with that decision: `spec 063 DEC-3`.
    left_out: BTreeMap<(String, String), String>,
    /// The modules that are there, and the generated ones that they import, by their names.
    modules: BTreeSet<String>,
    generated: BTreeSet<String>,
    /// The Lean beside the comments.
    pub beside: Beside,
}

/// Where `cargo xtask gen` says which libraries it has not made, for their text is not here (`by-hand` in external.toml): one in each line.
pub const NOT_MADE: &str = "target/gen/not-made.txt";

impl Tree {
    /// The directory that has a file of marks or of readings, for a version of a text.
    fn has_marks(directory: &Path) -> bool {
        [marked::FILE, marked::READINGS].iter().any(|file| asked::known::is_file(directory.join(file)))
    }

    /// Read everything below the root of the repository.
    pub fn read(root: &Path) -> Result<Tree> {
        let mut tree = Tree { beside: Beside::of(root), ..Tree::default() };
        let mut projects = vec![root.to_path_buf()];
        if asked::known::is_dir(root.join("subprojects")) {
            projects.extend(entries(&root.join("subprojects"))?);
        }
        for project in &projects {
            for (text, version, rules) in rules::of_a_project(project)? {
                tree.add_rules(&text, &version, rules);
            }
            for (text, version, directory) in rules::versions_of(project)? {
                if Tree::has_marks(&directory) {
                    tree.marked.insert((text, version), directory);
                }
            }
            let (modules, specs) = (project.join("lean"), project.join("specs"));
            if asked::known::is_dir(&modules) {
                tree.read_modules(root, &modules)?;
            }
            let specs = if asked::known::is_dir(&specs) { entries(&specs)? } else { vec![] };
            for spec in
                specs.iter().map(|spec| spec.join("spec.md")).filter(|spec| asked::known::is_file(spec))
            {
                let name = spec
                    .parent()
                    .and_then(Path::file_name)
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned();
                tree.read_decisions(&name, &text(&spec)?);
            }
        }
        let open = root.join(OPEN_POINTS);
        if asked::known::is_file(&open) {
            tree.read_open_points(&text(&open)?);
        }
        // Generated modules cite texts too, and git has none of them: without them, less would seem to be done. Of a library whose text is not
        // here for nobody can fetch it, none is, and what is done of it is not known here.
        let known = asked::known::read(root.join(NOT_MADE)).unwrap_or_default();
        let is_known = |module: &&str| known.lines().any(|library| module.split('.').next() == Some(library));
        let missing: Vec<&str> =
            tree.not_generated().into_iter().filter(|module| !is_known(module)).collect();
        ensure!(missing.is_empty(), "not here: {}; `cargo xtask gen` writes them", missing.join(", "));
        Ok(tree)
    }

    /// The generated modules that some module imports, and that are not there.
    fn not_generated(&self) -> Vec<&str> {
        self.generated.difference(&self.modules).map(String::as_str).collect()
    }

    /// Read the modules below a directory, those that are generated among them, each by itself and many at once: what they say is put together in their order.
    fn read_modules(&mut self, root: &Path, folder: &Path) -> Result<()> {
        let mut paths = Vec::new();
        modules_below(folder, &mut paths)?;
        let read = in_parallel(&paths, |path| -> Result<Tree> {
            let mut own = Tree::default();
            own.add(&path.strip_prefix(root).unwrap_or(path).display().to_string(), &text(path)?);
            Ok(own)
        });
        for own in read {
            self.join(own?);
        }
        Ok(())
    }

    /// Put what another module says behind what these say.
    fn join(&mut self, other: Tree) {
        fn told<K: Ord>(all: &mut BTreeMap<K, Told>, other: BTreeMap<K, Told>) {
            for (name, own) in other {
                let by = &mut all.entry(name).or_default().by;
                own.by.into_iter().for_each(|(role, places)| by.entry(role).or_default().extend(places));
            }
        }
        // All that `add` says something in; the rest is of files that are no modules.
        let Tree {
            places,
            errata,
            wholes,
            rules,
            silent,
            stray,
            files_of_rules: _,
            marked: _,
            open: _,
            quotations,
            placed,
            without_a_text,
            left_out: _,
            modules,
            generated,
            beside: _,
        } = other;
        told(&mut self.places, places);
        told(&mut self.errata, errata);
        told(&mut self.wholes, wholes);
        told(&mut self.rules, rules);
        self.silent.extend(silent);
        self.stray.extend(stray);
        for (text, own) in quotations {
            self.quotations.entry(text).or_default().extend(own);
        }
        self.placed.extend(placed);
        self.without_a_text.extend(without_a_text);
        self.modules.extend(modules);
        self.generated.extend(generated);
    }

    /// The texts that a module is about: those that its first comment names, or where that names none the one that it cites at the most places.
    pub fn about(path: &str, source: &str) -> BTreeSet<String> {
        let comments = lean::split(source).comments;
        let named = comments.first().map(|comment| citations(&comment.text, None).texts).unwrap_or_default();
        if !named.is_empty() {
            return named;
        }
        let mut places: BTreeMap<String, usize> = BTreeMap::new();
        Tree::cited_in(path, source).into_iter().for_each(|(text, _)| *places.entry(text).or_default() += 1);
        let most = places.values().max().copied();
        places.into_iter().filter(|(_, own)| Some(*own) == most).map(|(text, _)| text).collect()
    }

    /// The places of texts that the comments of one module cite, each text with a section, or with nothing where it is named as a whole.
    pub fn cited_in(path: &str, source: &str) -> BTreeSet<(String, String)> {
        let mut own = Tree::default();
        own.add(path, source);
        own.places.into_keys().map(|(text, section)| (text, section.unwrap_or_default())).collect()
    }

    /// Add what the comments of one module say. `path` is from the root of the repository.
    pub fn add(&mut self, path: &str, source: &str) {
        let role = if is_test(path) { Role::Test } else { Role::Library };
        let split = lean::split(source);
        if let Some((_, module)) = path.trim_end_matches(".lean").split_once("lean/") {
            self.modules.insert(module.replace('/', "."));
        }
        let imports =
            split.code.lines().filter_map(|line| line.split_once("import ")).map(|(_, name)| name.trim());
        self.generated
            .extend(imports.filter(|name| name.split('.').any(|part| part == "Gen")).map(str::to_string));
        let comments = split.comments;
        let about = comments.first().and_then(|comment| text_of_a_file(&comment.text));
        for comment in &comments {
            self.add_comment(&comment.text, about.as_deref(), role, &format!("{path}:{}", comment.line));
        }
    }

    fn add_comment(&mut self, comment: &str, about: Option<&str>, role: Role, at: &str) {
        let cited = citations(comment, about);
        let tell = |told: &mut Told| {
            told.by.entry(role).or_default().insert(at.to_string());
        };
        let texts: BTreeSet<&str> = about.into_iter().chain(cited.texts.iter().map(String::as_str)).collect();
        for place in &cited.places {
            tell(self.places.entry((place.text.clone(), place.section.clone())).or_default());
        }
        for place in cited.places.iter().filter(|place| place.rules.is_empty()) {
            if let Some(section) = &place.section {
                tell(self.wholes.entry((place.text.clone(), section.clone())).or_default());
            }
        }
        self.tell_rules(&cited, role, at);
        self.tell_stray(&texts, &cited.stray, at);
        for number in cited.errata {
            tell(self.errata.entry(number).or_default());
        }
        for Quoted { quotation, places, is_alone } in placed(comment, about) {
            if is_alone {
                self.without_a_text.insert((at.to_string(), quotation.clone()));
            }
            self.placed.push((at.to_string(), quotation, places));
        }
        // A test quotes to say what it is about, and holds nothing to it.
        if role == Role::Library {
            self.quotes(texts, quotations(comment, about), at);
        }
    }

    /// What stands between quotation marks at a place, of each of these texts.
    fn quotes<'a>(&mut self, texts: impl IntoIterator<Item = &'a str>, quoted: Vec<Quotation>, at: &str) {
        let at: Arc<str> = at.into();
        let quoted: Vec<Quotation> = quoted.into_iter().map(|own| own.standing_at(&at)).collect();
        for text in texts.into_iter().filter(|_| !quoted.is_empty()) {
            self.quotations.entry(text.to_string()).or_default().extend(quoted.iter().cloned());
        }
    }

    /// The rules that a comment or a line of the open points names.
    fn tell_rules(&mut self, cited: &Cited, role: Role, at: &str) {
        let count: usize = cited.places.iter().map(|place| place.rules.len()).sum();
        for Citation { text, section, rules } in &cited.places {
            let Some(section) = section else { continue };
            for number in rules {
                let told = self.rules.entry((text.clone(), section.clone(), *number)).or_default();
                told.by.entry(role).or_default().insert(at.to_string());
                if cited.words < SHORT * count {
                    self.silent.insert((text.clone(), at.to_string()));
                }
            }
        }
    }

    /// What a comment about these texts, or a line of the open points, calls a rule and nobody knows of which section.
    fn tell_stray(&mut self, texts: &BTreeSet<&str>, rules: &[String], at: &str) {
        for (text, rule) in texts.iter().flat_map(|text| rules.iter().map(move |rule| (text, rule))) {
            self.stray.insert((text.to_string(), at.to_string(), rule.clone()));
        }
    }

    /// What the decisions of a spec leave out: the sections that one cites whose title says so, `### DEC-3 — What is left
    /// out`. A rule of one is none: the rest of its section would be left out with it. `name` is that of the spec's directory,
    /// `063-cryptography`.
    pub fn read_decisions(&mut self, name: &str, spec: &str) {
        let number = name.split('-').next().unwrap_or_default();
        let mut decision = None;
        for line in spec.lines() {
            if line.starts_with('#') {
                let title = line.trim_start_matches('#').trim();
                let item = title.split(' ').next().unwrap_or_default();
                let is_one = item.starts_with("DEC-") && title.ends_with("left out");
                decision = is_one.then(|| format!("spec {number} {item}"));
            }
            let Some(decision) = &decision else { continue };
            for place in citations(line, None).places.into_iter().filter(|place| place.rules.is_empty()) {
                if let Some(section) = place.section {
                    self.left_out.insert((place.text, section), decision.clone());
                }
            }
        }
    }

    /// The decision that leaves a section out, by its name or by that of one that it is in.
    pub fn left_out(&self, text: &str, section: &str) -> Option<&str> {
        asks_about(text);
        let mut section = section;
        loop {
            if let Some(decision) = self.left_out.get(&(text.to_string(), section.to_string())) {
                return Some(decision);
            }
            section = section.rsplit_once('.')?.0;
        }
    }

    /// What the page of open points quotes, or names by its number: a sentence that stands there is accounted for (spec 004 FR26). It cites
    /// nothing, for a section that is only there is not transcribed.
    pub fn read_open_points(&mut self, page: &str) {
        for (line, paragraph) in page.lines().enumerate() {
            let cited = citations(paragraph, None);
            let at = format!("{OPEN_POINTS}:{}", line + 1);
            self.tell_rules(&cited, Role::Library, &at);
            self.tell_stray(&cited.texts.iter().map(String::as_str).collect(), &cited.stray, &at);
            let sections =
                cited.places.iter().filter_map(|place| Some((place.text.clone(), place.section.clone()?)));
            self.open.extend(sections);
            self.quotes(cited.texts.iter().map(String::as_str), quotations(paragraph, None), &at);
        }
    }

    /// Where a section is cited. A place below it is another one: who cites 5.1.7 has not read 5.1.
    pub fn told(&self, text: &str, section: &str) -> Option<&Told> {
        asks_about(text);
        self.places.get(&(text.to_string(), Some(section.to_string())))
    }

    /// Where a section is cited with all that it says, and not only a rule of it.
    pub fn told_of_all(&self, text: &str, section: &str) -> Option<&Told> {
        asks_about(text);
        self.wholes.get(&(text.to_string(), section.to_string()))
    }

    /// Where a rule of a section is named.
    pub fn told_of_rule(&self, text: &str, section: &str, number: usize) -> Option<&Told> {
        asks_about(text);
        self.rules.get(&(text.to_string(), section.to_string(), number))
    }

    /// The rules of a text that are named, each by its section and its number, with where.
    pub fn rules<'a>(&'a self, text: &'a str) -> impl Iterator<Item = (&'a str, usize, &'a Told)> {
        asks_about(text);
        let of_text = self.rules.iter().filter(move |((of, ..), _)| of == text);
        of_text.map(|((_, section, number), told)| (section.as_str(), *number, told))
    }

    /// The comments that name rules of a text and do not say what they ask for.
    pub fn silent<'a>(&'a self, text: &'a str) -> impl Iterator<Item = &'a str> {
        asks_about(text);
        self.silent.iter().filter(move |(of, _)| of == text).map(|(_, at)| at.as_str())
    }

    /// The comments about a text that call something a rule, `rule 3`, behind no section, each with what it calls so.
    pub fn stray<'a>(&'a self, text: &'a str) -> impl Iterator<Item = (&'a str, &'a str)> {
        asks_about(text);
        let of_text = self.stray.iter().filter(move |(of, ..)| of == text);
        of_text.map(|(_, at, rule)| (at.as_str(), rule.as_str()))
    }

    /// Where the libraries cite a section of a text, `<path>:<line>` of each comment.
    pub fn places_of(&self, text: &str, section: &str) -> Vec<&str> {
        let told = self.told(text, section).and_then(|told| told.by.get(&Role::Library));
        told.into_iter().flatten().map(String::as_str).collect()
    }

    /// A number for all that the repository says of each text, by the name that somebody has for it: another one when any of that is, where it stands, or the Lean beside a comment that names the text.
    pub(crate) fn numbers(&self) -> Result<BTreeMap<String, u64>> {
        let mut all: BTreeMap<&str, (Vec<String>, BTreeSet<&str>)> = BTreeMap::new();
        fn says(what: &str, of: &dyn std::fmt::Debug) -> String {
            format!("{what} {of:?}")
        }
        for ((text, section), told) in &self.places {
            let own = all.entry(text).or_default();
            own.0.push(says("place", &(section, told)));
            own.1.extend(told.places());
        }
        for ((text, section), told) in &self.wholes {
            all.entry(text).or_default().0.push(says("whole", &(section, told)));
        }
        for ((text, section, rule), told) in &self.rules {
            let own = all.entry(text).or_default();
            own.0.push(says("rule", &(section, rule, told)));
            own.1.extend(told.places());
        }
        for (text, at) in &self.silent {
            all.entry(text).or_default().0.push(says("silent", at));
        }
        for (text, at, rule) in &self.stray {
            all.entry(text).or_default().0.push(says("stray", &(at, rule)));
        }
        for (text, own) in &self.files_of_rules {
            all.entry(text).or_default().0.push(says("rules", own));
        }
        // Where its directory is, is known by the files in it, which are questions of their own; and a path would be one of this machine.
        for (text, version) in self.marked.keys() {
            all.entry(text).or_default().0.push(says("marks", version));
        }
        for (text, section) in &self.open {
            all.entry(text).or_default().0.push(says("open", section));
        }
        for (text, quotations) in &self.quotations {
            let own = all.entry(text).or_default();
            own.0.push(says("quotations", quotations));
            own.1.extend(quotations.iter().map(Quotation::at));
        }
        for ((text, section), decision) in &self.left_out {
            all.entry(text).or_default().0.push(says("left out", &(section, decision)));
        }
        for (at, quotation, places) in &self.placed {
            for text in places.iter().map(|place| place.text.as_str()).collect::<BTreeSet<_>>() {
                all.entry(text).or_default().0.push(says("placed", &(at, quotation, places)));
            }
        }
        let all: Vec<_> = all.into_iter().collect();
        let numbers = in_parallel(&all, |(text, (own, at))| -> Result<(String, u64)> {
            let beside = at.iter().map(|at| self.beside.look(at).map(|looked| says("beside", &(at, looked))));
            let beside = beside.collect::<Result<Vec<_>>>()?;
            Ok((text.to_string(), asked::number_of(own.iter().chain(&beside))))
        });
        numbers.into_iter().collect()
    }

    /// The directory of a version of a text, when it has a file of marks or of readings.
    pub fn directory_of_marks(&self, text: &str, version: &str) -> Option<&Path> {
        asks_about(text);
        self.marked.get(&(text.to_string(), version.to_string())).map(PathBuf::as_path)
    }

    /// Whether the page of open points names a section, or a rule of it.
    pub fn is_open(&self, text: &str, section: &str) -> bool {
        asks_about(text);
        self.open.contains(&(text.to_string(), section.to_string()))
    }

    /// The files of rules of a text, by its versions; none where its words may be here.
    pub fn files_of_rules(&self, text: &str) -> Option<&BTreeMap<String, Rules>> {
        asks_about(text);
        self.files_of_rules.get(text)
    }

    pub(crate) fn add_rules(&mut self, text: &str, version: &str, rules: Rules) {
        self.files_of_rules.entry(text.to_string()).or_default().insert(version.to_string(), rules);
    }

    pub fn told_of_erratum(&self, number: u32) -> Option<&Told> {
        asked::note(&format!("erratum {number}"));
        self.errata.get(&number)
    }

    pub fn quotations(&self, text: &str) -> &[Quotation] {
        asks_about(text);
        self.quotations.get(text).map_or(&[], Vec::as_slice)
    }

    /// The sections of a text that are cited, with where.
    pub fn sections<'a>(&'a self, text: &'a str) -> impl Iterator<Item = (&'a str, &'a Told)> {
        asks_about(text);
        let of_text = self.places.iter().filter(move |((of, _), _)| of == text);
        of_text.filter_map(|((_, section), told)| Some((section.as_deref()?, told)))
    }
}

/// Say that something of what the repository says of a text is asked for (`Tree::numbers`).
fn asks_about(text: &str) {
    asked::note(&format!("about {text}"));
}

/// Whether a module only has tests or runs them: `Test/` and `Run/` below a library, and `…Test.lean`. In the main project
/// `Host/Test` is the host of test262 (`is_test` and `is_of_a_program` of `xtask`).
fn is_test(path: &str) -> bool {
    let name = path.trim_end_matches(".lean");
    let is_in = |directory: &str| path.starts_with("subprojects/") && path.contains(directory);
    is_in("/Test/") || is_in("/Run/") || path.starts_with("lean/Run/") || name.ends_with("Test")
}

/// What is in a file. Whoever asks for something that it says writes that down, and not the file.
pub(crate) fn text(path: &Path) -> Result<String> {
    asked::known::read(path).with_context(|| format!("reading {}", path.display()))
}

/// The modules below a directory, in the order of their names.
pub(crate) fn modules_below(folder: &Path, found: &mut Vec<PathBuf>) -> Result<()> {
    for path in entries(folder)? {
        if asked::known::is_dir(&path) {
            modules_below(&path, found)?;
        } else if path.extension().is_some_and(|extension| extension == "lean") {
            found.push(path);
        }
    }
    Ok(())
}

/// What is in a directory, by name.
pub fn entries(directory: &Path) -> Result<Vec<PathBuf>> {
    asked::known::entries(directory).with_context(|| format!("reading {}", directory.display()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sentences::{Binding, Form, Passage};

    /// spec 004 FR25: a section is cited by the comment that names it, and by no other one; a test's citation is a test's.
    #[test]
    fn sections_are_cited_by_comments() {
        let mut tree = Tree::default();
        let library = "/-!\n# Ed25519\n\nRFC 8032, 5.1: signatures.\n-/\n\n/-- The bytes of a point (5.1.2). -/\ndef a := 1\n";
        tree.add("subprojects/crypto/lean/Crypto/Curve/Ed25519.lean", library);
        tree.add(
            "subprojects/crypto/lean/Crypto/Test/Ed25519.lean",
            "/-- RFC 8032, 7.1, erratum 5930. -/\ndef b := 1\n",
        );
        let roles = |section: &str| {
            tree.told("rfc8032", section).map(|told| told.by.keys().copied().collect::<Vec<_>>())
        };
        assert_eq!(roles("5.1"), Some(vec![Role::Library]));
        assert_eq!(roles("5.1.2"), Some(vec![Role::Library]));
        assert_eq!(roles("7.1"), Some(vec![Role::Test]));
        assert_eq!((roles("5"), roles("5.1.3")), (None, None));
        assert!(tree.told_of_erratum(5930).is_some_and(|told| !told.is_by(Role::Library)));
        let at = &tree.told("rfc8032", "5.1.2").unwrap().by[&Role::Library];
        assert_eq!(at.iter().collect::<Vec<_>>(), ["subprojects/crypto/lean/Crypto/Curve/Ed25519.lean:7"]);
        assert!(!is_test("lean/Host/Test/Program.lean") && is_test("lean/EcmaEngine/MathTest.lean"));
        assert!(
            is_test("subprojects/crypto/lean/Crypto/Test/Hash.lean") && !is_test("lean/Ecma/Testing.lean")
        );
        assert!(is_test("subprojects/crypto/lean/Crypto/Run/Rsa.lean") && is_test("lean/Run/Test262.lean"));
    }

    /// spec 004 FR25: a count is the same on every machine: generated modules that are not there are named, for they cite too.
    #[test]
    fn generated_modules_have_to_be_there() {
        let mut tree = Tree::default();
        let about = "import Init\nimport Compression.Gen.Brotli.Dictionary\npublic import Ecma.Gen.Es2026\n\n/-! import Not.Gen.One -/\n";
        tree.add("subprojects/compression/lean/Compression/Brotli/Dictionary.lean", about);
        assert_eq!(tree.not_generated(), ["Compression.Gen.Brotli.Dictionary", "Ecma.Gen.Es2026"]);
        tree.add(
            "subprojects/compression/lean/Compression/Gen/Brotli/Dictionary.lean",
            "/-! RFC 7932, appendix A. -/\n",
        );
        assert_eq!(tree.not_generated(), ["Ecma.Gen.Es2026"]);
        assert!(tree.told("rfc7932", "A").is_some_and(|told| told.is_by(Role::Library)));
        tree.add("lean/Ecma/Gen/Es2026.lean", "");
        assert!(tree.not_generated().is_empty());
    }

    /// spec 004 FR25: what a decision leaves out by name is given up, with everything below it, and nothing that another
    /// decision or the rest of the spec cites.
    #[test]
    fn decisions_leave_sections_out() {
        let spec = "- FR1: PBKDF2 (RFC 8018, 5.2)\n\n### DEC-3 — What is left out\n\n- PBKDF1 (RFC 8018, 5.1), and SHA-512/t \\
            (FIPS 180-4, 5.3.6)\n\n### DEC-4 — Results (RFC 8018, 7.1)\n";
        let mut tree = Tree::default();
        tree.read_decisions("063-cryptography", spec);
        assert_eq!(tree.left_out("rfc8018", "5.1"), Some("spec 063 DEC-3"));
        assert_eq!(tree.left_out("fips180-4", "5.3.6.1"), Some("spec 063 DEC-3"));
        for (text, section) in [
            ("rfc8018", "5"),
            ("rfc8018", "5.2"),
            ("rfc8018", "7.1"),
            ("rfc8018", "5.10"),
            ("rfc2898", "5.1"),
        ] {
            assert_eq!(tree.left_out(text, section), None, "{text} {section}");
        }
    }

    /// spec 004 FR25, FR26: a sentence is accounted for by a quotation of it in a library or among the open points, and not by
    /// one in a test.
    #[test]
    fn quotations_are_of_libraries_and_open_points() {
        let quoted = "/-- \"A nonce MUST NOT be used twice\" (RFC 8439, 4). -/\ndef a := 1\n";
        let mut passage = Passage::default();
        passage.push("A nonce MUST NOT\n   be used twice with one key.", Form::Prose);
        let left = |tree: &Tree| passage.not_quoted(tree.quotations("rfc8439")).len();
        let mut tree = Tree::default();
        assert_eq!(left(&tree), 1);
        tree.add("subprojects/crypto/lean/Crypto/Test/Aead.lean", quoted);
        assert_eq!(left(&tree), 1);
        tree.add("subprojects/crypto/lean/Crypto/Aead.lean", quoted);
        assert_eq!(left(&tree), 0);
        let mut tree = Tree::default();
        tree.read_open_points("| RFC 8439, 4 | “A nonce MUST NOT be used twice” | the caller's |\n");
        assert_eq!(left(&tree), 0);
        assert!(tree.told("rfc8439", "4").is_none());
        assert_eq!(passage.sentences()[0].0, Binding::Must);
    }
}
