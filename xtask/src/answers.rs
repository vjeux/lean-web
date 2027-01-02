//! What a reader of texts has answered to `coverage`, kept with all that it has asked for (spec 004 FR25, spec 002 FR10). Every count of any subsystem asks all of them, for a unit of one text can call units
//! of another; building them takes half a minute after each change of a crate that they share, and asking them ten seconds.
//!
//! A reader writes down what it asks the repository for (`crates/asked`): a declaration that a mark names, all that is said of a text, a file. An answer is kept with these questions, each with the number that the
//! repository gave it then (`units::Questions`), and it is taken again when every question has the same number now, whatever else is another one. What it opens by itself its manifest says (`sees` in
//! `[package.metadata.coverage]`): these files are questions as well, all of them. It is started where only these can be read: a directory with links to them, in which all that stands beside them is there and
//! closed. So one that opens more than it says fails.
//!
//! Answers are found by a number for the sources that the reader is built from and for its inputs (`Asked::number`), so that nobody builds a reader whose answer is there. Whoever lands gives them away with its
//! counts (`counts.rs`), and everybody else takes them from there.
//!
//! One thing such a place cannot tell: whoever only asks whether something is there, inside of a closed directory, hears that it is not. So a machine that lands
//! (`counts::is_own`) asks each reader in the checkout itself, and holds what was kept to that (`in_the_checkout`): nothing that lands rests on a kept answer.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::os::unix::fs::{PermissionsExt as _, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

use anyhow::{Context as _, Result, ensure};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use units::Questions;
use versions::Versions;

use crate::repo::Repo;
use crate::room::{self, Needs};
use crate::tree::Tree;
use crate::{clock, counts, fetch};

/// Where the answers are, for each reader, below the root of the checkout, and how many of each stay.
const KEPT: &str = "target/coverage/answers";
const MOST: usize = 4;

/// How many stay where many trees share them (`shared`): all of them together have 80 MB.
const OF_MANY: usize = 40;

/// What a reader is asked: what it has to say of these texts.
pub struct Asked<'a> {
    pub package: &'a str,
    /// A number for the sources that it is built from (`reach::number_of`).
    pub sources: &'a str,
    /// What it opens of the repository by itself. None of one that does not write down what else it asks for: it is asked each time.
    pub sees: Option<&'a Vec<String>>,
    /// The texts, each with its directory, and what it is given beside them.
    pub texts: &'a [(String, PathBuf)],
    pub beside: &'a [(String, PathBuf)],
    /// The memory that it takes for them.
    pub needs: Needs,
}

/// What a reader was asked and what it asked itself, beside what it said.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    /// The version of each text, and the hash of what was there.
    texts: BTreeMap<String, String>,
    beside: BTreeMap<String, String>,
    /// Its questions, each with the number of what the repository answered.
    questions: BTreeMap<String, String>,
}

/// The versions and the hashes of what a reader is asked about, as they are here now.
struct Inputs {
    texts: BTreeMap<String, String>,
    beside: BTreeMap<String, String>,
}

impl Inputs {
    /// None when one has no hash.
    fn of(what: &Asked) -> Option<Inputs> {
        Some(Inputs { texts: stamps(what.texts)?, beside: stamps(what.beside)? })
    }
}

/// What it said, a line for each unit.
#[derive(Deserialize)]
struct Line {
    text: String,
}

/// The question that all of what a reader opens by itself is.
const SEES: &str = "sees";

/// The ends of the two files of an answer.
const RECORD: &str = "asked";
const SAID: &str = "said";

/// A checkout as readers ask it.
pub struct Answers<'a> {
    repo: &'a Repo,
    versions: &'a Versions,
    /// Every file that git knows here or would take: what a reader finds is that, on every machine.
    paths: Vec<&'a str>,
    /// A number for when each of them was written last, before anything of them was read.
    state: u64,
    /// It is read when the first question comes, and once for all that one call asks of the same files: `next` asks for the units of a lane's first step, and then for those of all.
    questions: Arc<OnceLock<Result<Questions, String>>>,
    /// Whether every reader is asked here, whatever was kept: on a machine that lands.
    asks_all: bool,
    /// Where the answers are, and how many of each reader stay there.
    place: PathBuf,
    most: usize,
    /// The numbers of what readers open by themselves, by that: each of the answers that are kept asks for it, and a reader can see some thousand files.
    seen: Mutex<BTreeMap<Vec<String>, String>>,
}

impl<'a> Answers<'a> {
    pub fn of(repo: &'a Repo, tree: &'a Tree, versions: &'a Versions) -> Answers<'a> {
        let paths: Vec<&str> = tree.files.keys().chain(&tree.binary).map(String::as_str).collect();
        let state = state_of(repo, &paths);
        Answers {
            state,
            repo,
            versions,
            paths,
            questions: Answers::questions_of(repo, state),
            asks_all: counts::is_own(),
            place: repo.path(KEPT),
            most: MOST,
            seen: Mutex::default(),
        }
    }

    /// What was read of this checkout for the one before, when nobody has written anything since.
    fn questions_of(repo: &Repo, state: u64) -> Arc<OnceLock<Result<Questions, String>>> {
        type Last = Option<(PathBuf, u64, Arc<OnceLock<Result<Questions, String>>>)>;
        static LAST: Mutex<Last> = Mutex::new(None);
        let mut last = LAST.lock().unwrap_or_else(PoisonError::into_inner);
        match &*last {
            Some((root, then, known)) if *root == repo.root && *then == state => known.clone(),
            _ => {
                let new = Arc::default();
                *last = Some((repo.root.clone(), state, Arc::clone(&new)));
                new
            }
        }
    }

    /// The same for who counts what never lands: what a reader says is asked for once, and held to nothing.
    pub fn of_no_landing(self) -> Answers<'a> {
        Answers { asks_all: false, ..self }
    }

    /// The same with the answers that many trees share, in this directory: two commits differ in a few files, and most of what readers say of one holds for the other.
    pub fn shared(self, place: PathBuf) -> Answers<'a> {
        Answers { place, most: OF_MANY, ..self.of_no_landing() }
    }

    /// The files of what is kept here of all that a reader is asked, for everybody else (`counts::share`): the name that they have there, `<package>/<name>`, that with the questions and that with what it said.
    pub fn files(&self, what: &Asked) -> Result<Option<(String, PathBuf, PathBuf)>> {
        let Some(path) = self.found(what)? else { return Ok(None) };
        let name = path.file_stem().unwrap_or_default().to_string_lossy().into_owned();
        Ok(Some((format!("{}/{name}", what.package), path.clone(), path.with_extension(SAID))))
    }

    /// What was kept of what a reader says of these texts, here or by whoever has landed what is here; none when it has to be asked. A machine that lands takes nothing.
    pub fn kept(&self, what: &Asked) -> Result<Option<String>> {
        if self.asks_all {
            return Ok(None);
        }
        if let Some(answer) = self.kept_here(what)? {
            return Ok(Some(answer));
        }
        // What somebody else has is put beside what was asked here, and is one of these then.
        for (name, files) in counts::answers(self.repo, what.package, what.sources)? {
            let place = self.place(what).join(&name);
            if place.with_extension(SAID).is_file() {
                continue;
            }
            let record = counts::file(self.repo, &files.asked)?;
            if let Some(there) = Inputs::of(what)
                && self.is_right(what, &there, &read_record(&record)?)?
            {
                keep_both(&place, &record, &counts::file(self.repo, &files.said)?, self.most)?;
                return self.kept_here(what);
            }
        }
        Ok(None)
    }

    fn place(&self, what: &Asked) -> PathBuf {
        self.place.join(what.package)
    }

    fn kept_here(&self, what: &Asked) -> Result<Option<String>> {
        let Some(path) = self.found(what)? else { return Ok(None) };
        // Whoever counts another tree beside this one can have forgotten it since.
        let (Some(record), Some(said)) = (there_still(&path)?, there_still(&path.with_extension(SAID))?)
        else {
            return Ok(None);
        };
        let _ = is_used(&path);
        only(&said, &read_record(&record)?, what).map(Some)
    }

    /// The file with the questions of an answer that is kept here and is right.
    fn found(&self, what: &Asked) -> Result<Option<PathBuf>> {
        let place = self.place(what);
        let Some(there) = Inputs::of(what) else { return Ok(None) };
        for name in if place.is_dir() { entries(&place)? } else { vec![] } {
            let path = place.join(&name);
            let is_one = path.extension().is_some_and(|end| end == RECORD);
            if is_one
                && name.to_string_lossy().starts_with(what.sources)
                && let Some(record) = there_still(&path)?
                && self.is_right(what, &there, &read_record(&record)?)?
            {
                return Ok(Some(path));
            }
        }
        Ok(None)
    }

    /// Whether what a reader said then is what it would say now of these texts, which can be some of those that it was asked for.
    fn is_right(&self, what: &Asked, there: &Inputs, record: &Record) -> Result<bool> {
        let Some(sees) = what.sees else { return Ok(false) };
        if there.beside != record.beside
            || there.texts.iter().any(|(name, stamp)| record.texts.get(name) != Some(stamp))
        {
            return Ok(false);
        }
        for (question, number) in &record.questions {
            // One that nobody can answer here was asked by a reader that knows more.
            if self.number(question, sees)?.is_none_or(|now| now != *number) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A number for what this checkout answers to a question.
    fn number(&self, question: &str, sees: &[String]) -> Result<Option<String>> {
        if question == SEES {
            return Ok(Some(self.number_of_what_is_seen(sees)?));
        }
        let number = match question.split(' ').collect::<Vec<_>>()[..] {
            ["pins"] => Some(self.versions.number_of(None)),
            ["pin", input] => Some(self.versions.number_of(Some(input))),
            ["input", input, version] => {
                let there = versions::stamp(&self.versions.directory(input, version));
                Some(asked::number_of(there))
            }
            _ => {
                let read = || Questions::of(&self.repo.root).map_err(|why| format!("{why:#}"));
                let questions = self.questions.get_or_init(read).as_ref();
                let questions =
                    questions.map_err(|why| anyhow::anyhow!("reading what readers ask for: {why}"))?;
                questions.number(question)?
            }
        };
        Ok(number.map(|number| format!("{number:016x}")))
    }

    /// A number for all that a reader opens by itself: the files, and the names of what is closed beside these.
    fn number_of_what_is_seen(&self, sees: &[String]) -> Result<String> {
        let known = || self.seen.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(number) = known().get(sees) {
            return Ok(number.clone());
        }
        let number = self.made_of_what_is_seen(sees)?;
        known().insert(sees.to_vec(), number.clone());
        Ok(number)
    }

    fn made_of_what_is_seen(&self, sees: &[String]) -> Result<String> {
        let mut parts = Vec::new();
        for path in sees {
            for (path, file) in files(&self.repo.root, path)? {
                parts.push((path, fetch::sha256(&read(&file)?)));
            }
        }
        for place in places(&self.paths, sees) {
            parts.push((place.path, if place.is_seen { "seen" } else { "closed" }.to_string()));
        }
        Ok(number_of_parts(&parts))
    }

    /// Ask a reader, and keep what it says with its questions.
    pub fn ask(&self, what: &Asked, command: &Command) -> Result<String> {
        match what.sees {
            None => room::said(&mut there(command, &self.repo.root), what.needs),
            Some(sees) if self.asks_all => self.held(what, sees, command),
            Some(sees) => self.watched(what, sees, command),
        }
    }

    /// What a reader says in the checkout, where it can open everything: what lands is counted so, whatever somebody has kept. An error when what was kept is something else, or what it says where its questions are
    /// written down.
    fn held(&self, what: &Asked, sees: &[String], command: &Command) -> Result<String> {
        let (kept, here) = std::thread::scope(|scope| {
            let kept = scope.spawn(|| match self.kept_here(what)? {
                Some(kept) => Ok(kept),
                None => self.watched(what, sees, command),
            });
            let here = room::said(&mut there(command, &self.repo.root), what.needs);
            (kept.join().expect("no thread panicked"), here)
        });
        let (kept, here) = (kept?, here?);
        let differ = kept.lines().zip(here.lines()).find(|(kept, here)| kept != here);
        let (seen, of_all) = differ.unwrap_or(("one more or less", "one more or less"));
        ensure!(
            kept == here,
            "{} says something else in the checkout than where its questions are written down, and only this can be opened (`sees` in its Cargo.toml): {}. The first line that differs: \
             `{seen}`, and `{of_all}` in the checkout. What it reads of the repository it has to ask for (`crates/asked`)",
            what.package,
            sees.join(", "),
        );
        Ok(here)
    }

    /// What a reader says where it can open only what its manifest says, with what it has asked for; and the answer is kept. Where everybody may open everything nobody knows what it has opened, and nothing is.
    fn watched(&self, what: &Asked, sees: &[String], command: &Command) -> Result<String> {
        let root = &self.repo.root;
        let view = View::of(root, &what.package.into(), &places(&self.paths, sees))?;
        if !view.is_closed()? {
            return room::said(&mut there(command, root), what.needs);
        }
        let questions = view.place.join(".asked");
        let mut command = there(command, &view.place);
        command.env(asked::CHECKOUT, root).env(asked::ASKED, &questions);
        let answer = room::said(&mut command, what.needs).with_context(|| {
            format!(
                "{} runs where only this of the repository can be opened (`sees` in its Cargo.toml): {}. What else it reads it asks for (`crates/asked`)",
                what.package,
                sees.join(", ")
            )
        })?;
        let questions = fs::read_to_string(&questions).unwrap_or_default();
        let (Some(texts), Some(beside)) = (stamps(what.texts), stamps(what.beside)) else {
            return Ok(answer);
        };
        let mut record = Record { texts, beside, questions: BTreeMap::new() };
        for question in questions.lines().chain([SEES]).collect::<BTreeSet<_>>() {
            let Some(number) = self.number(question, sees)? else { return Ok(answer) };
            record.questions.insert(question.to_string(), number);
        }
        // A file can have changed while it ran, and then nobody knows what it has read. What it opens by itself was read before.
        if state_of(self.repo, &self.paths) != self.state {
            return Ok(answer);
        }
        let record = serde_json::to_string(&record)?;
        let name = format!("{}-{:016x}", what.sources, asked::number_of([&record, &answer]));
        keep_both(&self.place(what).join(&name), &record, &answer, self.most)?;
        Ok(answer)
    }
}

/// The names of the texts that an answer is about.
pub fn texts_of(asked: &str) -> Result<BTreeSet<String>> {
    Ok(read_record(asked)?.texts.into_keys().collect())
}

fn read_record(text: &str) -> Result<Record> {
    serde_json::from_str(text).context("reading what a reader has asked")
}

/// The lines of these texts among all that a reader has said.
fn only(said: &str, record: &Record, what: &Asked) -> Result<String> {
    if what.texts.len() == record.texts.len() {
        return Ok(said.to_string());
    }
    let is_asked = |name: &str| what.texts.iter().any(|(own, _)| own == name);
    let mut out = String::new();
    for line in said.lines() {
        let Line { text } =
            serde_json::from_str(line).with_context(|| format!("no line of a reader: {line}"))?;
        if is_asked(&text) {
            out += line;
            out.push('\n');
        }
    }
    Ok(out)
}

/// A number for what a reader is asked, wherever the checkout is; none when nobody can say whether its inputs are the same.
pub fn number_of_asked(what: &Asked) -> Option<String> {
    let parts =
        [stamps(what.texts)?, stamps(what.beside)?].map(|all| ("inputs".to_string(), format!("{all:?}")));
    Some(number_of_parts(&parts).chars().take(16).collect())
}

/// The version of each input and the hash of what is there; none when one has no such hash, for nobody knows then whether it is the same.
fn stamps(inputs: &[(String, PathBuf)]) -> Option<BTreeMap<String, String>> {
    let of = |(name, directory): &(String, PathBuf)| {
        let version = directory.file_name()?.to_string_lossy();
        Some((name.clone(), format!("{version} {}", stamp_of(directory)?)))
    };
    inputs.iter().map(of).collect()
}

/// The hash beside a version of an input. A part of one is known by that of the whole.
fn stamp_of(directory: &Path) -> Option<String> {
    directory.ancestors().take(4).find_map(versions::stamp)
}

/// What is in a file; none when it is gone.
fn there_still(path: &Path) -> Result<Option<String>> {
    match fs::read_to_string(path) {
        Ok(text) => Ok(Some(text)),
        Err(why) if why.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(why) => Err(why).with_context(|| format!("reading {}", path.display())),
    }
}

/// Write the two files of an answer, the record last: whoever finds that finds the other. So many of this reader stay.
fn keep_both(path: &Path, record: &str, said: &str, most: usize) -> Result<()> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let place = path.parent().context("an answer is in a directory")?;
    fs::create_dir_all(place)?;
    // Two threads can have asked the same of two trees.
    let part = place.join(format!(
        ".part-{}-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed),
        path.file_name().unwrap_or_default().display()
    ));
    for (end, text) in [(SAID, said), (RECORD, record)] {
        fs::write(&part, text)?;
        fs::rename(&part, path.with_extension(end))?;
    }
    let _ = is_used(&path.with_extension(RECORD));
    let mut all: Vec<_> = entries(place)?
        .into_iter()
        .map(|name| place.join(name))
        .filter(|path| path.extension().is_some_and(|end| end == RECORD))
        .filter_map(|path| Some((fs::metadata(&path).ok()?.modified().ok()?, path)))
        .collect();
    all.sort();
    for (_, path) in all.iter().rev().skip(most) {
        [RECORD, SAID].iter().for_each(|end| drop(fs::remove_file(path.with_extension(end))));
    }
    Ok(())
}

/// A number for when each of these files was written last.
fn state_of(repo: &Repo, paths: &[&str]) -> u64 {
    let of = |path: &&str| {
        let about = fs::metadata(repo.path(path)).ok();
        format!("{path} {:?}", about.map(|about| (about.len(), about.modified().ok())))
    };
    asked::number_of(paths.iter().map(of))
}

/// What somebody answers, or what was kept of that under the same number. With `is_held` it is asked each time, and what was kept is held to it: so does a machine that lands.
pub fn kept<T: Serialize + DeserializeOwned>(
    place: &Path,
    number: Option<&str>,
    is_held: bool,
    ask: impl Fn() -> Result<T>,
) -> Result<T> {
    let Some(number) = number else { return ask() };
    let before = fs::read_to_string(place.join(number)).ok();
    if let Some(before) = &before
        && !is_held
    {
        is_used(&place.join(number))?;
        return serde_json::from_str(before)
            .with_context(|| format!("reading {}", place.join(number).display()));
    }
    let answer = ask()?;
    let text = serde_json::to_string(&answer)?;
    ensure!(
        before.is_none_or(|before| before == text),
        "{} has another answer than what was kept under the same number: something decides it that is not in that number",
        place.display()
    );
    keep(place, number, &text)?;
    Ok(answer)
}

/// A number for these parts, each with its name.
pub fn number_of_parts(parts: &[(String, String)]) -> String {
    let mut hash = Sha256::new();
    for part in parts.iter().flat_map(|(name, text)| [name, text]) {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    hash.finalize().iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Say that an answer was used just now, for the ones used last stay. What is written says so with this too: the system gives a file that it writes a time that is up to a
/// hundredth of a second behind the clock, so that it would look older than one that was used before it.
fn is_used(path: &Path) -> Result<()> {
    let file = fs::File::options().write(true).open(path);
    let file = file.with_context(|| format!("opening {}", path.display()))?;
    file.set_modified(clock::of_files()).with_context(|| format!("using {}", path.display()))
}

/// The same command in another directory.
fn there(command: &Command, directory: &Path) -> Command {
    let mut same = Command::new(command.get_program());
    same.args(command.get_args()).current_dir(directory);
    for (variable, value) in command.get_envs() {
        match value {
            Some(value) => same.env(variable, value),
            None => same.env_remove(variable),
        };
    }
    same
}

/// What a view has at a path: a link to it, or something that is closed.
struct Place {
    path: String,
    is_seen: bool,
    is_directory: bool,
}

/// The places of a view of a checkout with these files, those that stand beside what is seen included, in the order of their names. A directory on the way to one that is seen is no place itself.
fn places(paths: &[&str], sees: &[String]) -> Vec<Place> {
    let mut all = BTreeMap::new();
    for path in paths {
        let ends = path.match_indices('/').map(|(at, _)| at).chain([path.len()]);
        for end in ends {
            let place = &path[..end];
            let is_seen = sees.iter().any(|own| own == place);
            let is_on_the_way =
                sees.iter().any(|own| own.strip_prefix(place).is_some_and(|rest| rest.starts_with('/')));
            if is_seen || !is_on_the_way {
                all.insert(place, (is_seen, end < path.len()));
                break;
            }
        }
    }
    all.into_iter()
        .map(|(path, (is_seen, is_directory))| Place { path: path.to_string(), is_seen, is_directory })
        .collect()
}

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).with_context(|| format!("reading {}", path.display()))
}

/// The files at a path of the repository or below it, by their paths there, in order.
fn files(root: &Path, path: &str) -> Result<Vec<(String, PathBuf)>> {
    let place = root.join(path);
    ensure!(place.exists(), "`sees` in the manifest of a reader names {path}, which is not there");
    if place.is_file() { Ok(vec![(path.to_string(), place)]) } else { files_in(&place, path, usize::MAX) }
}

fn files_in(place: &Path, path: &str, levels: usize) -> Result<Vec<(String, PathBuf)>> {
    let mut found = Vec::new();
    for entry in entries(place)? {
        let (place, path) = (place.join(&entry), format!("{path}/{}", entry.to_string_lossy()));
        if place.is_file() {
            found.push((path, place));
        } else if levels > 1 && place.is_dir() {
            found.extend(files_in(&place, &path, levels - 1)?);
        }
    }
    Ok(found)
}

fn entries(directory: &Path) -> Result<Vec<OsString>> {
    let all = fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut names = all.map(|entry| Ok(entry?.file_name())).collect::<Result<Vec<_>>>()?;
    names.sort();
    Ok(names)
}

/// Write an answer beside the newest ones of the same reader. Another run may do the same at the same time.
pub fn keep(kept: &Path, key: &str, answer: &str) -> Result<()> {
    fs::create_dir_all(kept)?;
    let part = kept.join(format!(".{key}.{}", std::process::id()));
    fs::write(&part, answer)?;
    is_used(&part)?;
    fs::rename(&part, kept.join(key))?;
    let mut all: Vec<_> = entries(kept)?
        .into_iter()
        .filter_map(|name| Some((fs::metadata(kept.join(&name)).ok()?.modified().ok()?, name)))
        .collect();
    all.sort();
    for (_, name) in all.iter().rev().skip(MOST) {
        let _ = fs::remove_file(kept.join(name));
    }
    Ok(())
}

/// A directory where a reader sees some paths of the repository, and no others. It is outside of the checkout, and gone when the reader has ended.
struct View {
    place: PathBuf,
    /// Something in it that is closed.
    closed: PathBuf,
}

/// What nobody may read, and what is in it neither.
const CLOSED: u32 = 0o000;

impl View {
    fn of(root: &Path, name: &OsString, places: &[Place]) -> Result<View> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!("lean-web-{}-{}-{number}", name.display(), std::process::id());
        let place = std::env::temp_dir().join(name);
        fs::create_dir_all(&place).with_context(|| format!("creating {}", place.display()))?;
        let view = View { closed: place.join(".closed"), place };
        View::close(&view.closed, false)?;
        for Place { path, is_seen, is_directory } in places {
            let to = view.place.join(path);
            if let Some(around) = to.parent() {
                fs::create_dir_all(around)?;
            }
            match is_seen {
                true => symlink(root.join(path), &to).with_context(|| format!("linking {}", to.display()))?,
                false => View::close(&to, *is_directory)?,
            }
        }
        Ok(view)
    }

    fn close(place: &Path, is_directory: bool) -> Result<()> {
        if is_directory { fs::create_dir(place) } else { fs::write(place, "") }
            .and_then(|()| fs::set_permissions(place, fs::Permissions::from_mode(CLOSED)))
            .with_context(|| format!("closing {}", place.display()))
    }

    /// Whether what is closed is so for us: some users may read every file.
    fn is_closed(&self) -> Result<bool> {
        Ok(fs::read(&self.closed).is_err())
    }

    /// Remove a directory of the view with what is closed in it, and nothing that a link leads to.
    fn remove(directory: &Path) -> std::io::Result<()> {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            match entry.file_type()?.is_dir() {
                true => {
                    fs::set_permissions(entry.path(), fs::Permissions::from_mode(0o700))?;
                    View::remove(&entry.path())?;
                }
                false => fs::remove_file(entry.path())?,
            }
        }
        fs::remove_dir(directory)
    }
}

impl Drop for View {
    fn drop(&mut self) {
        let _ = View::remove(&self.place);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 004 FR25: the answers that were used last stay, by one clock for one that was only read and one that is written right behind it, however close they are. The system gives a
    /// file that is written the time of its own last tick, unless somebody has asked for a time since then: so each round waits for a tick.
    #[test]
    fn the_answers_used_last_stay() {
        let place = std::env::temp_dir().join(format!("lean-web-used-{}", std::process::id()));
        let time = |name: &str| fs::metadata(place.join(name)).unwrap().modified().unwrap();
        keep(&place, "read", "0").unwrap();
        for i in 0..40 {
            let written = format!("written-{i}");
            std::thread::sleep(std::time::Duration::from_millis(5));
            is_used(&place.join("read")).unwrap();
            keep(&place, &written, "0").unwrap();
            assert!(time("read") <= time(&written), "{i}");
        }
        assert_eq!(fs::read_dir(&place).unwrap().count(), MOST);
        assert!(place.join("read").exists() && place.join("written-39").exists());
        fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR25, spec 002 FR10: what somebody has answered is taken again under the same number, and asked for under another one or none; the newest few stay.
    #[test]
    fn an_answer_is_kept_by_its_number() {
        let place = std::env::temp_dir().join(format!("lean-web-kept-{}", std::process::id()));
        let asked = std::cell::Cell::new(0);
        let ask = |number: Option<&str>| -> u32 {
            kept(&place, number, false, || {
                asked.set(asked.get() + 1);
                Ok(asked.get())
            })
            .unwrap()
        };
        assert_eq!([Some("a"), Some("a"), Some("b"), Some("a"), None, None].map(ask), [1, 1, 2, 1, 3, 4]);
        for number in ["c", "d", "e", "f"] {
            ask(Some(number));
        }
        assert!(fs::read_dir(&place).unwrap().count() == MOST && !place.join("a").exists());
        assert_eq!(ask(Some("a")), 9);
        // Where what was kept is held to what is asked now, another answer under the same number is an error.
        assert_eq!(kept(&place, Some("a"), true, || Ok(9)).unwrap(), 9);
        let why = kept(&place, Some("a"), true, || Ok(10)).unwrap_err().to_string();
        assert!(why.contains("something decides it that is not in that number"), "{why}");
        // What cannot be read is no answer.
        fs::write(place.join("a"), "nothing").unwrap();
        assert!(kept(&place, Some("a"), false, || Ok(1)).is_err());
        fs::remove_dir_all(&place).unwrap();
        let of = |parts: &[(&str, &str)]| {
            let parts: Vec<(String, String)> =
                parts.iter().map(|(name, text)| (name.to_string(), text.to_string())).collect();
            number_of_parts(&parts)
        };
        assert!(of(&[("a", "b")]) == of(&[("a", "b")]) && of(&[("a", "bc")]) != of(&[("ab", "c")]));
    }

    /// A checkout with a reader that asks for what is in some files, prints it, and counts how often it runs. It writes its questions down itself, as `crates/asked` does.
    struct Checkout {
        scratch: Scratch,
        /// What somebody has landed before: which sources the reader is built from.
        sources: String,
    }

    const EXTERNAL: &str = "[text]\ntitle = \"A text\"\nused-by = [\"reader\"]\nlatest = { fixed = \"it is one\" }\n[text.versions.1]\nfiles = { \"a.txt\" = \"https://example.com/a.txt\" }\nhash = \"sha256:0123456789012345678901234567890123456789012345678901234567890123\"\nlicense = \"MIT\"\n";

    impl Checkout {
        fn new(name: &str) -> Checkout {
            let own =
                Checkout { scratch: Scratch::new(&format!("answers-{name}")), sources: "0a".to_string() };
            for (path, text) in [
                (".gitignore", "/target/\n/external/\n/reader*\n/runs\n"),
                ("lean/A/B.lean", "def b := 1\n"),
                ("docs/open-points.md", "# Points\n"),
                ("docs/other.md", "other"),
                ("spec-data/words.txt", "words"),
                ("external/text/1.sha256", "sha256:1"),
                ("external/text/1/a.txt", "a"),
                ("external.toml", EXTERNAL),
                ("versions.toml", "latest = { text = \"1\" }\n"),
                ("runs", ""),
            ] {
                own.write(path, text);
            }
            own.program("asks 'file docs/open-points.md' && cat $LEAN_WEB_CHECKOUT/docs/open-points.md spec-data/words.txt && asks 'lean b'");
            own.scratch.commit(&[], "All of it");
            own
        }

        fn root(&self) -> &Path {
            &self.scratch.0.root
        }

        fn write(&self, path: &str, text: &str) {
            let path = self.root().join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }

        /// Another process writes the program: whatever this one starts at the same moment, in another test, has its open files for as long as it takes to begin, and a
        /// file that somebody can write cannot be started.
        fn program(&self, script: &str) {
            let runs = self.root().join("runs");
            let asks = "asks() { test -z \"$LEAN_WEB_ASKED\" || echo \"$1\" >> \"$LEAN_WEB_ASKED\"; }";
            let head = "LEAN_WEB_CHECKOUT=${LEAN_WEB_CHECKOUT:-.}";
            self.write(
                "reader.txt",
                &format!("#!/bin/sh\necho >> {}\n{asks}\n{head}\n{script}\n", runs.display()),
            );
            let mut install = Command::new("install");
            install.args(["-m", "755"]).args([self.root().join("reader.txt"), self.root().join("reader")]);
            assert!(install.status().unwrap().success());
        }

        fn with<T>(&self, sees: &[&str], f: impl Fn(&Answers, &Asked, &Command) -> T) -> T {
            let command = Command::new(self.root().join("reader"));
            let sees: Vec<String> = sees.iter().map(ToString::to_string).collect();
            let texts = [("text".to_string(), self.root().join("external/text/1"))];
            let (tree, versions) =
                (Tree::load(&self.scratch.0).unwrap(), Versions::load(self.root()).unwrap());
            let what = Asked {
                package: "reader",
                sources: &self.sources,
                sees: Some(&sees),
                texts: &texts,
                beside: &[],
                needs: Needs { megabytes: 1, of_each: 0 },
            };
            // A landing check runs these tests, and says that it asks everything.
            let answers = Answers { asks_all: false, ..Answers::of(&self.scratch.0, &tree, &versions) };
            f(&answers, &what, &command)
        }

        /// What it answers, as `coverage` asks for it.
        fn ask(&self, sees: &[&str]) -> Result<String> {
            self.with(sees, |answers, what, command| match answers.kept(what)? {
                Some(kept) => Ok(kept),
                None => answers.ask(what, command),
            })
        }

        /// The same with how often it has run.
        fn asked(&self) -> (String, usize) {
            let answer = self.ask(&["spec-data"]).unwrap();
            (answer, fs::read_to_string(self.root().join("runs")).unwrap().lines().count())
        }
    }

    /// spec 004 FR25, spec 002 FR10: what a reader has said is taken again as long as what it asked for has the same answer, the files that it opens by itself, its inputs and its sources are the same, whatever
    /// else is another one; and what was not there when it asked and is there now makes it another one.
    #[test]
    fn an_answer_holds_as_long_as_its_questions_do() {
        let mut own = Checkout::new("kept");
        let is =
            |own: &Checkout, answer: &str, runs: usize| assert_eq!(own.asked(), (answer.to_string(), runs));
        is(&own, "# Points\nwords", 1);
        is(&own, "# Points\nwords", 1);
        // Nobody asked for these, and git knows nothing of the last one.
        own.write("target/more.txt", "");
        own.write("docs/other.md", "something else");
        own.write("lean/A/B.lean", "def a := 2\n\ndef b := 1\n");
        own.write("lean/A/C.lean", "def c := 3\n");
        is(&own, "# Points\nwords", 1);
        // What a declaration says that it has asked for; and it is as it was.
        own.write("lean/A/B.lean", "def b := 2\n");
        is(&own, "# Points\nwords", 2);
        own.write("lean/A/B.lean", "def b := 1\n");
        is(&own, "# Points\nwords", 2);
        // One that was not there: a second one with this name.
        own.write("lean/A/D.lean", "def b := 7\n");
        is(&own, "# Points\nwords", 3);
        fs::remove_file(own.root().join("lean/A/D.lean")).unwrap();
        own.write("docs/open-points.md", "# Open\n");
        is(&own, "# Open\nwords", 4);
        own.write("spec-data/words.txt", "other words");
        is(&own, "# Open\nother words", 5);
        own.write("external/text/1.sha256", "sha256:2");
        is(&own, "# Open\nother words", 6);
        own.sources = "0b".to_string();
        is(&own, "# Open\nother words", 7);
        is(&own, "# Open\nother words", 7);
        // Of an input without a hash nobody knows whether it is the same.
        fs::remove_file(own.root().join("external/text/1.sha256")).unwrap();
        is(&own, "# Open\nother words", 8);
        is(&own, "# Open\nother words", 9);
        own.write("external/text/1.sha256", "sha256:1");
        for i in 0..2 * MOST {
            own.write("docs/open-points.md", &i.to_string());
            own.asked();
        }
        let kept = entries(&own.root().join(KEPT).join("reader")).unwrap();
        assert_eq!(kept.len(), 2 * MOST, "{kept:?}");
        // Whoever reads what somebody changes meanwhile has read one or the other.
        let place = own.root().join("docs/other.md").display().to_string();
        own.program(&format!("echo now && echo more >> {place}"));
        own.sources = "0d".to_string();
        let runs = own.asked().1;
        is(&own, "now\n", runs + 1);
        // A question that this program does not know is one of a newer reader: nothing is kept of what that says.
        own.program("asks 'whose text' && echo mine");
        own.sources = "0c".to_string();
        let runs = own.asked().1;
        is(&own, "mine\n", runs + 1);
    }

    /// spec 004 FR25: of what a reader has said of many texts who asks for some of them gets their lines alone, and no reader runs.
    #[test]
    fn some_texts_are_among_all() {
        let own = Checkout::new("some");
        own.write("external/other/1.sha256", "sha256:1");
        own.write("external/other/1/a.txt", "a");
        own.program("asks 'about text' && echo '{\"text\":\"text\",\"unit\":\"1\"}' && echo '{\"text\":\"other\",\"unit\":\"2\"}'");
        let text = |name: &str| (name.to_string(), own.root().join(format!("external/{name}/1")));
        let (both, one) = ([text("text"), text("other")], [text("other")]);
        own.with(&["spec-data"], |answers, what, command| {
            let all = Asked { texts: &both, ..*what };
            assert!(answers.kept(&all).unwrap().is_none());
            assert_eq!(answers.ask(&all, command).unwrap().lines().count(), 2);
            let some = answers.kept(&Asked { texts: &one, ..*what }).unwrap();
            assert_eq!(some.as_deref(), Some("{\"text\":\"other\",\"unit\":\"2\"}\n"));
        });
    }

    /// spec 004 FR25, spec 002 FR10: what somebody has asked is given away with the counts, and everybody else takes it, as long as it holds there; what other branches have stays beside it.
    #[test]
    fn answers_are_given_away() {
        let own = Checkout::new("given");
        let counts = own.root().join("target/counts.json");
        let share = |answers: Vec<(String, String, String)>| {
            let answers =
                answers.into_iter().map(|(name, asked, said)| counts::Answer { name, asked, said }).collect();
            fs::create_dir_all(own.root().join("target")).unwrap();
            fs::write(&counts, "{}").unwrap();
            let given = counts::Given { counts: counts.to_str().unwrap(), callers: None, answers };
            counts::share(&own.scratch.0, &given).unwrap();
        };
        let forget = || fs::remove_dir_all(own.root().join(KEPT)).unwrap();
        let is = |answer: &str, runs: usize| assert_eq!(own.asked(), (answer.to_string(), runs));
        is("# Points\nwords", 1);
        let files = own.with(&["spec-data"], |answers, what, _| answers.files(what).unwrap().unwrap());
        assert!(files.0.starts_with("reader/0a-"), "{}", files.0);
        let path = |path: &Path| path.to_str().unwrap().to_string();
        share(vec![(files.0, path(&files.1), path(&files.2))]);
        forget();
        is("# Points\nwords", 1);
        // Another machine has landed since, and has given what its readers have said: both are there.
        own.scratch.git(&["update-ref", "refs/remotes/hub/counts", "refs/heads/counts"]);
        own.scratch.git(&["update-ref", "-d", "refs/heads/counts"]);
        let of_another = "{\"texts\":{\"other\":\"1 sha256:1\"},\"beside\":{},\"questions\":{}}";
        fs::write(own.root().join("target/a.asked"), of_another).unwrap();
        let other = path(&own.root().join("target/a.asked"));
        share(vec![("another/0a-1".to_string(), other.clone(), other)]);
        own.scratch.git(&["update-ref", "-d", "refs/remotes/hub/counts"]);
        forget();
        is("# Points\nwords", 1);
        // It holds as long as its questions do.
        own.write("docs/open-points.md", "# Open\n");
        forget();
        is("# Open\nwords", 2);
    }

    /// spec 004 FR25: a reader that opens something of the repository that its manifest does not name fails, and is not told that it is not there. One that only
    /// asks whether it is there is found by asking it in the checkout as well.
    #[test]
    fn a_reader_reads_nothing_that_it_does_not_name() {
        let own = Checkout::new("closed");
        own.program("cat lean/A/B.lean docs/open-points.md");
        for sees in [&["lean"][..], &["lean", "docs/other.md"], &["docs/open-points.md"]] {
            let why = format!("{:#}", own.ask(sees).unwrap_err());
            assert!(why.contains("`sees` in its Cargo.toml") && why.contains("Permission denied"), "{why}");
        }
        assert!(own.ask(&["lean", "nothing"]).is_err());
        assert!(own.ask(&["lean", "docs/open-points.md"]).is_ok());
        own.program("if test -f docs/open-points.md; then echo there; else echo no; fi");
        // Nothing of a view stays, and what its links lead to does.
        let paths = ["docs/open-points.md", "docs/pages/a.md", "lean/A/B.lean", "lean/A.lean"];
        let of_these =
            |sees: &[&str]| places(&paths, &sees.iter().map(ToString::to_string).collect::<Vec<_>>());
        let shown = |sees: &[&str]| -> Vec<String> {
            let show = |own: Place| {
                format!(
                    "{}{}{}",
                    own.path,
                    if own.is_directory { "/" } else { "" },
                    if own.is_seen { " seen" } else { "" }
                )
            };
            of_these(sees).into_iter().map(show).collect()
        };
        assert_eq!(shown(&["lean"]), ["docs/", "lean/ seen"]);
        assert_eq!(
            shown(&["docs/pages", "lean/A.lean"]),
            ["docs/open-points.md", "docs/pages/ seen", "lean/A/", "lean/A.lean seen"]
        );
        let view = View::of(own.root(), &"view".into(), &of_these(&["lean"])).unwrap();
        let place = view.place.clone();
        assert!(
            place.join("lean/A/B.lean").is_file() && fs::read(place.join("docs/open-points.md")).is_err()
        );
        drop(view);
        assert!(!place.exists() && own.root().join("lean/A/B.lean").is_file());
    }

    /// spec 004 FR25: nothing that lands rests on what was kept: the reader is asked in the checkout, where it sees everything, and an error says so when that is something else.
    #[test]
    fn what_was_kept_is_held_to_the_checkout() {
        let mut own = Checkout::new("held");
        let held = |own: &Checkout, sees: &[&str]| {
            own.with(sees, |answers, what, command| answers.held(what, what.sees.unwrap(), command))
        };
        assert_eq!(held(&own, &["spec-data"]).unwrap(), "# Points\nwords");
        own.sources = "0b".to_string();
        // It has not said what it read.
        own.program("cat $LEAN_WEB_CHECKOUT/docs/other.md");
        assert_eq!(held(&own, &["lean"]).unwrap(), "other");
        own.write("docs/other.md", "something else");
        let why = format!("{:#}", held(&own, &["lean"]).unwrap_err());
        assert!(
            why.contains("The first line that differs: `other`, and `something else` in the checkout"),
            "{why}"
        );
        // It only asks whether something is there, which it does not hear where that is closed.
        own.program("if test -f docs/open-points.md; then echo there; else echo no; fi");
        own.sources = "0c".to_string();
        let why = format!("{:#}", held(&own, &["spec-data"]).unwrap_err());
        assert!(why.contains("The first line that differs: `no`, and `there` in the checkout"), "{why}");
    }
}
