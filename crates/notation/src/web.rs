//! `notation web`: the web standards as data (spec 020 FR1).
//!
//! ```text
//! notation web text <standard>[,<standard> …] <id> …
//!                                         what the standards say, as the check reads it
//! notation web units <standard>[,<standard> …] [<id> …]
//!                                         their units, with what each waits for
//! notation web listing <standard> …       the same for many texts, with the text in front of each line
//! notation web shell                      all texts read once, and then a command on each line
//! notation web draft <standard> <id> …    the same, read with the phrasebook, to correct and commit
//! notation web fill <standard> <file> …  draft the entries of a committed file that have no steps
//! notation web check                      every committed file against its standard
//! notation web left                       the same, with the steps that are left out
//! notation web lists                      the same, and write `missing.txt`
//! notation web stops [<standard> …]       which steps no run gets past, as far as they show it, and what comes there;
//!                                         `web stops values <operation> …`: what an operation gets and gives
//! notation web members [<standard> …]     the members of the interfaces that nobody has written the steps of
//! notation web passed <standard> …       the wordings with a link that nothing in their meaning calls, for
//!                                         `passed-over.txt`
//! notation web beside <standard> <file> …  committed files with the standard's words beside every step, for
//!                                         whoever reads them
//! ```
//!
//! `docs/notation.md` has the others, with which a text is read in bulk and its sentences outside of the lists are marked. Nearly all of the time of a call goes into
//! reading the texts, so twenty names in one call take as long as one.
//!
//! A transcription is `spec-data/<standard>/<version>/<section>.notation`. Its entries are like the
//! clauses of ECMA-262's files, and each says where its words come from:
//!
//! ```text
//! clause concept-event-listener-flatten: To flatten _options_:
//!
//!   operation FlattenOptions(options)
//!     if options is a Boolean then return options
//!     return options.[[capture]]
//!
//! prose concept-tree-root: The root of an object is itself, if its parent is null, or else …
//!
//!   operation Root(object)
//!     …
//! ```
//!
//! - `clause`: an algorithm the standard writes as steps. The words after the id introduce it, and the
//!   check compares them and every step. What follows them in the same paragraph is the only step.
//! - `prose`: a definition the standard gives in a sentence. The check compares the sentence, which is
//!   quoted whole, and a reader compares the steps with it.
//! - `open`: what the standard leaves to the user agent, with its words, and `chosen: …` for what a page of ours has. Only
//!   here can an answer be the same whatever is asked.
//! - `own`: an algorithm no standard gives, with the reason for it (`spec-data/page/`).
//!
//! A step that a standard has and the entry has not is `untranscribed`, and a run that gets there stops. An argument that a
//! reading never looks at is in a line `ignores <names>: <why>`. `missing.txt` lists the steps that are left out: `notation web lists`
//! writes it, and `gen --check` compares it, so that it does not grow without being seen. What the text says outside of its lists has a
//! mark, and every unit a second reader (`web/outside.rs`).
//!
//! The check reads every line of the standard with the phrasebook, and what it reads has to be the
//! committed step and nothing else. So a step can not say something its standard does not, no two
//! constructs with the same words can be mixed up, and no list of wordings is kept.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use anyhow::{Context, Result, bail, ensure};
use notation::idl::{self, Idl};
use notation::library::{self, in_parallel};
use notation::prose::{Text, sentences};
use notation::whatwg::{self, Listed, Lost, OtherKind, Standard, Step};
use versions::{VersionSet, Versions};

mod back;
mod declared;
mod ends;
mod fields;
mod grammars;
mod kinds;
mod names;
mod numbered;
mod outside;
mod passed;
mod said;
mod tables;
mod values;
pub use outside::units;

use crate::aliases;
use crate::arguments;
use crate::before;
use crate::bulk;
use crate::calls::{Defined, Name};
use crate::code::{self, Code, Definitions, Module};
use crate::corrections::{self, Correction};
use crate::coverage::{self, Unit};
use crate::edition::{self, Edition, Transcribed};
use crate::file::{self, Clause, Header, Item, Kind};
use crate::flow::value::Name as Interned;
use crate::idl_grammar;
use crate::indexes;
use crate::layers;
use crate::layout::Words;
use crate::phrase::Phrasebook;
use crate::print;
use crate::program::{self, Files, Target};
use crate::read::{self, Language, Own};
use crate::realm;
use crate::suffixes;
use crate::term::{BEFORE, Line, SEVERAL, Term, UNTRANSCRIBED, untranscribed};
use crate::texts::Read;
use crate::trace::Cost;
use crate::vocabulary::{self, Meaning, OfItself, Vocabulary};

/// The standard whose words every web standard uses.
const INFRA: &str = "infra";

/// The directory of the algorithms no standard gives.
const OWN: &str = "page";

/// Where the words of an entry come from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    Clause,
    Prose,
    Open,
    Own,
    /// An operation of ours beside a definition, for what several sentences say with it. It is no transcription of the definition.
    Helper,
    /// The rows of a table that the page has in a fixed form. Nobody writes these (`web/tables.rs`).
    Data,
}

const SOURCES: &[(Source, &str)] = &[
    (Source::Clause, "clause"),
    (Source::Prose, "prose"),
    (Source::Open, "open"),
    (Source::Own, "own"),
    (Source::Helper, "helper"),
    (Source::Data, "data"),
];

/// How a standard says that something is for the user agent to decide.
const OPEN: &[&str] = &[
    "implementation-defined",
    // CSS Transforms 2 §9.
    "implementation-dependent",
    // SVG 2 §4.3.5.
    "an implementation specific string",
    "user agent",
    "User agents",
    "ptionally",
    " may ",
    "random",
    "as an exercise ",
    "underspecified",
    // WebGPU §4.3, §17.2.1, §22.3 and §10.2.1.
    "optimal for displaying WebGPU canvases on this system",
    // CSS Values 4 §6.2.
    "it is recommended ",
    // CSS Variables 1 §3.3.
    "UA-defined",
    // Selectors 4 §9.4.
    "using a variety of heuristics",
    "to some uniform precision",
    "be any one of the items",
    "result from the implementation of",
    "may be the memory allocated by",
    "an imposed limit",
    "is not defined in this specification",
    " is undefined",
    // CSS 2 §10.3.5.
    "does not define the exact algorithm",
    "an approximation can be used",
    // Streams §4.9.1, ReadableStreamPipeTo.
    "there is flexibility in how this is done",
    // HTML §4.10.4.
    "should match the platform",
    "with the constraint that this is to be consistent",
    // HTML §4.10.20, about the direction of a selection.
    "if the platform supports that direction",
    // HTML §6.6.4, and §6.6.6 about `Window.focus()`.
    "platform-specific conventions",
    // The algorithms beside UI Events, §10.9 and §10.11.
    "defined by the User Agent",
    "If native platform has ",
    "user agents are encouraged",
];

/// One entry of a transcription.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub source: Source,
    /// The id of the definition, and what the algorithm is.
    pub clause: Clause,
    /// The standard's words that introduce it, or the definition itself.
    pub words: String,
    /// The arguments that a reading never looks at, and why: `ignores realm: a page has one`.
    pub ignores: Vec<String>,
    pub why: String,
    /// What is decided where the standard leaves it open, and what a page can see of it.
    pub chosen: String,
}

/// One file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Section {
    /// The name of the file, which is the id of the section.
    pub name: String,
    pub entries: Vec<Entry>,
}

/// What is in front of the steps of an entry.
struct Head {
    source: Source,
    words: String,
    ignores: Vec<String>,
    why: String,
    chosen: String,
}

/// Read a transcription file.
pub fn parse(text: &str) -> Result<Vec<Entry>> {
    let mut heads = Vec::new();
    let mut plain = String::new();
    for (i, line) in text.lines().enumerate() {
        // Which sentences somebody has held it to is no part of it.
        let (line, _) = numbered::apart(line);
        let at = || format!("line {}: `{line}`", i + 1);
        if let Some(rest) = line.strip_prefix("  ignores ") {
            let (names, why) = rest.split_once(": ").with_context(at)?;
            let head: &mut Head = heads.last_mut().with_context(at)?;
            ensure!(
                head.ignores.is_empty() && !why.trim().is_empty(),
                "one `ignores`, with its reason, {}",
                at()
            );
            (head.ignores, head.why) = (names.split(", ").map(str::to_string).collect(), why.to_string());
            plain.push('\n');
            continue;
        }
        if let Some(chosen) = line.strip_prefix("  chosen: ") {
            let head = heads.last_mut().with_context(at)?;
            ensure!(head.chosen.is_empty(), "one `chosen`, {}", at());
            head.chosen = chosen.trim().to_string();
            plain.push('\n');
            continue;
        }
        if line.is_empty() || line.starts_with([' ', '#']) {
            // A comment keeps its line, so that messages have the right numbers.
            plain.push_str(if line.starts_with('#') { "" } else { line });
            plain.push('\n');
            continue;
        }
        let (word, rest) = line.split_once(' ').with_context(at)?;
        let (source, _) = SOURCES.iter().find(|(_, w)| *w == word).with_context(|| {
            format!("expected `clause`, `prose`, `open`, `helper`, `own` or `data`, {}", at())
        })?;
        let (id, words) =
            rest.split_once(": ").with_context(|| format!("no words after the id, {}", at()))?;
        let words = words.to_string();
        heads.push(Head {
            source: *source,
            words,
            ignores: vec![],
            why: String::new(),
            chosen: String::new(),
        });
        plain.push_str(&format!("clause {id}\n"));
    }
    let clauses = file::parse(&plain)?;
    ensure!(clauses.len() == heads.len(), "an entry without its line");
    let entries = clauses.into_iter().zip(heads);
    let entry = |(clause, head): (Clause, Head)| {
        let Head { source, words, ignores, why, chosen } = head;
        Entry { source, clause, words, ignores, why, chosen }
    };
    Ok(entries.map(entry).collect())
}

/// Write a transcription file, without its comments.
pub fn show(entries: &[Entry]) -> String {
    let mut out = String::new();
    for entry in entries {
        if !out.is_empty() {
            out.push('\n');
        }
        let (_, word) = SOURCES.iter().find(|(s, _)| *s == entry.source).expect("every source has a word");
        let text = file::show(std::slice::from_ref(&entry.clause));
        let (_, body) = text.split_once('\n').expect("a clause has its first line");
        let ignores = match entry.ignores.as_slice() {
            [] => String::new(),
            names => format!("  ignores {}: {}\n", names.join(", "), entry.why),
        };
        let chosen = match entry.chosen.as_str() {
            "" => String::new(),
            chosen => format!("  chosen: {chosen}\n"),
        };
        out.push_str(&format!("{word} {}: {}\n{ignores}{chosen}{body}", entry.clause.id, entry.words));
    }
    out
}

/// Everything about a text of the web: what it says, its words, its transcription.
struct Web {
    /// `dom`, or `page` for our own algorithms.
    name: String,
    title: String,
    version: String,
    /// Our own algorithms have none.
    standard: Option<Standard>,
    data: PathBuf,
    book: Phrasebook,
}

/// The texts of the web that are pinned, those that the others call in front, and then our own algorithms.
struct Library<'a> {
    /// The inputs of the project, and the set of them whose texts these are.
    inputs: &'a Versions,
    versions: VersionSet<'a>,
    webs: Vec<Web>,
    /// The definitions that the texts' algorithms call, by what their steps link to.
    called: BTreeSet<String>,
    /// What the definitions mean, what the texts declare in IDL and the names of ECMA-262's operations, once somebody has asked.
    vocabulary: OnceLock<Arc<Vocabulary>>,
    idl: OnceLock<Arc<Idl>>,
    /// What each text declares in the syntax of its time and nobody declares otherwise, by its name.
    of_their_time: OnceLock<BTreeMap<String, Idl>>,
    language: OnceLock<Vec<Header>>,
    /// The names of the fields that ECMA-262 has: those that a clause lists, and those in its steps.
    fields_of_the_language: OnceLock<BTreeSet<Interned>>,
    /// The headers of the texts that came after ECMA-262's edition.
    later: OnceLock<Vec<Header>>,
    /// Which units of ECMA-262 define what the texts call of it.
    defined: OnceLock<Defined>,
    /// What the meanings of the definitions come from beside the texts, as it was read last.
    headers: Vec<String>,
}

impl<'a> Library<'a> {
    /// Every text with what it says.
    fn read(root: &Path, versions: &'a Versions) -> Result<Library<'a>> {
        let set = versions.set(versions::DEFAULT_SET)?;
        let texts = library::pinned(versions, &set)?;
        library::known(&texts)?;
        let standards = library::read(versions, &set, &texts)?;
        // The first who asks computes it, and here all processors do.
        in_parallel(&standards, |standard| standard.lists().len());
        let mut out = Library::with(
            root,
            versions,
            set,
            texts.into_iter().zip(standards.into_iter().map(Some)).collect(),
        )?;
        out.called = out.calls();
        Ok(out)
    }

    /// The same, with what the texts call of ECMA-262. It needs nothing of theirs, and takes as long as all of them.
    fn read_with_the_language(root: &Path, versions: &'a Versions) -> Result<Library<'a>> {
        let set = versions.set(versions::DEFAULT_SET)?;
        std::thread::scope(|scope| {
            let defined = scope.spawn(|| defined_in_the_language(versions, &set));
            let headers = scope.spawn(|| language_headers(&set));
            let library = Library::read(root, versions)?;
            let of_no_other = "nobody else has asked yet";
            let defined = defined.join().expect("no thread ends early")?;
            library.defined.set(defined).ok().context(of_no_other)?;
            let headers = headers.join().expect("no thread ends early")?;
            library.language.set(headers).ok().context(of_no_other)?;
            Ok(library)
        })
    }

    /// What is called by the algorithms that are to be done, and by those that these call. CSP's section about the other standards says
    /// that it is informative, and it has the steps that Fetch and HTML call.
    fn calls(&self) -> BTreeSet<String> {
        fn links(standard: &str, steps: &[Step], out: &mut Vec<String>) {
            for step in steps {
                out.extend(vocabulary::targets(standard, &step.text));
                links(standard, &step.body, out);
            }
        }
        let mut waiting: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut next: Vec<String> = Vec::new();
        for (web, page) in self.webs.iter().filter_map(|web| Some((web, web.standard.as_ref()?))) {
            for listed in page.lists() {
                let mut out = Vec::new();
                links(&web.name, &listed.algorithm.steps, &mut out);
                match listed.aside {
                    None => next.extend(out),
                    Some(_) => waiting.entry(format!("{}#{}", web.name, listed.id)).or_default().extend(out),
                }
            }
        }
        let mut called = BTreeSet::new();
        while let Some(target) = next.pop() {
            next.extend(waiting.remove(&target).unwrap_or_default());
            called.insert(target);
        }
        called
    }

    /// Why a list of steps is none of a text's algorithms, when it is not.
    fn excluded(&self, web: &Web, listed: &Listed) -> Option<&'static str> {
        let none = web.has_no_steps(listed).then_some("a list that says what there is, and has no steps");
        none.or(listed.aside.filter(|_| !self.called.contains(&format!("{}#{}", web.name, listed.id))))
    }

    /// Only the texts with a transcription, for what does not look at what they say.
    fn transcribed(root: &Path, versions: &'a Versions) -> Result<Library<'a>> {
        let set = versions.set(versions::DEFAULT_SET)?;
        let mut texts = library::pinned(versions, &set)?;
        texts.retain(|text| library::is_transcribed(&library::data(root, &text.name, &text.version)));
        Library::with(root, versions, set, texts.into_iter().map(|text| (text, None)).collect())
    }

    fn with(
        root: &Path,
        inputs: &'a Versions,
        versions: VersionSet<'a>,
        texts: Vec<(library::Pinned, Option<Standard>)>,
    ) -> Result<Library<'a>> {
        // A text that nobody has written phrases for is read with those of the Infra Standard.
        let words =
            |data: &Path| if data.is_dir() { Phrasebook::of(data) } else { Ok(Phrasebook::default()) };
        let infra = words(&library::data(root, INFRA, versions.version(INFRA)?))?;
        let webs = library::each_in_parallel(texts, |(text, standard)| {
            let data = library::data(root, &text.name, &text.version);
            Ok(Web {
                title: format!("{}, {}", text.title, text.version),
                standard,
                book: if text.name == INFRA { words(&data)? } else { words(&data)?.then(infra.clone()) },
                data,
                name: text.name,
                version: text.version,
            })
        });
        let mut webs = webs.into_iter().collect::<Result<Vec<_>>>()?;
        let data = root.join("spec-data").join(OWN);
        if data.is_dir() {
            webs.push(Web {
                name: OWN.into(),
                title: "The page".into(),
                version: String::new(),
                standard: None,
                book: Phrasebook::of(&data)?.then(infra),
                data,
            });
        }
        let (vocabulary, idl, language) = (OnceLock::new(), OnceLock::new(), OnceLock::new());
        Ok(Library {
            inputs,
            versions,
            webs,
            called: BTreeSet::new(),
            vocabulary,
            idl,
            of_their_time: OnceLock::new(),
            language,
            fields_of_the_language: OnceLock::new(),
            later: OnceLock::new(),
            defined: OnceLock::new(),
            headers: vec![],
        })
    }

    /// Take the phrasebooks and the transcriptions as they are on the disk now. What the definitions mean is asked again when their
    /// `[definitions]` or the headers of the entries are others.
    fn read_the_words_again(&mut self, root: &Path) -> Result<()> {
        let infra = Phrasebook::of(&library::data(root, INFRA, self.versions.version(INFRA)?))?;
        let mut headers = Vec::new();
        for web in &mut self.webs {
            let own = if web.data.is_dir() { Phrasebook::of(&web.data)? } else { Phrasebook::default() };
            headers.push(format!("{:?}", own.definitions));
            headers.extend(
                web.headers()?
                    .iter()
                    .filter(|section| !section.name.starts_with(BULK))
                    .map(|section| show(&section.entries)),
            );
            web.book = if web.name == INFRA { own } else { own.then(infra.clone()) };
        }
        if headers != self.headers {
            self.vocabulary.take();
            self.headers = headers;
        }
        Ok(())
    }

    /// The names of ECMA-262's operations.
    fn language_names(&self) -> Result<BTreeSet<String>> {
        Ok(self.language_headers()?.iter().map(|header| header.name.clone()).collect())
    }

    /// The headers of ECMA-262's algorithms.
    fn language_headers(&self) -> Result<&[Header]> {
        if self.language.get().is_none() {
            let headers = language_headers(&self.versions)?;
            self.language.get_or_init(|| headers);
        }
        Ok(self.language.get().expect("just set"))
    }

    /// The names of the fields that ECMA-262 has.
    fn fields_of_the_language(&self) -> Result<&BTreeSet<Interned>> {
        if self.fields_of_the_language.get().is_none() {
            let edition =
                Edition::new(self.versions.version("ecma262")?, &self.versions.directory("ecma262")?);
            let names = fields::names_in(&edition.read()?);
            self.fields_of_the_language.get_or_init(|| names);
        }
        Ok(self.fields_of_the_language.get().expect("just set"))
    }

    /// Those of the texts that came after the edition, the draft of the next one and TC39's proposals, for what a program with them calls.
    fn later_headers(&self) -> Result<&[Header]> {
        if self.later.get().is_none() {
            let edition =
                Edition::new(self.versions.version("ecma262")?, &self.versions.directory("ecma262")?);
            let texts = layers::texts(&edition, &layers::layers(&edition)?, self.inputs)?;
            let texts = in_parallel(&texts, Read::new).into_iter().collect::<Result<Vec<_>>>()?;
            let headers = texts.iter().flat_map(|text| headers_in(&text.transcribed)).cloned().collect();
            self.later.get_or_init(|| headers);
        }
        Ok(self.later.get().expect("just set"))
    }

    /// Which units of ECMA-262 define what the texts call of it.
    fn defined(&self) -> Result<&Defined> {
        if self.defined.get().is_none() {
            let defined = defined_in_the_language(self.inputs, &self.versions)?;
            self.defined.get_or_init(|| defined);
        }
        Ok(self.defined.get().expect("just set"))
    }

    fn web(&self, name: &str) -> Result<&Web> {
        self.webs.iter().find(|web| web.name == name).with_context(|| format!("no text `{name}` is pinned"))
    }

    /// The texts of a word: `dom`, or `dom,fetch`.
    fn named(&self, names: &str) -> Result<Vec<&Web>> {
        names.split(',').filter(|name| !name.is_empty()).map(|name| self.web(name)).collect()
    }

    /// Whether a link to `text#id` means a section, a property or an element, and none of the sentences about it.
    fn is_a_thing(&self, target: &str) -> bool {
        let Some((text, id)) = target.split_once('#') else { return false };
        let page = self.webs.iter().find(|web| web.name == text).and_then(|web| web.standard.as_ref());
        page.is_some_and(|page| page.is_a_thing(id))
    }

    /// The texts with these names, or all of them.
    fn wanted(&self, names: &[&str]) -> Result<Vec<&Web>> {
        match names.is_empty() {
            true => Ok(self.webs.iter().filter(|web| web.name != OWN).collect()),
            false => names.iter().map(|name| self.web(name)).collect(),
        }
    }
}

impl Web {
    /// How its sentences are read.
    fn language<'a>(&'a self, vocabulary: &'a Vocabulary) -> Language<'a> {
        Language { book: &self.book, vocabulary, standard: &self.name, own: None }
    }

    fn standard(&self) -> Result<&Standard> {
        self.standard.as_ref().context("our own algorithms have no text")
    }

    /// The transcription, by file.
    fn sections(&self) -> Result<Vec<Section>> {
        self.sections_of(str::to_string)
    }

    /// The headers of the entries of every file, also of one that is being drafted: `web fill` writes the steps of its entries, and
    /// each has to know what the others are called.
    fn headers(&self) -> Result<Vec<Section>> {
        self.sections_of(headers_of)
    }

    fn sections_of(&self, text: impl Fn(&str) -> String) -> Result<Vec<Section>> {
        let mut out = Vec::new();
        for path in if self.data.is_dir() { edition::sorted(&self.data)? } else { vec![] } {
            if path.extension().is_none_or(|e| e != "notation") {
                continue;
            }
            let entries =
                parse(&text(&edition::read(&path)?)).with_context(|| format!("in {}", path.display()))?;
            let name = path.file_stem().and_then(|n| n.to_str()).context("a file name")?.to_string();
            out.push(Section { name, entries });
        }
        Ok(out)
    }
}

/// A file with every entry as its first line and its header, and with no steps.
fn headers_of(text: &str) -> String {
    let mut out = String::new();
    for line in text.lines() {
        let (line, _) = numbered::apart(line);
        let word = line.split(' ').next().unwrap_or("");
        if SOURCES.iter().any(|(_, w)| *w == word) {
            // One without its words yet: `clause string-concatenate`.
            let words = if line.contains(": ") { "" } else { ": (a draft)" };
            out.push_str(&format!("{line}{words}\n"));
        } else if line.starts_with("  operation ") {
            out.push_str(&format!("\n{line}\n    {UNTRANSCRIBED}\n\n"));
        }
    }
    out
}

/// Something that a command needs until it ends, and that nobody takes apart then: for what is read of all texts that takes a second and a half.
pub fn to_the_end<T>(it: T) -> std::mem::ManuallyDrop<T> {
    std::mem::ManuallyDrop::new(it)
}

/// Run a `web` command; `false` when it found something wrong.
pub fn run(versions: &Versions, names: &[&str]) -> Result<bool> {
    let root = Path::new(".");
    let (command, names) = names.split_first().context("a command: text, draft, fill or check")?;
    if *command == "missing" {
        return missing(&Library::transcribed(root, versions)?, names).map(|()| true);
    }
    if *command == "fields" {
        // `web fields`: those that steps use and nothing names.
        return unnamed(&Library::read(root, versions)?).map(|()| true);
    }
    if let ["todo", standard, range @ ..] = [&[*command], names].concat().as_slice()
        && !range.is_empty()
    {
        return crate::todo::show(standard, range).map(|()| true);
    }
    let read = if needs_the_language(command) { Library::read_with_the_language } else { Library::read };
    let mut library = to_the_end(read(root, versions)?);
    if *command == "shell" {
        return shell(root, &mut library).map(|()| true);
    }
    let is_well = execute(&library, command, names)?;
    in_one_call(command, names).iter().for_each(|how| eprintln!("({how})"));
    Ok(is_well)
}

/// How several things are asked for in one call, for whoever has asked for one: nearly all of the time goes into reading the texts, and that is the same for twenty.
fn in_one_call(command: &str, names: &[&str]) -> Option<String> {
    let how = match (command, names) {
        ("text" | "units", [text, _]) => format!(
            "`web {command} {text} <id> <id> …`, and `web {command} {text},<text> <id> …` for several texts"
        ),
        ("units", [text]) => format!(
            "`web units {text},<text>,… `, and `web listing {text} <text> …` with the text in front of each line"
        ),
        ("agree", [lane, text, _]) => format!("`web agree {lane} {text} <unit> <unit> …`"),
        ("check" | "listing", [text]) => format!("`web {command} {text} <text> …`"),
        ("mark", [text, file]) => format!("`web mark {text} {file} <text> <file> …`"),
        _ => return None,
    };
    Some(format!(
        "twenty take as long as one: {how}; whoever asks again and again starts `web shell`, and writes a command on each line"
    ))
}

/// `web shell`: the texts are read once, and then each line of the input is a `web` command. What has spaces stands between quotes. The
/// phrasebooks and the transcriptions are read anew for each.
fn shell(root: &Path, library: &mut Library) -> Result<()> {
    println!("ready");
    for line in std::io::stdin().lines() {
        let line = line?;
        // Two quotes one after the other are one that is meant.
        let mut words: Vec<String> = Vec::new();
        for (i, part) in line.replace("''", "\u{0}").split('\'').enumerate() {
            let part = part.replace('\u{0}', "'");
            match i % 2 {
                0 => words.extend(part.split_whitespace().map(str::to_string)),
                _ => words.push(part),
            }
        }
        let Some((command, names)) = words.split_first() else { continue };
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        library.read_the_words_again(root)?;
        match execute(library, command, &names) {
            Ok(true) => println!("done"),
            Ok(false) => println!("done, and something is wrong"),
            Err(e) => println!("done, but: {e:#}"),
        }
    }
    Ok(())
}

/// Whether a command counts the units of texts.
fn counts_units(command: &str) -> bool {
    ["units", "listing", "mark", "agree", "wordings"].contains(&command)
}

/// Whether a command wants to know which units of ECMA-262 define what the texts call: these are read beside the texts then, and not behind them.
fn needs_the_language(command: &str) -> bool {
    counts_units(command) || ["check", "left", "lists", "passed"].contains(&command)
}

/// Run a command on the texts.
fn execute(library: &Library, command: &str, names: &[&str]) -> Result<bool> {
    let command = &command;
    let shows =
        [("check", Show::Wrong), ("left", Show::LeftOut), ("lists", Show::Lists), ("passed", Show::Passed)];
    if let Some((_, show)) = shows.iter().find(|(name, _)| name == command) {
        return check(library, names, *show);
    }
    if *command == "stops" {
        return kinds::stops(library, names);
    }
    if *command == "members" {
        // `web members [<text> …]`: those of the interfaces that nobody has written the steps of, by the definition that the name leads to.
        for (link, all) in declared::without_steps(library, Path::new("."))? {
            let text = link.split('#').next().unwrap_or_default();
            if names.is_empty() || names.contains(&text) {
                println!("{link}\t{}", all.into_iter().collect::<Vec<_>>().join(", "));
            }
        }
        return Ok(true);
    }
    if *command == "loose" {
        return loose(library, names).map(|()| true);
    }
    if *command == "rest" {
        return rest(library, names).map(|()| true);
    }
    if *command == "read" {
        // `web read <standard> <text>…`: what the phrasebook makes of a line.
        let (standard, texts) = names.split_first().context("a standard and lines of text")?;
        let web = library.web(standard)?;
        let words = vocabulary(library)?;
        for text in texts {
            println!("{text}");
            let text = Text::marked(text);
            let readings = read::every(web.language(&words), "line", &text)?;
            readings.iter().for_each(|(term, cost)| println!("  {cost} {}", print::step(term)));
            if readings.is_empty() {
                println!("  ⟶ {}", read::stuck(web.language(&words), &text));
            }
        }
        return Ok(true);
    }
    if *command == "text" {
        // `web text <standard>[,<standard> …] <id> …`
        let (standards, ids) = names.split_first().context("web text <standard>[,<standard> …] <id> …")?;
        let pages = library.named(standards)?.into_iter().map(Web::standard).collect::<Result<Vec<_>>>()?;
        let (shown, are_all_there) = said_for(&pages, ids);
        print!("{shown}");
        return Ok(are_all_there);
    }
    if *command == "words" {
        // `web words [<standard>…]`: what the links to each definition mean.
        let book = vocabulary(library)?;
        for (target, meaning) in book.iter() {
            if names.is_empty()
                || names.iter().any(|name| target.starts_with(&format!("{name}#")) || target == name)
            {
                println!("{target}: {meaning:?}");
            }
        }
        println!("{} definitions", book.len());
        return Ok(true);
    }
    if *command == "step" {
        // `web step <standard> <id> <place>`: every reading of a step of the standard, with what its links mean and what each costs.
        let [standard, id, place] = names else { bail!("web step <standard> <id> <place>") };
        let web = library.web(standard)?;
        let words = vocabulary(library)?;
        let page = web.standard()?;
        let algorithm = page.algorithm(id)?;
        let mut steps: &[Step] = &algorithm.steps;
        let mut step: Option<&Step> = None;
        for part in place.split('.') {
            let at: usize = part.parse().with_context(|| format!("`{place}` is no place of a step"))?;
            step =
                Some(steps.get(at.wrapping_sub(1)).with_context(|| format!("`{id}` has no step {place}"))?);
            steps = &step.expect("just found").body;
        }
        let text = &step.context("a place")?.text;
        println!("{text}");
        for target in vocabulary::targets(standard, text) {
            println!("  {target}: {:?}", words.meaning(&target));
        }
        for (term, cost) in read::every(web.language(&words), "line", text)? {
            println!("{cost:6} {}", print::step(&term));
        }
        println!("       {}", read::stuck(web.language(&words), text));
        return Ok(true);
    }
    if *command == "unknown" {
        // `web unknown`: the definitions without a meaning that steps link to, with how many steps do, and the sentence of each.
        let words = vocabulary(library)?;
        let mut out: BTreeMap<String, (usize, BTreeSet<String>)> = BTreeMap::new();
        let mut sentences: BTreeMap<String, String> = BTreeMap::new();
        for web in library.wanted(&[])? {
            let (name, page) = (&web.name, web.standard()?);
            sentences.extend(
                page.definitions()
                    .into_iter()
                    .map(|d| (format!("{name}#{}", d.id), format!("[{}] {}", d.kind, d.text))),
            );
            let mut texts = Vec::new();
            page.lists().iter().for_each(|listed| texts_of(&listed.algorithm.steps, &mut texts));
            for text in texts {
                for link in text.links() {
                    let target = vocabulary::target(name, &link.target);
                    if words.meaning(&target).is_none() {
                        let entry = out.entry(target).or_default();
                        entry.0 += 1;
                        entry.1.insert(text[link.start..link.end].to_string());
                    }
                }
            }
        }
        for (target, (n, said)) in out {
            let said: Vec<String> = said.into_iter().take(4).collect();
            println!(
                "{n}\t{target}\t{}\t{}",
                said.join(" | "),
                sentences.get(&target).map_or("", String::as_str)
            );
        }
        return Ok(true);
    }
    if *command == "gain" {
        // `web gain <file>`: for each line `these words ⇒ others`, how many sentences are read with the others that are not without them.
        let [file] = names else { bail!("a file with lines `these words ⇒ others`") };
        return gain(library, &std::fs::read_to_string(file)?).map(|()| true);
    }
    if *command == "borrow" {
        // `web borrow`: the sentences that no phrase of their own text reads, and one of another text does.
        let words = vocabulary(library)?;
        let mut union = Phrasebook::default();
        for web in library.wanted(&[])? {
            if web.data.join("phrasebook.txt").is_file() && web.name != INFRA {
                union = union.then(Phrasebook::of(&web.data)?);
            }
        }
        for web in library.wanted(names)? {
            let mut texts = Vec::new();
            for listed in
                web.standard()?.lists().iter().filter(|listed| library.excluded(web, listed).is_none())
            {
                texts_of(&listed.algorithm.steps, &mut texts);
            }
            let book = web.book.clone().then(union.clone());
            let more = Language { book: &book, vocabulary: &words, standard: &web.name, own: None };
            let found = in_parallel(&texts, |text| {
                let mut out = Vec::new();
                if read_step(web.language(&words), &Step { label: None, text: text.clone(), body: vec![] })
                    .is_some()
                {
                    return out;
                }
                for part in sentences(text) {
                    if readings(web.language(&words), &part).is_ok_and(|read| read.is_empty())
                        && let Ok(read) = readings(more, &part)
                        && let [one] = read.as_slice()
                    {
                        out.push((part, print::step(one)));
                    }
                }
                out
            });
            for (part, reading) in found.into_iter().flatten() {
                println!("{}\t{part}\t{reading}", web.name);
            }
        }
        return Ok(true);
    }
    if *command == "others" {
        // `web others <standard>`: what the text says outside its lists of steps.
        for web in library.wanted(names)? {
            for other in web.standard()?.others() {
                println!(
                    "{:?}\t{}\t{}\t{:?}\t{}",
                    other.kind,
                    other.heading,
                    other.aside.unwrap_or(""),
                    other.ids,
                    other.text.split_whitespace().collect::<Vec<_>>().join(" ")
                );
            }
        }
        return Ok(true);
    }
    if *command == "quote" {
        // `web quote <text> <file> …`: the entries in transcription files whose words end in `…` get all the words of the unit that they name.
        let (text, files) = names.split_first().context("a text and its files")?;
        let web = library.web(text)?;
        for file in files {
            let path = web.data.join(format!("{file}.notation"));
            let all = quoted(web.standard()?, &edition::read(&path)?);
            edition::write(&path, &all.with_context(|| format!("in {}", path.display()))?)?;
        }
        return Ok(true);
    }
    if *command == "tables" {
        // `web tables [<text>…]`: what the tables of a fixed form give, in every text that is pinned, and those that are not read, with the reason.
        let mut all: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
        let mut others = 0;
        for web in library.wanted(names)? {
            let forms = web.standard()?.forms();
            for (words, why) in &forms.others {
                println!("{}: {why}\n    {}", web.name, words.chars().take(160).collect::<String>());
            }
            others += forms.others.len();
            for (name, table) in &forms.tables {
                let one = all.entry(name).or_default();
                *one = (one.0 + 1, one.1 + table.rows.len());
                if !names.is_empty() {
                    println!(
                        "{}: {name}: {} rows with {}",
                        web.name,
                        table.rows.len(),
                        table.columns.join(", ")
                    );
                }
            }
        }
        for (name, (texts, rows)) in all {
            println!("{name}: {rows} rows in {texts} texts");
        }
        println!("{others} are not read");
        return Ok(true);
    }
    if *command == "lost" {
        // `web lost [<text>…]`: the words that nothing has, in every text that is pinned, with a transcription or without one.
        let mut texts = (0, 0);
        for web in library.wanted(names)? {
            let lost = web.standard()?.lost();
            for Lost { heading, words, .. } in &lost {
                println!("{} {heading}: {words}", web.name);
            }
            texts = (texts.0 + 1, texts.1 + usize::from(!lost.is_empty()));
        }
        println!("{} texts, {} with words that nothing has", texts.0, texts.1);
        return Ok(true);
    }
    if *command == "back" {
        // `web back <text> …`: the steps that are not printed back, and why.
        let words = vocabulary(library)?;
        for web in library
            .wanted(names)?
            .into_iter()
            .filter(|web| !web.version.is_empty() && library::is_transcribed(&web.data))
        {
            let back = back::back(web, &words)?;
            for (place, text, why) in &back.wrong {
                println!("{} {place}: {why}\n    {text}", web.name);
            }
            println!(
                "{}: {} sentences printed back with {} wordings, {} not, {} left out",
                web.name,
                back.same,
                back.dictionary.len(),
                back.wrong.len(),
                back.left_out
            );
        }
        return Ok(true);
    }
    if counts_units(command) {
        let outside = outside::Outside::new(library, Path::new("."), crate::known::inputs(library.inputs)?)?;
        match (*command, names) {
            // `web listing <text> …`: the units of several texts, each on a line that begins with its text.
            ("listing", texts) => {
                let texts: Vec<&Web> = texts.iter().map(|text| library.web(text)).collect::<Result<_>>()?;
                for lines in in_parallel(&texts, |web| outside::listed(&outside, web)) {
                    print!("{}", lines?);
                }
            }
            // `web units <text>[,<text> …] [<unit> …]`: those of these names that one of the texts has, or all.
            ("units", [texts, units @ ..]) => {
                let texts = library.named(texts)?;
                let shown = in_parallel(&texts, |web| outside::units_shown(&outside, web, units));
                let mut found: BTreeSet<&str> = BTreeSet::new();
                for (web, shown) in texts.iter().zip(shown) {
                    let (shown, of) = shown?;
                    if texts.len() > 1 && !shown.is_empty() {
                        println!("# {}", web.name);
                    }
                    print!("{shown}");
                    found.extend(of);
                }
                for name in units.iter().filter(|name| !found.contains(*name)) {
                    println!("== {name}: no unit has this name, and no heading of one");
                }
            }
            ("wordings", [text]) => outside::wordings(&outside, library.web(text)?)?,
            // `web mark <text> <file> [<text> <file> …]`: each text by itself, so what is wrong with one leaves the others as they were.
            ("mark", names) if !names.is_empty() && names.len().is_multiple_of(2) => {
                let pairs: Vec<(&Web, &str)> = names
                    .chunks(2)
                    .map(|pair| Ok((library.web(pair[0])?, pair[1])))
                    .collect::<Result<_>>()?;
                let done = in_parallel(&pairs, |(web, file)| {
                    outside::mark(&outside, web, &edition::read(Path::new(file))?)
                });
                let wrong: Vec<String> =
                    done.into_iter().filter_map(|one| one.err().map(|error| format!("{error:#}"))).collect();
                ensure!(wrong.is_empty(), "{}", wrong.join("\n"));
            }
            ("agree", [lane, text, units @ ..]) => outside::agree(&outside, lane, library.web(text)?, units)?,
            _ => bail!(
                "web units <text>[,<text> …] [<unit> …], web listing <text> …, web mark <text> <file> [<text> <file> …], web wordings <text> or \
                 web agree <lane> <text> [<unit> …] [--but <unit> …]"
            ),
        }
        return Ok(true);
    }
    if *command == "uses" {
        // `web uses <definition>…`: the sentences of all texts that link to one of these, as a phrasebook writes the link, with the reading of
        // each or where it stops, and how many are the same.
        let words = vocabulary(library)?;
        let mut out: BTreeMap<(String, String), usize> = BTreeMap::new();
        for web in library.wanted(&[])? {
            let mut texts = Vec::new();
            web.standard()?.lists().iter().for_each(|listed| texts_of(&listed.algorithm.steps, &mut texts));
            let sentences: Vec<Text> = texts.iter().flat_map(sentences).collect();
            let is_one = |text: &Text| {
                text.links()
                    .iter()
                    .any(|link| names.contains(&vocabulary::target(&web.name, &link.target).as_str()))
            };
            for text in sentences.iter().filter(|text| is_one(text)) {
                let read = match readings(web.language(&words), text)?.as_slice() {
                    [] => format!("⟶ {}", read::stuck(web.language(&words), text)),
                    read => read.iter().map(print::step).collect::<Vec<_>>().join(" ∥ "),
                };
                *out.entry((
                    format!(
                            "{}: {}",
                            web.name,
                            text.with_links(
                                &|link| names.contains(&vocabulary::target(&web.name, link).as_str())
                            )
                        ),
                    read,
                ))
                .or_default() += 1;
            }
        }
        for ((text, read), n) in &out {
            println!("{n}\t{text}\t{read}");
        }
        return Ok(true);
    }
    if *command == "away" {
        // `web away`: the addresses outside the pinned texts that steps link to, with how many do.
        let mut out: BTreeMap<String, (usize, BTreeSet<&str>)> = BTreeMap::new();
        for web in library.wanted(&[])? {
            let mut texts = Vec::new();
            web.standard()?.lists().iter().for_each(|listed| texts_of(&listed.algorithm.steps, &mut texts));
            for link in texts.iter().flat_map(|text| text.links()).filter(|link| link.target.contains("://"))
            {
                let one =
                    out.entry(link.target.split('#').next().unwrap_or_default().to_string()).or_default();
                one.0 += 1;
                one.1.insert(&web.name);
            }
        }
        for (address, (n, texts)) in &out {
            println!("{n}\t{address}\t{}", texts.iter().take(5).copied().collect::<Vec<_>>().join(" "));
        }
        return Ok(true);
    }
    if *command == "links" {
        // `web links`: the links whose words say more than the definition that they lead to.
        let words = vocabulary(library)?;
        let mut out: BTreeMap<String, usize> = BTreeMap::new();
        for web in library.wanted(&[])? {
            let name = &web.name;
            let mut texts = Vec::new();
            web.standard()?.lists().iter().for_each(|listed| texts_of(&listed.algorithm.steps, &mut texts));
            for text in texts {
                let tokens = text.tokens();
                for (at, token) in tokens.iter().enumerate() {
                    let Some(link) = &token.link else { continue };
                    let target = vocabulary::target(name, &link.target);
                    let mine = &tokens[at..(at + link.len).min(tokens.len())];
                    let extra = words.extra(&target, mine);
                    if !extra.is_empty() {
                        *out.entry(format!(
                            "{target}\t{}\t{}",
                            notation::prose::untokenize(mine),
                            extra.join(" ")
                        ))
                        .or_default() += 1;
                    }
                }
            }
        }
        out.iter().for_each(|(what, n)| println!("{n}\t{what}"));
        return Ok(true);
    }
    if *command == "say" {
        let [standard, part, answers] = names else { bail!("web say <standard> <part> <file>") };
        let web = library.web(standard)?;
        let known = names_known(library)?;
        return crate::todo::say(standard, &web.data.join(format!("phrasebook-{part}.txt")), answers, &known)
            .map(|()| true);
    }
    if *command == "todo" {
        let (standard, _) =
            names.split_first().context("web todo <standard> [<from> <to> | <words of an id>…]")?;
        let web = library.web(standard)?;
        let words = vocabulary(library)?;
        return todo(web, &words).map(|()| true);
    }
    if *command == "bulk" {
        return read_all(library, names).map(|()| true);
    }
    if *command == "whole" {
        return whole(library, names).map(|()| true);
    }
    if *command == "close" {
        return close(library, names).map(|()| true);
    }
    let (standard, ids) = names.split_first().context("a standard and the ids of its algorithms")?;
    let web = library.web(standard)?;
    let page = web.standard()?;
    let words = vocabulary(library)?;
    let language = web.language(&words);
    if *command == "beside" {
        return beside(web, page, ids).map(|()| true);
    }
    let mut whole = true;
    for id in ids {
        if *command == "fill" {
            whole &= fill(web, language, page, id)?;
            continue;
        }
        let algorithm = page.algorithm(id)?;
        match *command {
            "draft" => {
                let mut out = format!("clause {id}: {}\n\n  operation Name()\n", algorithm.intro);
                whole &= draft(language, &algorithm.steps, 4, &mut out);
                println!("{out}");
            }
            _ => bail!("no command `web {command}`"),
        }
    }
    Ok(whole)
}

/// What the first of these pages that has an id says for it, for each id; and whether all of them are there. One that none has is said, and the others are shown all the same.
fn said_for(pages: &[&Standard], ids: &[&str]) -> (String, bool) {
    let (mut out, mut are_all_there) = (String::new(), true);
    for id in ids {
        match pages.iter().find_map(|page| page.algorithm(id).ok()) {
            Some(algorithm) => {
                out += &format!("{id}: {}\n", algorithm.intro);
                whatwg::show(&algorithm.steps, 1, &mut out);
                out += "\n";
                algorithm.after.iter().for_each(|text| out += &format!("  (after its steps) {text}\n\n"));
            }
            None => {
                out += &format!("{id}: none of these texts has an algorithm with this id\n\n");
                are_all_there = false;
            }
        }
    }
    (out, are_all_there)
}

/// The lines of a transcription whose words end in `…`, completed: `prose UseElement/requirement-3: A negative value …` has the name of a unit and how it begins, and
/// becomes `prose UseElement: A negative value for width or height is invalid …` with all of its words, under the id that it is quoted by.
fn quoted(page: &Standard, text: &str) -> Result<String> {
    let complete = |line: &str| -> Result<String> {
        let words =
            |(_, word): &(Source, &'static str)| Some((*word, line.strip_prefix(word)?.strip_prefix(' ')?));
        let begun = SOURCES.iter().find_map(words).and_then(|(word, rest)| {
            let (unit, begins) = rest.split_once(": ")?;
            Some((word, unit, begins))
        });
        let Some((word, unit, begins)) = begun else { return Ok(line.to_string()) };
        let named = page.said().iter().find(|other| other.name.as_deref() == Some(unit));
        let (id, all) = match (named, begins.strip_suffix('…')) {
            (Some(other), _) => (other.heading.as_str(), other.text.clone()),
            (None, Some(_)) => (unit, page.paragraph(unit)?),
            (None, None) => return Ok(line.to_string()),
        };
        // A text between quotes stands as `*"x"*` there, which nobody has to write.
        let plain = |text: &str| text.replace("*\"", "\"").replace("\"*", "\"");
        let (own, all_plain) = (plain(begins), plain(&all));
        let is_it = match own.strip_suffix('…') {
            Some(begins) => all_plain.starts_with(begins.trim_end()),
            None => all_plain == own,
        };
        ensure!(is_it, "`{unit}` has other words: {all}");
        Ok(format!("{word} {id}: {all}"))
    };
    let (mut lines, mut wrong) = (Vec::new(), Vec::new());
    for line in text.lines().map(complete) {
        match line {
            Ok(line) => lines.push(line),
            Err(error) => wrong.push(format!("{error:#}")),
        }
    }
    ensure!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(lines.join("\n") + "\n")
}

/// The names of all operations that a step can call: those of the transcriptions, of what definitions say, and of ECMA-262.
fn names_known(library: &Library) -> Result<BTreeSet<String>> {
    let mut out = library.language_names()?;
    let words = vocabulary(library)?;
    out.extend(words.iter().filter_map(|(_, meaning)| match meaning {
        Meaning::Operation(op) | Meaning::Condition(op) => Some(op.name.clone()),
        _ => None,
    }));
    for web in &library.webs {
        let host =
            web.book.host.iter().filter_map(|(_, line)| file::header(line).ok()).map(|header| header.name);
        out.extend(host);
        for entry in web.headers()?.iter().flat_map(|section| &section.entries) {
            out.extend(entry.clause.items.iter().filter_map(|item| match item {
                Item::Algorithm(header, _) => Some(header.name.clone()),
                _ => None,
            }));
        }
    }
    Ok(out)
}

/// How many steps there are, with those under them.
fn count(steps: &[Step]) -> usize {
    steps.iter().map(|step| 1 + count(&step.body)).sum()
}

/// The text of each step, with those under it.
fn texts_of(steps: &[Step], out: &mut Vec<Text>) {
    for step in steps {
        out.push(step.text.clone());
        texts_of(&step.body, out);
    }
}

/// What it would bring to read some words as others: the measure of what to do next.
fn gain(library: &Library, changes: &str) -> Result<()> {
    let words = vocabulary(library)?;
    let idl = all_idl(library)?;
    let members = bulk::Members::new(&idl);
    let changes: Vec<(&str, &str)> = changes.lines().filter_map(|line| line.split_once(" ⇒ ")).collect();
    let mut unread: Vec<(&Web, Option<Own>, Text)> = Vec::new();
    for web in library.wanted(&[])? {
        let definitions = definitions_of(web.standard()?);
        let page = web.standard()?;
        let lists: Vec<&Listed> =
            page.lists().iter().filter(|listed| library.excluded(web, listed).is_none()).collect();
        let of_lists = in_parallel(&lists, |listed| {
            let id = listed.id.split('+').next().unwrap_or(&listed.id);
            let own = bulk::heading(&members, &words, &web.name, listed, definitions.get(id)).own();
            let language = web.language(&words).of(own.as_ref());
            let mut texts = Vec::new();
            texts_of(&listed.algorithm.steps, &mut texts);
            let mut out = Vec::new();
            for text in texts.iter().filter(|text| {
                read_step(language, &Step { label: None, text: (*text).clone(), body: vec![] }).is_none()
            }) {
                let parts = sentences(text);
                let lost = |part: &&Text| readings(language, part).is_ok_and(|read| read.is_empty());
                out.extend(parts.iter().filter(lost).cloned());
            }
            (own, out)
        });
        unread.extend(
            of_lists
                .into_iter()
                .flat_map(|(own, texts)| texts.into_iter().map(move |text| (web, own.clone(), text))),
        );
    }
    println!("{} sentences are not read", unread.len());
    for (from, to) in changes {
        let tried = in_parallel(&unread, |(web, own, text)| {
            let at = text.find(from)?;
            let changed = Text::of(&[&text.slice(0, at), &to, &text.slice(at + from.len(), text.len())]);
            let read = readings(web.language(&words).of(own.as_ref()), &changed).unwrap_or_default();
            Some((read.len() == 1).then(|| format!("{}: {text}", web.name)))
        });
        let has: Vec<Option<String>> = tried.into_iter().flatten().collect();
        let read: Vec<String> = has.iter().flatten().cloned().collect();
        println!(
            "{} of {}\t{from} ⇒ {to}\t{}",
            read.len(),
            has.len(),
            read.iter()
                .step_by((read.len() / 3).max(1))
                .take(3)
                .map(|s| s.chars().take(120).collect())
                .collect::<Vec<String>>()
                .join(" ∥ ")
        );
    }
    Ok(())
}

/// The constructs that hold a list of steps back: those of the sentences that are not read, where the transcription leaves a step out.
fn waits(language: Language, steps: &[Step], lines: &[Line], out: &mut BTreeSet<String>) {
    fn unread(language: Language, step: &Step, out: &mut BTreeSet<String>) -> bool {
        if read_step(language, step).is_some() {
            return false;
        }
        let parts = sentences(&step.text);
        let mut found = false;
        for part in &parts {
            if (!only_tells(language, part) || parts.len() == 1)
                && readings(language, part).map_or(true, |read| read.len() != 1)
            {
                out.insert(coverage::construct(part, &read::stuck(language, part)));
                found = true;
            }
        }
        if !found {
            out.insert(coverage::construct(&step.text, &read::stuck(language, &step.text)));
        }
        true
    }
    fn all_unread(language: Language, steps: &[Step], out: &mut BTreeSet<String>) {
        for step in steps {
            unread(language, step, out);
            all_unread(language, &step.body, out);
        }
    }
    // A remark behind the words of a step is a line of its own in front of the steps under it.
    let lines = match lines {
        [first, rest @ ..] if first.step.is("note") && lines.len() > steps.len() => rest,
        _ => lines,
    };
    for (i, step) in steps.iter().enumerate() {
        match lines.get(i) {
            Some(line) if !line.step.is(UNTRANSCRIBED) => {
                // The lines of the sentences of a step are none of the steps under it, which stand under the last of them.
                let own = match line.body.last() {
                    Some(last) if line.step.is(SEVERAL) => &last.body,
                    _ => &line.body,
                };
                waits(language, &step.body, own, out);
            }
            _ => {
                if !unread(language, step, out) {
                    out.insert("a step that uses what an unread one gives".to_string());
                }
                all_unread(language, &step.body, out);
            }
        }
    }
}

/// Whose a unit is when it is not its text's: HTML's canvas sections.
fn subsystem(name: &str, under: &[String]) -> Option<&'static str> {
    (name == "html" && under.iter().any(|id| CANVAS.contains(&id.as_str())))
        .then_some("Canvas, SVG and frames")
}

/// The headings of HTML's sections about `canvas`, which another subsystem has.
const CANVAS: &[&str] =
    &["the-canvas-element", "offscreencanvas", "2dcontext", "the-offscreencanvas-interface", "images-2"];

/// How many lists of steps, and how many steps are in them.
#[derive(Default)]
struct Sum {
    lists: usize,
    steps: usize,
}

/// The lists of steps of some standards, or of all that have a transcription, that no entry is about. For named ones, also the
/// steps in them that the phrasebook does not read.
fn rest(library: &Library, wanted: &[&str]) -> Result<()> {
    let all = library.wanted(wanted)?;
    let words = vocabulary(library)?;
    for web in all {
        let (name, page) = (&web.name, web.standard()?);
        let sections = web.sections()?;
        let clauses = sections.iter().flat_map(|s| &s.entries).filter(|entry| entry.source == Source::Clause);
        let known: Vec<Vec<Step>> =
            clauses.filter_map(|entry| Some(page.algorithm(&entry.clause.id).ok()?.steps)).collect();
        let (mut has, mut lacks) = (Sum::default(), Sum::default());
        let mut texts = Vec::new();
        for listed in page.lists() {
            let algorithm = &listed.algorithm;
            let is_known = known.contains(&algorithm.steps);
            let sum = if is_known { &mut has } else { &mut lacks };
            sum.lists += 1;
            sum.steps += count(&algorithm.steps);
            if !is_known && !wanted.is_empty() {
                let mut found = Vec::new();
                texts_of(&algorithm.steps, &mut found);
                let id = listed.id.clone();
                texts.extend(found.into_iter().map(|text| (id.clone(), text)));
            }
        }
        let read = in_parallel(&texts, |(_, text)| {
            readings(web.language(&words), text).is_ok_and(|found| found.len() == 1)
        });
        for ((id, text), _) in texts.iter().zip(&read).filter(|(_, ok)| !**ok) {
            println!("{id}: {text}");
        }
        println!(
            "{name}: {} lists of steps with {} steps have an entry, {} with {} have none{}",
            has.lists,
            has.steps,
            lacks.lists,
            lacks.steps,
            match wanted.is_empty() {
                true => String::new(),
                false => format!(", and {} of these are read", read.iter().filter(|ok| **ok).count()),
            }
        );
    }
    Ok(())
}

/// What the definitions of all the web standards mean, and of our transcriptions of them.
fn vocabulary(library: &Library) -> Result<Arc<Vocabulary>> {
    if let Some(known) = library.vocabulary.get() {
        return Ok(known.clone());
    }
    let words = Arc::new(meanings(library)?);
    Ok(library.vocabulary.get_or_init(|| words).clone())
}

fn meanings(library: &Library) -> Result<Vocabulary> {
    let mut out = Vocabulary::default();
    let texts = library.wanted(&[])?;
    // The texts beside each other, and then the definitions of all of them: one text has a third of these.
    let definitions: Vec<(&str, whatwg::Definition)> = in_parallel(&texts, |web| {
        let own = web.standard.as_ref().map(Standard::definitions).unwrap_or_default();
        own.into_iter().map(|definition| (web.name.as_str(), definition)).collect::<Vec<_>>()
    })
    .into_iter()
    .flatten()
    .collect();
    out.add_read(in_parallel(&definitions, |(name, definition)| OfItself::read(name, definition)));
    for web in texts {
        let name = &web.name;
        out.titled(name, web.standard()?.lists());
        let own = if web.data.is_dir() { Phrasebook::of(&web.data)? } else { Phrasebook::default() };
        out.said(name, &own.definitions).with_context(|| format!("in {name}"))?;
        // What a pass over a whole standard wrote has its names from here.
        let mut sections = web.headers()?;
        sections.retain(|section| !section.name.starts_with(BULK));
        // Of the entries about one definition, the one with its steps says what it is called and takes, or else the first.
        // A helper is for some of its sentences, and says nothing of what it is.
        let entries: Vec<&Entry> = sections
            .iter()
            .flat_map(|section| &section.entries)
            .filter(|entry| entry.source != Source::Helper)
            .collect();
        let (steps, others): (Vec<&Entry>, Vec<&Entry>) =
            entries.into_iter().partition(|entry| entry.source == Source::Clause);
        let mut said: BTreeSet<&str> = BTreeSet::new();
        for entry in steps.into_iter().chain(others) {
            if said.insert(&entry.clause.id) {
                entry.clause.items.iter().for_each(|item| out.transcribed(name, &entry.clause.id, item));
            }
        }
    }
    let idl = all_idl(library)?;
    out.declared(&idl);
    let order: Vec<&str> = library.webs.iter().map(|web| web.name.as_str()).collect();
    out.name_apart(&library.language_names()?, &order);
    let (throws, made) = throwing(library, &out.settled())?;
    out.made(&made);
    out.throwing(&throws);
    out.name_members();
    Ok(out)
}

/// What some step calls with `!` or `?` in front gives a Completion Record (ECMA-262 §5.2.4.3), also where no step of it throws: “If ! IsReadableStreamLocked(_stream_) is true” (Streams §4.9.1).
fn called_with_a_mark(standard: &str, steps: &[Step], out: &mut BTreeSet<String>) {
    for step in steps {
        for link in step.text.links() {
            let before = &step.text[..link.start];
            if before.ends_with("! ") || before.ends_with("? ") {
                out.insert(vocabulary::target(standard, &link.target));
            }
        }
        called_with_a_mark(standard, &step.body, out);
    }
}

/// The definitions whose steps can throw. An exception goes through every algorithm up to the one that catches it (Infra §3.6), so what
/// refers to one that throws does so too, unless it says what happens then. The second set is what some step makes a new one of.
/// `settled` has the definitions with an entry, whose header says whether it throws.
fn throwing(
    library: &Library,
    settled: &BTreeMap<String, bool>,
) -> Result<(BTreeSet<String>, BTreeSet<String>)> {
    let mut uses: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut out: BTreeSet<String> =
        settled.iter().filter(|(_, throws)| **throws).map(|(key, _)| key.clone()).collect();
    let mut made = BTreeSet::new();
    let mut called = BTreeSet::new();
    fn new_ones(standard: &str, steps: &[Step], out: &mut BTreeSet<String>) {
        for step in steps {
            for link in step.text.links() {
                let before = &step.text[..link.start];
                if before.ends_with(" a new ") || before.ends_with(" new ") {
                    out.insert(vocabulary::target(standard, &link.target));
                }
            }
            new_ones(standard, &step.body, out);
        }
    }
    fn go(standard: &str, steps: &[Step], used: &mut BTreeSet<String>) -> bool {
        let mut throws = false;
        for (i, step) in steps.iter().enumerate() {
            let text = &*step.text;
            throws |= text.contains("throw a")
                || text.contains("throw _")
                || text.contains("rethrow")
                || text.contains("Rethrow")
                || text.starts_with("Throw ");
            throws |= text.contains("? ") && !text.contains("(?");
            let next = steps.get(i + 1).map_or("", |next| &*next.text);
            let catches = |t: &str| {
                t.contains("throws an exception")
                    || t.contains("threw an exception")
                    || t.contains("exception was thrown")
                    || t.contains("catching any exceptions")
            };
            if !catches(text) && !catches(next) {
                // “! _F_()” says that nothing is thrown there.
                let links = step.text.links().iter().filter(|link| !text[..link.start].ends_with("! "));
                used.extend(links.map(|link| vocabulary::target(standard, &link.target)));
            }
            // What steps throw that run later goes to where they run.
            let later = [
                "queue ",
                "Queue ",
                " in parallel",
                "In parallel",
                "pon fulfillment",
                "pon rejection",
                "be the following steps",
                "be these steps",
                "an algorithm",
            ];
            if !later.iter().any(|words| text.contains(words)) {
                throws |= go(standard, &step.body, used);
            }
        }
        throws
    }
    for web in library.wanted(&[])? {
        let (name, page) = (&web.name, web.standard()?);
        for Listed { id, algorithm, .. } in page.lists() {
            let key = format!("{name}#{id}");
            let mut used = BTreeSet::new();
            new_ones(name, &algorithm.steps, &mut made);
            called_with_a_mark(name, &algorithm.steps, &mut called);
            if settled.contains_key(&key) {
                continue;
            }
            if go(name, &algorithm.steps, &mut used) {
                out.insert(key.clone());
            }
            uses.insert(key, used);
        }
    }
    // An entry says itself what its operation returns, and a text of another kind what its own do.
    out.extend(called.into_iter().filter(|key| uses.contains_key(key)));
    loop {
        let more: Vec<String> = uses
            .iter()
            .filter(|(key, used)| !out.contains(*key) && used.iter().any(|target| out.contains(target)))
            .map(|(key, _)| key.clone())
            .collect();
        if more.is_empty() {
            return Ok((out, made));
        }
        out.extend(more);
    }
}

/// The texts that define a grammar in the form that Web IDL has (`idl_grammar.rs`).
const GRAMMARS: &[&str] = &["webidl"];

/// The IDL of every text that is pinned, and then that of the others by the extracts.
fn all_idl(library: &Library) -> Result<Arc<Idl>> {
    if let Some(known) = library.idl.get() {
        return Ok(known.clone());
    }
    let (idl, old) = declarations(library)?;
    library.of_their_time.get_or_init(|| old);
    let idl = Arc::new(idl);
    Ok(library.idl.get_or_init(|| idl).clone())
}

/// What a text declares in the syntax of its time, when it has any: only that of which something is done, and that nobody declares otherwise.
fn idl_of_its_time<'a>(library: &'a Library, text: &str) -> Result<Option<&'a Idl>> {
    all_idl(library)?;
    Ok(library.of_their_time.get().and_then(|all| all.get(text)))
}

/// Where the IDL is that WPT keeps of every text. A checkout of an older commit, whose texts `coverage --check` counts with this program, may
/// pin none, and has what its texts say themselves.
fn extracts(versions: &VersionSet) -> Result<Option<PathBuf>> {
    const EXTRACTS: &str = "wpt-interfaces";
    if versions.version(EXTRACTS).is_err() {
        return Ok(None);
    }
    Ok(Some(versions.directory(EXTRACTS)?.join("interfaces")))
}

/// A text whose IDL has the syntax of its time: its name, its blocks, and the names of the members that each interface had.
type OfItsTime = (String, Vec<Idl>, BTreeMap<String, Vec<String>>);

/// The declarations of all texts together, and those of each that has the syntax of its time.
fn declarations(library: &Library) -> Result<(Idl, BTreeMap<String, Idl>)> {
    let mut idl = Idl::default();
    let mut has: BTreeSet<&str> = BTreeSet::new();
    let mut before: Vec<OfItsTime> = Vec::new();
    let extracts = extracts(&library.versions)?;
    let texts = library.wanted(&[])?;
    // Each block by itself, beside the others, and then all of them in their order.
    let of_each = in_parallel(&texts, |web| -> Result<Vec<Result<Idl>>> {
        let blocks = web.standard()?.idl();
        Ok(blocks.iter().map(|block| Idl::of(&idl::in_text(block, &web.name))).collect())
    });
    for (web, blocks) in texts.into_iter().zip(of_each) {
        let (mut left, mut first) = (0, String::new());
        let blocks = blocks?;
        // The syntax is that of the whole text: a block that could be of today's stands among others that can't.
        let is_old = blocks.iter().flatten().any(|block| block.is_old);
        let mut of_its_time = Idl::default();
        for block in blocks {
            match block {
                Ok(block) if is_old => of_its_time.add(block),
                Ok(block) => {
                    idl.add(block);
                    has.insert(&web.name);
                }
                Err(e) => {
                    left += 1;
                    if first.is_empty() {
                        first = format!("{e:#}");
                    }
                }
            }
        }
        if left > 0 {
            eprintln!("{}: {left} blocks of IDL are not read, the first {first}", web.name);
        }
        declared::more_idl(web)?.into_iter().for_each(|more| idl.add(more));
        // What other texts say goes first, then the next version of this one, which WPT can have, and then what only the old blocks have; and of it all only what has steps is there.
        if is_old {
            let own: BTreeSet<String> =
                web.sections()?.iter().flat_map(|section| outside::operations(&section.entries)).collect();
            let has_steps = |interface: &str, member: &str| {
                let [member, new] = [format!("{interface}.{member}"), format!("new {interface}")];
                let names = [format!("get {member}"), format!("set {member}"), member];
                names.iter().any(|name| own.contains(name))
                    || (names[2].ends_with(".constructor") && own.contains(&new))
            };
            let next = extracts.as_ref().map(|all| all.join(format!("{}.idl", web.name)));
            let has_members = of_its_time.members_by_name();
            let mut parts = Vec::new();
            if let Some(next) = next.filter(|path| path.is_file()) {
                has.insert(&web.name);
                parts.push(Idl::of(&edition::read(&next)?)?.of_its_time(has_steps));
            }
            parts.push(of_its_time.of_its_time(has_steps));
            before.push((web.name.clone(), parts, has_members));
        }
    }
    let Some(extracts) = extracts else {
        return Ok((idl, BTreeMap::new()));
    };
    for path in edition::sorted(&extracts)? {
        let name = path.file_stem().and_then(|s| s.to_str()).context("a file has a name")?;
        if path.extension().is_some_and(|e| e == "idl")
            && !has.contains(name)
            && !name.ends_with(".tentative")
        {
            idl.add_text(&edition::read(&path)?).with_context(|| format!("in {}", path.display()))?;
        }
    }
    let mut added = |parts: Vec<Idl>, has_members: &BTreeMap<String, Vec<String>>| {
        let mut out = Idl::default();
        parts.into_iter().for_each(|part| out.add(idl.add_old(part, has_members)));
        out
    };
    let before = before.into_iter().map(|(name, parts, has_members)| (name, added(parts, &has_members)));
    let before = before.collect();
    Ok((idl, before))
}

/// The steps of a list as they are read, and how many of them are not. A step that is not read is left out with those under it.
fn read_steps(language: Language, steps: &[Step], left: &mut usize) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::new();
    for step in steps {
        let is_else = |line: &Line| {
            matches!(line.step, Term::Node("elseif" | "elseifthen" | "elseifgoeson" | "else" | "elsedo", _))
        };
        let is_if = |step: &Term| {
            matches!(
                step,
                Term::Node("if" | "ifthen" | "ifgoeson" | "elseif" | "elseifthen" | "elseifgoeson", _)
            )
        };
        let after_if = out.last().is_some_and(|line| is_if(&line.step));
        match read_step(language, step) {
            // An “otherwise” whose “if” is not read has nothing to belong to.
            Some(line) if is_else(&line) && !after_if => {
                *left += 1 + count(&step.body);
                out.push(bulk::left_out());
            }
            Some(mut line) => {
                line.label = step.label.clone();
                // Steps under one that has no place for them, and a step whose own are not under it: in some lists they come after it.
                // “If _c_, then _x_ is 1. Otherwise, it is determined as follows:”: they are under the last of several sentences.
                let has_last = line.step.is(SEVERAL)
                    && line.body.last().is_some_and(|last| opens(&last.step) && last.body.is_empty());
                if let (true, false, Some(last)) = (has_last, step.body.is_empty(), line.body.last_mut()) {
                    last.body = read_steps(language, &step.body, left);
                    out.push(line);
                    continue;
                }
                if step.body.is_empty() == (opens(&line.step) && !line.step.is(SEVERAL)) {
                    *left += 1 + count(&step.body);
                    out.push(bulk::left_out());
                    continue;
                }
                if !line.step.is(SEVERAL) {
                    line.body.extend(read_steps(language, &step.body, left));
                }
                out.push(line);
            }
            None => {
                *left += 1 + count(&step.body);
                out.push(Line { label: step.label.clone(), ..bulk::left_out() });
            }
        }
    }
    out
}

/// Whether a step has a place for steps under it.
fn opens(step: &Term) -> bool {
    matches!(
        step,
        Term::Node(
            "if" | "elseif" | "ifgoeson" | "elseifgoeson" | "else" | "while" | "until" | "abortwhen" | "repeat" | "repeatwith" | "foreach" | "foreachif"
                | "foreachat" | "foreachpair" | "foreachtuple" | "ifthrows" | "catch" | "parts" | "goeson" | "landing",
            _
        )
    )
        || aliases::has_closure(step)
        // “Otherwise, for each _x_ of _xs_:”
        || matches!(step, Term::Node("elsedo" | "ifthen" | "elseifthen", parts) if parts.last().is_some_and(|then| then.is("foreach") || then.is("foreachpair") || then.is("foreachif")))
}

/// The definitions of a page by their ids: what each is for, its words, and whether they are code.
fn definitions_of(page: &Standard) -> BTreeMap<String, (String, String, bool)> {
    let one = |d: whatwg::Definition| {
        let own = vocabulary::parts(&d).map_or_else(String::new, |parts| {
            parts.words.iter().map(|t| t.text()).collect::<Vec<_>>().join(" ").replace('`', "")
        });
        (d.id.clone(), (d.of.clone(), own, d.is_code))
    };
    page.definitions().into_iter().map(one).collect()
}

/// Write an entry for every list of steps of some standards that has none: `bulk-<section>.notation` for each section.
fn whole(library: &Library, wanted: &[&str]) -> Result<()> {
    let all = library.wanted(wanted)?;
    // The files of an earlier pass say nothing about the names.
    for web in &all {
        for path in if web.data.is_dir() { edition::sorted(&web.data)? } else { vec![] } {
            if path.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(BULK)) {
                std::fs::remove_file(&path)?;
            }
        }
    }
    let words = vocabulary(library)?;
    let idl = all_idl(library)?;
    let members = bulk::Members::new(&idl);
    let mut taken: BTreeSet<String> = library.language_names()?;
    // An operation that ECMA-262 leaves to its host is defined by the text that has steps for it: HTML for `HostEnqueuePromiseJob`, WebAssembly for `HostResizeArrayBuffer`.
    taken.retain(|name| !name.strip_prefix("Host").is_some_and(|rest| rest.starts_with(char::is_uppercase)));
    for web in &library.webs {
        for entry in web.sections()?.iter().flat_map(|s| &s.entries) {
            taken.extend(entry.clause.items.iter().filter_map(|item| match item {
                Item::Algorithm(header, _) => Some(header.name.clone()),
                _ => None,
            }));
        }
    }
    for web in all {
        let (name, page) = (&web.name, web.standard()?);
        let known: BTreeSet<String> = web
            .sections()?
            .iter()
            .flat_map(|section| &section.entries)
            .filter(|entry| entry.source == Source::Clause)
            .map(|entry| entry.clause.id.clone())
            .collect();
        let definitions = definitions_of(page);
        let is_open =
            |listed: &&Listed| !known.contains(&listed.id) && library.excluded(web, listed).is_none();
        let heading_of = |listed: &Listed| {
            let id = listed.id.split('+').next().unwrap_or(&listed.id);
            bulk::heading(&members, &words, name, listed, definitions.get(id))
        };
        // The lists, and then the sentences that say an algorithm too.
        let every: BTreeSet<String> = web
            .sections()?
            .iter()
            .flat_map(|section| &section.entries)
            .map(|entry| entry.clause.id.split('#').next().unwrap_or_default().to_string())
            .collect();
        let sentences = said::of_text(web, page, &words, &members, &every);
        let lists: Vec<(&Listed, bulk::Heading, bool)> = (page.lists().iter().filter(is_open))
            .map(|listed| (listed, heading_of(listed), true))
            .chain(sentences.iter().map(|said| (&said.listed, said.heading.clone(), false)))
            .collect();
        let language = web.language(&words);
        let read = in_parallel(&lists, |(listed, heading, is_list)| {
            let mut left = 0;
            let mut own = heading.own();
            if let (false, Some(own)) = (is_list, own.as_mut()) {
                own.it = heading.first_named(&listed.algorithm.intro);
            }
            let lines = read_steps(language.of(own.as_ref()), &listed.algorithm.steps, &mut left);
            Some((lines, left))
        });
        let mut files: BTreeMap<String, Vec<Entry>> = BTreeMap::new();
        let (mut entries, mut clean, mut steps, mut left_out, mut in_sentences) = (0, 0, 0, 0, 0);
        for ((listed, heading, is_list), read) in lists.into_iter().zip(read) {
            let (mut lines, mut left) = read.unwrap_or_default();
            // A sentence that is not read stays one: nothing stands for it.
            if !is_list && left > 0 {
                let step = &listed.algorithm.steps[0];
                let mut language = web.language(&words);
                let mut own = heading.own();
                if let Some(own) = own.as_mut() {
                    own.it = heading.first_named(&listed.algorithm.intro);
                }
                language = language.of(own.as_ref());
                let n = readings(language, &step.text).map_or(0, |read| read.len());
                let at = if n > 1 { format!("{n} readings") } else { read::stuck(language, &step.text) };
                println!("{name}#{}: {} | {} | {at}", listed.id, heading.name, step.text);
                continue;
            }
            let id = listed.id.split('+').next().unwrap_or(&listed.id);
            let mut heading = heading;
            let total = count(&listed.algorithm.steps);
            // A name that the text itself has wrong is right after its correction (spec 010 FR7).
            let own: Vec<Correction> =
                web.corrections()?.into_iter().filter(|one| one.is_about(&listed.id)).collect();
            let corrected = |heading: &bulk::Heading, lines: &[Line]| match own.as_slice() {
                [] => lines.to_vec(),
                own => corrected(listed, heading, lines, own).unwrap_or_else(|| lines.to_vec()),
            };
            // What the steps use and nothing defines is a parameter that the words do not say as one.
            let missing = bulk::undefined(&heading.params, &corrected(&heading, &lines));
            let said = bulk::named(&listed.algorithm.intro);
            for alias in &missing {
                if said.contains(alias) || bulk::IMPLIED.contains(&alias.as_str()) {
                    heading.params.push((alias.clone(), false));
                }
            }
            // A step that uses what nothing defines, because the step that does is left out, is left out as well.
            loop {
                let missing = bulk::undefined(&heading.params, &corrected(&heading, &lines));
                if missing.is_empty() {
                    // So is one that says something of a step before it that is left out, and one that uses a name for something else than the
                    // last loop has given it.
                    let place = before::unanswered(&lines).into_iter().next();
                    let over = || bulk::written_over(&heading.params, &corrected(&heading, &lines));
                    match place.or_else(over) {
                        Some(place) => bulk::leave_out_at(&mut lines, &place, &mut left),
                        None => break,
                    }
                    continue;
                }
                if !wanted.is_empty() {
                    let names: Vec<&str> = missing.iter().map(String::as_str).collect();
                    println!(
                        "{name}#{}: nothing defines {}, and the steps with it are left out",
                        listed.id,
                        names.join(", ")
                    );
                }
                let before = left;
                bulk::leave_out(&mut lines, &missing, &mut left);
                if left == before {
                    (lines, left) = (vec![bulk::left_out()], total);
                    break;
                }
            }
            if !is_list && left > 0 {
                continue;
            }
            let mut n = 2;
            let plain = heading.name.clone();
            while !taken.insert(heading.name.clone()) {
                heading.name = if n == 2 {
                    format!("{plain}Of{}", vocabulary::name_of(id))
                } else {
                    format!("{plain}{n}")
                };
                n += 1;
            }
            heading.defaults = match defaults_said(web.language(&words), &listed.algorithm.intro) {
                Ok(defaults) => defaults,
                Err(why) => {
                    println!("{name}: {}: {why:#}", listed.id);
                    vec![]
                }
            };
            let clause =
                bulk::entry(listed, &heading, lines).with_context(|| format!("{name}#{}", listed.id))?;
            let again = file::parse(&file::show(std::slice::from_ref(&clause)));
            let is_same = again.as_ref().is_ok_and(|again| *again == [clause.clone()]);
            let clause = match is_same {
                true => clause,
                false => {
                    // Something in it that the notation has no words for.
                    let why = match again {
                        Ok(again) => {
                            let (a, b) = (file::show(std::slice::from_ref(&clause)), file::show(&again));
                            let first = a.lines().zip(b.lines()).find(|(a, b)| a != b);
                            first.map_or_else(
                                || "another term with the same words".to_string(),
                                |(a, b)| format!("{a} | {b}"),
                            )
                        }
                        Err(e) => format!("{e:#}"),
                    };
                    println!("{name}#{}: does not read back: {why}", listed.id);
                    left = total;
                    bulk::entry(listed, &heading, vec![bulk::left_out()])?
                }
            };
            // What the machine has no steps for is no transcription.
            let alone = |clause| {
                vec![transcribed(Section {
                    name: listed.section.clone(),
                    entries: vec![entry_of(clause, listed)],
                })]
            };
            let made = corrections::apply(alone(clause.clone()), &own).and_then(|parts| web.generated(parts));
            let clause = match made {
                Ok(_) => clause,
                Err(e) => {
                    println!("{name}#{}: no Lean: {e:#}", listed.id);
                    left = total;
                    bulk::entry(listed, &heading, vec![bulk::left_out()])?
                }
            };
            if !is_list {
                if left == 0 {
                    in_sentences += 1;
                    files
                        .entry(format!("{}{SENTENCES}", listed.section))
                        .or_default()
                        .push(entry_of(clause, listed));
                }
                continue;
            }
            entries += 1;
            clean += usize::from(left == 0);
            steps += total;
            left_out += left;
            files.entry(listed.section.clone()).or_default().push(entry_of(clause, listed));
        }
        // What things have, each by the sentence that says it.
        let mut told = BTreeSet::new();
        for entry in web.sections()?.iter().flat_map(|section| &section.entries) {
            // An operation of ours beside a definition says nothing about what the definition does.
            if entry.source != Source::Helper || fields::member_of(entry).is_some() {
                told.insert(entry.clause.id.split('#').next().unwrap_or_default().to_string());
            }
        }
        let held = fields::of_text(web, page, &words, &told);
        told.extend(held.iter().map(|held| held.id.clone()));
        for (id, term) in fields::unread(page, &told) {
            println!("{name}#{id}: a slot that nothing reads: {term}");
        }
        let kinds = in_parallel(&held, |held| fields::readings_of(web.language(&words), &held.rest));
        let mut fields = 0;
        for (held, kinds) in held.iter().zip(kinds) {
            let entry = match kinds.as_slice() {
                [kind] => held.entry(kind),
                several => {
                    println!(
                        "{name}#{}: {}.[[{}]] | {} | {} readings",
                        held.id,
                        held.of,
                        held.field,
                        held.rest,
                        several.len()
                    );
                    continue;
                }
            };
            let alone =
                vec![transcribed(Section { name: held.section.clone(), entries: vec![entry.clone()] })];
            if let Err(e) = web.generated(alone) {
                println!("{name}#{}: no Lean: {e:#}", held.id);
                continue;
            }
            fields += 1;
            files.entry(format!("{}{FIELDS}", held.section)).or_default().push(entry);
        }
        for looked in web.book.tables.iter().filter(|looked| looked.is_whole()) {
            files.entry("tables".to_string()).or_default().push(values::entry(page, &looked.id)?);
        }
        for (section, entries) in &files {
            let section: String = section
                .chars()
                .map(|c| if c.is_ascii_alphanumeric() || c == '-' { c } else { '-' })
                .collect();
            edition::write(&web.data.join(format!("{BULK}{section}.notation")), &show(entries))?;
        }
        println!(
            "{name}: {entries} entries with {steps} steps in {} files, {clean} of them whole, {left_out} steps left out, and {in_sentences} from sentences; {fields} of {} fields",
            files.len(),
            held.len()
        );
    }
    Ok(())
}

/// The entry of a list of steps.
fn entry_of(clause: Clause, listed: &Listed) -> Entry {
    Entry {
        source: Source::Clause,
        clause,
        words: listed.algorithm.intro.to_string(),
        ignores: vec![],
        why: String::new(),
        chosen: String::new(),
    }
}

/// The steps of a list with its corrections, where they fit.
fn corrected(
    listed: &Listed,
    heading: &bulk::Heading,
    lines: &[Line],
    own: &[Correction],
) -> Option<Vec<Line>> {
    let clause = bulk::entry(listed, heading, lines.to_vec()).ok()?;
    let part = transcribed(Section { name: listed.section.clone(), entries: vec![entry_of(clause, listed)] });
    let mut parts = corrections::apply(vec![part], own).ok()?;
    match parts.pop()?.clauses.pop()?.items.swap_remove(0) {
        Item::Algorithm(_, lines) => Some(lines),
        _ => None,
    }
}

/// What the names of the files start with that a pass over a whole standard writes.
const BULK: &str = "bulk-";

/// What the names of those end with that have the algorithms which sentences say.
const SENTENCES: &str = "-in-sentences";

/// And with those of what things have.
const FIELDS: &str = "-fields";

/// What the reader makes of every list of steps of some standards, or of all of them: a line for each step, with a tab between the
/// standard, the id, the place, whether it is read (`1`), was read in several ways (`2`) or not at all (`0`), and its words.
fn todo(web: &Web, words: &Vocabulary) -> Result<()> {
    let page = web.standard()?;
    let mut texts: Vec<(&str, String, &Step)> = Vec::new();
    fn go<'a>(steps: &'a [Step], id: &'a str, place: &str, out: &mut Vec<(&'a str, String, &'a Step)>) {
        for (i, step) in steps.iter().enumerate() {
            let place = format!("{place}{}", i + 1);
            out.push((id, place.clone(), step));
            go(&step.body, id, &format!("{place}."), out);
        }
    }
    let has_steps = |listed: &&Listed| !web.has_no_steps(listed);
    for listed in page.lists().iter().filter(has_steps) {
        go(&listed.algorithm.steps, &listed.id, "", &mut texts);
    }
    let language = web.language(words);
    let lost = in_parallel(&texts, |(_, _, step)| {
        let alone = Step { label: None, text: step.text.clone(), body: vec![] };
        if readings(language, &step.text).is_ok_and(|read| read.len() == 1)
            || read_step(language, &alone).is_some()
        {
            return None;
        }
        let parts = sentences(&step.text);
        let is_lost = |part: &&Text| {
            (!only_tells(language, part) || parts.len() == 1)
                && readings(language, part).map_or(true, |read| read.len() != 1)
        };
        let at = |part: &Text| match readings(language, part).map(|read| read.len()) {
            Ok(n) if n > 1 => format!("({n} readings)"),
            _ => read::stuck(language, part),
        };
        Some(parts.iter().filter(is_lost).map(|part| (part.to_string(), at(part))).collect::<Vec<_>>())
    });
    // What the links of a step mean, where the words do not say it: an operation with what it takes, a condition, a kind of thing.
    let meant = |text: &Text| {
        let tokens = text.tokens();
        let mut out: Vec<String> = Vec::new();
        for (at, token) in tokens.iter().enumerate() {
            let Some(link) = &token.link else { continue };
            let said = notation::prose::untokenize(&tokens[at..(at + link.len).min(tokens.len())]);
            let target = vocabulary::target(&web.name, &link.target);
            let call = |op: &vocabulary::Operation| {
                let params: Vec<String> = op
                    .params
                    .iter()
                    .map(|p| format!("{}{}", if p.optional { "optional " } else { "" }, p.alias))
                    .collect();
                format!("{}{}({})", if op.throws { "? " } else { "" }, op.name, params.join(", "))
            };
            let what = match words.meaning(&target) {
                Some(Meaning::Operation(op)) => call(op),
                Some(Meaning::Condition(op)) => format!("{} is true", call(op)),
                Some(Meaning::Member(field)) if *field == said => continue,
                Some(Meaning::Member(field)) => format!("[[{field}]]"),
                Some(Meaning::Entry(name)) if format!("`{name}`") == said => continue,
                Some(Meaning::Entry(name)) => format!("[\"{name}\"]"),
                Some(Meaning::Called(field)) => format!("[[{field}]].()"),
                Some(Meaning::Value(value)) => print::expr(value),
                Some(Meaning::Interface(name)) if format!("`{name}`") == said => continue,
                Some(Meaning::Interface(name)) => format!("interface {name}"),
                Some(Meaning::Thing(name)) => format!("struct {name}"),
                Some(Meaning::Kind(name)) => format!("kind {name}"),
                Some(Meaning::Element(_) | Meaning::Attribute(_)) => continue,
                // What the words of Infra and Web IDL mean everywhere, and a kind of thing without a definition that says so.
                None if ["infra#", "webidl#"].iter().any(|known| target.starts_with(known)) => continue,
                None => format!("?{target}"),
            };
            let line = format!("{said} = {what}");
            if !out.contains(&line) {
                out.push(line);
            }
        }
        out.join("; ")
    };
    let entries = texts.iter().zip(lost).filter_map(|((id, place, step), lost)| {
        let lost = lost?;
        Some(crate::todo::Todo {
            id: id.to_string(),
            place: place.clone(),
            text: step.text.to_string(),
            lost,
            under: count(&step.body),
            meant: meant(&step.text),
        })
    });
    crate::todo::write(&web.name, entries.collect())
}

fn read_all(library: &Library, wanted: &[&str]) -> Result<()> {
    let all = library.wanted(wanted)?;
    let words = vocabulary(library)?;
    let idl = all_idl(library)?;
    let members = bulk::Members::new(&idl);
    for web in all {
        let (name, page) = (&web.name, web.standard()?);
        let mut texts: Vec<(&Listed, String, Text)> = Vec::new();
        fn go<'a>(
            steps: &[Step],
            listed: &'a Listed,
            place: &str,
            out: &mut Vec<(&'a Listed, String, Text)>,
        ) {
            for (i, step) in steps.iter().enumerate() {
                let place = format!("{place}{}", i + 1);
                out.push((listed, place.clone(), step.text.clone()));
                go(&step.body, listed, &format!("{place}."), out);
            }
        }
        let definitions = definitions_of(page);
        let mut owns: BTreeMap<&str, Option<Own>> = BTreeMap::new();
        for listed in page.lists() {
            go(&listed.algorithm.steps, listed, "", &mut texts);
            let id = listed.id.split('+').next().unwrap_or(&listed.id);
            owns.insert(&listed.id, bulk::heading(&members, &words, name, listed, definitions.get(id)).own());
        }
        let read = in_parallel(&texts, |(listed, _, text)| {
            let language = web.language(&words).of(owns[listed.id.as_str()].as_ref());
            match readings(language, text).unwrap_or_default().as_slice() {
                [] => match read_step(language, &Step { label: None, text: text.clone(), body: vec![] }) {
                    Some(line) => (
                        1,
                        line.body.iter().map(|line| print::step(&line.step)).collect::<Vec<_>>().join(" ∥ "),
                    ),
                    None => {
                        // The sentences of the step that are not read, each with the place where its readings end.
                        let parts = sentences(text);
                        let lost = |part: &Text| {
                            (!only_tells(language, part) || parts.len() == 1)
                                && readings(language, part).map_or(true, |read| read.len() != 1)
                        };
                        let lost: Vec<String> = parts
                            .iter()
                            .filter(|part| lost(part))
                            .map(|part| format!("{part} ⟶ {}", read::stuck(language, part)))
                            .collect();
                        (0, format!("{} ¦ {}", read::stuck(language, text), lost.join(" ¦ ")))
                    }
                },
                [one] => (1, print::step(one)),
                several => (2, several.iter().map(print::step).collect::<Vec<_>>().join(" ∥ ")),
            }
        });
        for ((listed, place, text), (kind, reading)) in texts.iter().zip(&read) {
            println!(
                "{name}\t{}\t{place}\t{kind}\t{text}\t{reading}\t{}\t{}\t{}",
                listed.id,
                listed.section,
                listed.heading,
                library.excluded(web, listed).unwrap_or("")
            );
        }
    }
    Ok(())
}

/// The steps with an entry whose words the phrasebook reads in several ways, with every reading and what it costs. The first one is
/// taken when it costs least, so somebody has to look at whether it is the one that is meant.
fn close(library: &Library, wanted: &[&str]) -> Result<()> {
    let all = library.wanted(wanted)?;
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let words = vocabulary(library)?;
    for web in all {
        let (name, page) = (&web.name, web.standard()?);
        let sections = web.sections()?;
        let mut texts = Vec::new();
        for entry in sections.iter().flat_map(|s| &s.entries).filter(|entry| entry.source == Source::Clause) {
            texts_of(&page.algorithm(&entry.clause.id)?.steps, &mut texts);
        }
        texts.retain(|text| seen.insert(text.to_string()));
        let found = in_parallel(&texts, |text| {
            let mut every = read::every(web.language(&words), "line", text).unwrap_or_default();
            every.retain(|(term, _)| does_something(term) && !term.is("note"));
            every
        });
        for (text, readings) in texts.iter().zip(&found).filter(|(_, readings)| readings.len() > 1) {
            println!("{name}: {text}");
            readings.iter().take(4).for_each(|(term, cost)| println!("  {cost} {}", print::step(term)));
        }
    }
    Ok(())
}

/// Show the entries of some files, or of all, with the standard's words above each step.
fn beside(web: &Web, page: &Standard, files: &[&str]) -> Result<()> {
    fn lines_beside(lines: &[Line], steps: &[Step], indent: usize) {
        let pad = " ".repeat(indent);
        for (i, line) in lines.iter().enumerate() {
            if let Some(step) = steps.get(i) {
                println!("{pad}| {}", step.text);
            }
            println!("{pad}{}", print::step(&line.step));
            lines_beside(&line.body, steps.get(i).map_or(&[], |step| step.body.as_slice()), indent + 2);
        }
    }
    for section in web.sections()? {
        if !files.is_empty() && !files.contains(&section.name.as_str()) {
            continue;
        }
        println!("######## {}", section.name);
        for entry in &section.entries {
            let id = &entry.clause.id;
            let [Item::Algorithm(header, lines)] = entry.clause.items.as_slice() else { continue };
            println!("\n{:?} {id}: {}\n  {}", entry.source, entry.words, file::show_header(header));
            let steps = match entry.source {
                Source::Clause => {
                    let algorithm = page.algorithm(id)?;
                    match rest_of(&algorithm.intro, &entry.words) {
                        Some(rest) if !rest.is_empty() => vec![only_step(&rest, &algorithm.steps)],
                        _ => algorithm.steps,
                    }
                }
                _ => vec![],
            };
            lines_beside(lines, &steps, 4);
        }
    }
    Ok(())
}

/// A step that has cases under it, which say the rest.
fn goes_on(step: Term) -> Term {
    if opens(&step) { step } else { Term::node("goeson", vec![step]) }
}

/// Whether a sentence only says that what the call in front of it throws goes on: that call says `?`.
fn passes_on_what_is_thrown(sentence: &str) -> bool {
    matches!(
        sentence,
        "Rethrow any exceptions."
            | "Rethrow any exceptions from the conversion."
            | "Rethrow any exceptions thrown."
    )
}

/// What the words of a line can mean: the readings with the largest phrases, without those that do
/// nothing.
fn readings(language: Language, text: &Text) -> Result<Vec<Term>> {
    // “Switch on _x_: ↪”: the cases under it say the rest. What somebody has read is that: “The media data processing steps list is as follows: ↪”
    // (HTML §4.8.11.5).
    if let Some(left) = notation::cases::left(text) {
        let whole = readings_of(language, text).unwrap_or_default();
        if !whole.is_empty() {
            return Ok(whole);
        }
        let Some(left) = left else { return Ok(vec![Term::node("parts", vec![])]) };
        return Ok(readings(language, &left)?.into_iter().map(goes_on).collect());
    }
    let found = readings_of(language, text)?;
    match found.is_empty().then(|| named_again(language, text)).flatten() {
        Some(again) => readings_of(language, &again),
        None => Ok(found),
    }
}

/// The only step of an algorithm that a sentence says, with the name of what the algorithm takes in place of “it” and “its”: “A node is ⟦alone⟧ if its
/// parent is null.” Only where nothing else is named before it in the step.
fn named_by_the_introduction(language: Language, text: &Text) -> Option<Text> {
    let own = language.own?.it.as_ref()?;
    let name = if own == "thisObject" { "this".to_string() } else { format!("_{own}_") };
    let mut parts: Vec<Text> = Vec::new();
    let (mut done, mut quoted) = (0, false);
    for (i, c) in text.char_indices() {
        quoted ^= c == '`' || c == '"';
        let starts = matches!(c, 'i' | 'I') && !quoted && (i == 0 || text[..i].ends_with([' ', '(']));
        let Some(word) = ["its", "it", "itself"].into_iter().rev().find(|word| {
            starts
                && text[i..].to_ascii_lowercase().starts_with(word)
                && !text[i + word.len()..].starts_with(|c: char| c.is_ascii_alphabetic())
        }) else {
            continue;
        };
        let before = &text[..i];
        let other = before.split('_').skip(1).step_by(2).any(|alias| alias != own);
        let things = [" a ", " an ", " the ", " any ", " each ", " some ", " every ", " another "];
        if other || things.iter().any(|thing| before.contains(thing)) {
            return None;
        }
        parts.push(text.slice(done, i));
        parts.push(if word == "its" { format!("{name}'s").as_str().into() } else { name.as_str().into() });
        done = i + word.len();
    }
    (done > 0).then(|| {
        parts.push(text.slice(done, text.len()));
        Text::join(&parts, "")
    })
}

/// A sentence with the name of what it is about in place of “it” and “its”: “If _element_'s namespace is _x_, then return its local name.” “It” is
/// the whole of what the sentence begins with. “Its” is that too when it is one name, and else the part of it that has the thing by the definition
/// of that thing: “_request_'s body is non-null and its stream is readable” (Fetch §5.6) is about the body's stream. Where something else could be
/// meant, the sentence is not read.
fn named_again(language: Language, text: &Text) -> Option<Text> {
    if let Some(named) = named_by_the_introduction(language, text) {
        return Some(named);
    }
    let shared = with_its_subject(text);
    if let Some(shared) = &shared
        && readings_of(language, shared).is_ok_and(|read| !read.is_empty())
    {
        return Some(shared.clone());
    }
    named_for_it(language, shared.as_ref().unwrap_or(text)).or(shared)
}

/// Two things that are said of one subject, each with the subject: “If _x_ is a string and is not empty, then” is “If _x_ is a string and _x_
/// is not empty, then”.
fn with_its_subject(text: &Text) -> Option<Text> {
    let rest = ["Otherwise, if ", "Otherwise if ", "Else if ", "Else, if ", "If ", "While ", "Assert: "]
        .iter()
        .find_map(|start| text.strip_prefix(*start))?;
    let start = text.len() - rest.len();
    // Only what one name begins: “If the length of _x_ and _y_ is …” has another subject.
    let name = match rest.strip_prefix('_') {
        Some(after) => &rest[..after.find('_')? + 2],
        None if rest.starts_with("this") => "this",
        None => return None,
    };
    let verbs = [" is ", " exists", " was ", " does ", " has ", " contains ", " equals "];
    let end = start + verbs.iter().filter_map(|verb| rest.find(verb)).min()?;
    let subject = text.slice(start, end);
    if !subject.starts_with(name)
        || subject.contains(" and ")
        || subject.contains(" or ")
        || subject.contains(", ")
    {
        return None;
    }
    // The condition ends where the sentence goes on.
    let condition_end = [", then", ", ", ": ", " then "]
        .iter()
        .filter_map(|after| text[end..].find(after))
        .map(|at| end + at)
        .min()
        .unwrap_or(text.len());
    let mut parts: Vec<Text> = Vec::new();
    let mut done = 0;
    for link in [" and ", " or "] {
        for (at, _) in text[..condition_end].match_indices(link).filter(|(at, _)| *at >= end) {
            let after = at + link.len();
            let says = ["is ", "does ", "has ", "is\u{a0}", "was ", "exists", "contains ", "equals "]
                .iter()
                .any(|verb| text[after..].starts_with(verb));
            // “and is” behind another subject is about that one.
            let other = text[end..at].split('_').skip(1).step_by(2).any(|alias| {
                alias != name.trim_matches('_') && text[end..at].contains(&format!("_{alias}_ is "))
            });
            if says && !other {
                parts.push(text.slice(done, after));
                parts.push(subject.again());
                parts.push(" ".into());
                done = after;
            }
        }
        if done > 0 {
            break;
        }
    }
    (done > 0).then(|| {
        parts.push(text.slice(done, text.len()));
        Text::join(&parts, "")
    })
}

fn named_for_it(language: Language, text: &Text) -> Option<Text> {
    const VERBS: &[&str] = &[
        "If ",
        "Set ",
        "Return ",
        "Append ",
        "Remove ",
        "Insert ",
        "While ",
        "Unset ",
        "Clear ",
        "Assert: ",
        "Run ",
        "Add ",
        "Create ",
        "Increment ",
        "Initialize ",
        "Update ",
        "Resolve ",
        "Reject ",
        "Abort ",
        "Parse ",
        "Let ",
    ];
    let rest = text
        .strip_prefix("Otherwise, if ")
        .or_else(|| text.strip_prefix("Otherwise, "))
        .or_else(|| VERBS.iter().find_map(|verb| text.strip_prefix(*verb)))?;
    let start = text.len() - rest.len();
    let name = match rest.strip_prefix('_') {
        Some(after) => &rest[..after.find('_')? + 2],
        None if rest.starts_with("this's ") || rest.starts_with("this is ") => "this",
        None => return None,
    };
    // The subject: up to its verb, or to what the object of a verb goes to.
    let ends = [
        " is ",
        " are ",
        " exists",
        " was ",
        " does ",
        " has ",
        " contains ",
        " equals ",
        " to ",
        " from ",
        " and ",
        " in ",
        " into ",
        ", ",
        ".",
    ];
    let end = ends.iter().filter_map(|end| rest.find(end)).min()?;
    let subject = text.slice(start, start + end);
    let mut parts: Vec<Text> = Vec::new();
    let mut done = 0;
    let mut quoted = false;
    for (i, c) in text.char_indices() {
        quoted ^= c == '`' || c == '"';
        let starts = c == 'i' && !quoted && i >= start + end && text[..i].ends_with([' ', '(']);
        let Some(word) = ["its", "it"].into_iter().find(|word| {
            starts
                && text[i..].starts_with(word)
                && !text[i + word.len()..].starts_with(|c: char| c.is_ascii_alphabetic())
        }) else {
            continue;
        };
        let before = &text[..i];
        let other = before.split('_').skip(1).step_by(2).any(|alias| alias != name.trim_matches('_'));
        let things = [" a ", " an ", " the ", " any ", " each ", " some ", " every ", " another "];
        // Another subject: “If _x_[*"a"*] exists and _x_[*"b"*] does not exist, then set it to …”
        let another = text[(start + end).min(i)..i].contains(name);
        if other
            || another
            || things.iter().any(|thing| before.contains(thing))
            || text[i..].starts_with("it is ")
        {
            return None;
        }
        let meant = match word {
            "its" => owner_in(language, &subject, &text.slice(i + word.len(), text.len()))?,
            _ => subject.clone(),
        };
        parts.push(text.slice(done, i));
        parts.push(if word == "its" { Text::of(&[&meant.again(), &"'s"]) } else { meant.again() });
        done = i + word.len();
    }
    (done > 0).then(|| {
        parts.push(text.slice(done, text.len()));
        Text::join(&parts, "")
    })
}

/// The part of “_a_'s b's c” that has what `thing` starts with a link to: _a_, _a_'s b or the whole.
fn owner_in(language: Language, subject: &Text, thing: &Text) -> Option<Text> {
    let ends: Vec<usize> = subject.match_indices("'s ").map(|(at, _)| at).chain([subject.len()]).collect();
    let owners = |link: &notation::prose::Link| {
        language.vocabulary.owners(&vocabulary::target(language.standard, &link.target))
    };
    let first = thing.links().first().filter(|link| thing[..link.start].trim().is_empty())?;
    if ends.len() == 1 {
        return Some(subject.clone());
    }
    let owner = owners(first)?;
    let mut found = Vec::new();
    for (i, at) in ends.iter().enumerate() {
        // What the part is: the words of its last member, or what has the member after it.
        let own = if i == 0 { "" } else { &subject[ends[i - 1] + 3..*at] };
        let next = ends
            .get(i + 1)
            .and_then(|end| subject.links().iter().find(|link| link.start == at + 3 && link.end <= *end))
            .and_then(owners);
        if owner.contains(&own.to_lowercase())
            || next.is_some_and(|next| next.iter().any(|name| owner.contains(name)))
        {
            found.push(subject.slice(0, *at));
        }
    }
    match found.len() {
        1 => found.pop(),
        _ => None,
    }
}

fn readings_of(language: Language, text: &Text) -> Result<Vec<Term>> {
    Ok(chosen(language, text)?.into_iter().map(|(term, _)| term).collect())
}

/// The readings that say the most of a line, each with its cost.
fn chosen(language: Language, text: &Text) -> Result<Vec<(Term, Cost)>> {
    // “Remove _x_.” does it and gives no result, and “The descendant text content of _x_.” is the result.
    let mut every = read::every(language, "line", text)?;
    let done: Vec<Term> = every
        .iter()
        .filter(|(term, _)| term.is("perform"))
        .map(|(term, _)| term.parts()[0].clone())
        .collect();
    every.retain(|(term, _)| !(term.is("return") && done.contains(&term.parts()[0])));
    let least = every.first().map(|(_, cost)| *cost);
    let mut found: Vec<(Term, Cost)> = every.into_iter().filter(|(_, cost)| Some(*cost) == least).collect();
    found.retain(|(term, _)| does_something(term));
    // “Queue a task to do _a_ and do _b_.” is one task that does both.
    let most = found.iter().map(|(term, _)| queued_steps(term)).max();
    found.retain(|(term, _)| Some(queued_steps(term)) == most);
    Ok(found)
}

/// How many steps are in the closures that a step has on its line.
fn queued_steps(term: &Term) -> usize {
    let here = if let Term::Node("inline", parts) = term { parts[0].parts().len() } else { 0 };
    here + term.parts().iter().map(queued_steps).sum::<usize>()
}

/// Whether a sentence of a step only explains something: the phrasebook lists it.
fn only_tells(language: Language, sentence: &str) -> bool {
    language.book.notes.contains(sentence)
}

/// What a step of a standard says, with the steps under it: one line, or `in one step` with a line for each of its sentences. None where
/// a part of it is not read, or in several ways.
fn read_step(language: Language, step: &Step) -> Option<Line> {
    let whole = readings(language, &step.text).unwrap_or_default();
    let line = |term: &Term| Line { label: None, step: term.clone(), body: vec![] };
    // “Do it. If _c_: ↪”: the cases are under the last of the sentences.
    if whole.is_empty() && notation::cases::left(&step.text).is_some() && sentences(&step.text).len() < 2 {
        return None;
    }
    if let [one] = whole.as_slice() {
        return Some(line(one));
    }
    // A step that only explains something.
    if step.body.is_empty() && only_tells(language, &step.text) {
        return Some(line(&Term::node("note", vec![Term::word(step.text.to_string())])));
    }
    let parts = sentences(&step.text);
    if parts.len() < 2 || !whole.is_empty() {
        return None;
    }
    let mut body: Vec<Line> = Vec::new();
    for part in &parts {
        if passes_on_what_is_thrown(part) && !body.is_empty() {
            let last = body.last_mut().expect("just seen");
            last.step = passes_on(&last.step);
            continue;
        }
        if only_tells(language, part) {
            body.push(line(&Term::node("note", vec![Term::word(part.to_string())])));
            continue;
        }
        let read = readings(language, part).unwrap_or_default();
        let [one] = read.as_slice() else { return None };
        body.push(line(one));
    }
    let done = body.iter().filter(|line| !line.step.is("note") || says_nothing(&line.step)).count();
    // “For each subpath _subpath_ in _path_, run the following substeps. These substeps mutate the subpaths in _path_ in vivo.” (HTML §4.12.5.1.4):
    // what only tells something behind a line with steps under it is the first of those.
    if let [first, notes @ ..] = body.as_slice()
        && opens(&first.step)
        && notes.iter().all(|line| line.step.is("note") && !says_nothing(&line.step))
    {
        return Some(Line { body: notes.to_vec(), ..first.clone() });
    }
    match done {
        0 => None,
        _ => Some(Line { label: None, step: Term::node(SEVERAL, vec![]), body }),
    }
}

/// A step whose call passes on what it throws.
fn passes_on(step: &Term) -> Term {
    match step {
        Term::Node(head @ ("let" | "set"), parts) if parts[1].is("call") => {
            Term::node(head, vec![parts[0].clone(), Term::node("try", vec![parts[1].clone()])])
        }
        Term::Node(head @ ("return" | "perform"), parts) if parts[0].is("call") => {
            Term::node(head, vec![Term::node("try", vec![parts[0].clone()])])
        }
        other => other.clone(),
    }
}

/// Whether a step has an effect: what is performed is a call, and what is changed is not a copy that the
/// step itself made.
fn does_something(term: &Term) -> bool {
    fn is_call(term: &Term) -> bool {
        match term {
            Term::Node("call" | "method" | "internal" | "apply" | "sdo", _) => true,
            Term::Node("try" | "bang", parts) => is_call(&parts[0]),
            _ => false,
        }
    }
    let is_copy = |t: &Term| t.is("prim") && t.parts()[0].text() == "copy";
    let here = match term {
        Term::Node("perform", parts) => is_call(&parts[0]),
        // What it changes comes last: “append a copy of _policy_ into the list” changes the list and not the copy.
        Term::Node("act", parts) => !parts[1].parts().last().is_some_and(is_copy),
        _ => true,
    };
    here && term.parts().iter().all(does_something)
}

/// Whether a line of the standard says a step: it is what the phrasebook reads, and all it reads. A
/// step whose words are only printed (`{unread}`) has to print as the line, which reads as nothing.
fn says(language: Language, step: &Term, text: &Text) -> bool {
    match readings(language, text).as_deref() {
        Ok([]) => language.book.solve(step, "line", text).is_some(),
        Ok([reading]) => reading == step,
        _ => false,
    }
}

/// Steps read with the phrasebook. `??` is in front of a line that was not read, or is several.
fn draft(language: Language, steps: &[Step], indent: usize, out: &mut String) -> bool {
    let mut whole = true;
    let pad = " ".repeat(indent);
    let noted = |text: &str| format!("note \"{}\"", text.replace('"', "\\\""));
    for step in steps {
        if let Some(why) = step.text.strip_prefix(LEFT_OUT) {
            let step = match why {
                "" => UNTRANSCRIBED.to_string(),
                why => format!("note \"{LEFT_OUT} {why}\""),
            };
            out.push_str(&format!("{pad}{step}\n"));
            continue;
        }
        if &*step.text == LEFT_OUT_STEP {
            out.push_str(&format!("{pad}{UNTRANSCRIBED}\n"));
            continue;
        }
        if let Some(text) = step.text.strip_prefix(NOTED) {
            out.push_str(&format!("{pad}{}\n", noted(text)));
            continue;
        }
        // Too many readings are as good as none.
        match readings(language, &step.text).unwrap_or_default().as_slice() {
            [reading] => out.push_str(&format!("{pad}{}\n", print::step(reading))),
            several => {
                whole = false;
                out.push_str(&format!("{pad}?? {}\n", step.text));
                for reading in several {
                    out.push_str(&format!("{pad}??   {}\n", print::step(reading)));
                }
            }
        }
        whole &= draft(language, &step.body, indent + 2, out);
    }
    whole
}

/// What a paragraph says besides the words that introduce an algorithm. `The getter steps are to … Its
/// setter steps are to do nothing.` leaves what stands at the `…`.
fn rest_of(paragraph: &Text, words: &str) -> Option<Text> {
    let rest = match words.split_once(" … ") {
        Some((before, after)) => paragraph.strip_prefix(before)?.strip_suffix(after)?,
        None => paragraph.strip_prefix(words)?,
    };
    Some(paragraph.piece(rest.trim()))
}

/// The step of an algorithm that has one, in the paragraph that introduces it.
fn only_step(text: &Text, under: &[Step]) -> Step {
    let mut step = whatwg::one_line(&text.capital());
    step.body.extend(under.iter().cloned());
    step
}

/// The words that introduce an algorithm, when its only step is in the same paragraph: up to
/// `steps are to `, or up to the first colon.
fn introduction(text: &str) -> &str {
    match text.find(" steps are to") {
        Some(at) => &text[..at + " steps are to".len()],
        None => text.find(": ").map_or(text, |at| &text[..=at]),
    }
}

/// The text of steps that are left out.
const LEFT_OUT: &str = "(left out)";

/// In front of a line that is kept as a note.
const NOTED: &str = "(note)";

/// The text of a step that is left out by itself.
const LEFT_OUT_STEP: &str = "(left out here)";

/// Leave out the lines that start with one of `starts`, with what is under them.
fn leave_out_lines(steps: &mut [Step], starts: &[&str]) {
    for step in steps {
        match starts.iter().any(|start| step.text.starts_with(start)) {
            true => *step = Step { label: None, text: LEFT_OUT_STEP.into(), body: vec![] },
            false => leave_out_lines(&mut step.body, starts),
        }
    }
}

/// Mark the lines that start with one of `starts`.
fn note_lines(steps: &mut [Step], starts: &[&str]) {
    for step in steps {
        note_lines(&mut step.body, starts);
        if starts.iter().any(|start| step.text.starts_with(start)) {
            step.text = format!("{NOTED}{}", step.text).into();
        }
    }
}

/// Leave out the steps under the lines that start with one of `under`.
fn leave_out(steps: &mut [Step], under: &[&str]) {
    for step in steps {
        let start = |line: &&&str| step.text.starts_with(line.split(" | ").next().unwrap_or(""));
        match under.iter().find(start) {
            Some(line) => {
                let why = line.split_once(" | ").map_or("", |(_, why)| why);
                step.body = vec![Step { label: None, text: format!("{LEFT_OUT}{why}").into(), body: vec![] }];
            }
            None => leave_out(&mut step.body, under),
        }
    }
}

/// Write the steps of the entries of a file that have none: `clause <id>` with a header and nothing
/// else becomes the standard's words and the steps the phrasebook reads. Everything else stays.
/// Below the header, before the steps are filled in, `leave out: <text>` leaves out the steps that start so,
/// and `leave out under: <text>` the steps under
/// the lines that start so, and a run that gets there stops. With ` | <why>` at its end the run goes on,
/// because what is left out can not be seen. `note: <text>` keeps the lines that start so as notes, for
/// the same reason.
fn fill(web: &Web, language: Language, page: &Standard, name: &str) -> Result<bool> {
    let path = web.data.join(format!("{name}.notation"));
    let text = edition::read(&path)?;
    let lines: Vec<&str> = text.lines().collect();
    let mut out = String::new();
    let mut whole = true;
    let mut i = 0;
    while i < lines.len() {
        let end = (i + 1..lines.len()).find(|&j| !lines[j].is_empty() && !lines[j].starts_with([' ', '#']));
        // Comments in front of the next entry belong to it.
        let own = |end: usize| lines[end - 1].is_empty() || lines[end - 1].starts_with('#');
        let mut end = end.unwrap_or(lines.len());
        if lines[i + 1..end].iter().any(|l| l.starts_with('#')) {
            while end > i + 1 && own(end) {
                end -= 1;
            }
        }
        // Steps that an earlier draft could not read are read again, with those around them.
        let is_draft = lines[i..end].iter().any(|line| line.trim_start().starts_with("??"));
        let kept = lines[i..end].iter().copied().filter(|line| !(is_draft && line.starts_with("    ")));
        let block: Vec<&str> = kept.collect();
        let steps = block.iter().filter(|l| l.starts_with("    ")).count();
        i = end;
        let Some(head) = block[0].strip_prefix("clause ").filter(|h| steps == 0 || !h.contains(": ")) else {
            out.push_str(&block.join("\n"));
            out.push('\n');
            continue;
        };
        let (id, words) = head.split_once(": ").map_or((head, None), |(id, words)| (id, Some(words)));
        let algorithm = page.algorithm(id)?;
        let words = match words {
            Some(words) => words,
            None if algorithm.steps.is_empty() => introduction(&algorithm.intro),
            None => &algorithm.intro,
        };
        let rest = rest_of(&algorithm.intro, words);
        let rest = rest.with_context(|| format!("other words in {id}: {}", algorithm.intro))?;
        if steps > 0 {
            // Steps written by hand: only the words are missing.
            out.push_str(&format!("clause {id}: {words}\n{}\n", block[1..].join("\n")));
            continue;
        }
        let mut steps = match rest.is_empty() {
            true => algorithm.steps.clone(),
            false => vec![only_step(&rest, &algorithm.steps)],
        };
        let left_out = block.iter().filter_map(|l| l.trim().strip_prefix("leave out under: "));
        leave_out(&mut steps, &left_out.collect::<Vec<_>>());
        let left_out = block.iter().filter_map(|l| l.trim().strip_prefix("leave out: "));
        leave_out_lines(&mut steps, &left_out.collect::<Vec<_>>());
        let noted = block.iter().filter_map(|l| l.trim().strip_prefix("note: "));
        note_lines(&mut steps, &noted.collect::<Vec<_>>());
        out.push_str(&format!("clause {id}: {words}\n"));
        let header = block.iter().skip(1);
        let directives = ["leave out: ", "leave out under: ", "note: "];
        let directive = |l: &str| directives.iter().any(|d| l.starts_with(d));
        let header = header.filter(|l| !l.is_empty() && !directive(l.trim()));
        out.push_str(&format!("\n{}\n", header.copied().collect::<Vec<_>>().join("\n")));
        whole &= draft(language, &steps, 4, &mut out);
        out.push('\n');
    }
    while out.contains("\n\n\n") {
        out = out.replace("\n\n\n", "\n\n");
    }
    edition::write(&path, &(out.trim_end().to_string() + "\n"))?;
    for line in out.lines().filter(|l| l.trim_start().starts_with("??")) {
        println!("{}", line.trim());
    }
    Ok(whole)
}

/// What a comparison found.
#[derive(Default)]
struct Found {
    wrong: Vec<String>,
    /// The steps that are the standard's.
    compared: usize,
    /// The standard's steps that `untranscribed` stands for: their places, and what they say. A run that gets
    /// there stops.
    left_out: Vec<(String, String)>,
}

/// Steps that are left out.
fn leave(steps: &[Step], place: &str, found: &mut Found) {
    for (i, step) in steps.iter().enumerate() {
        let place = format!("{place}{}", i + 1);
        found.left_out.push((place.clone(), step.text.to_string()));
        leave(&step.body, &format!("{place}."), found);
    }
}

/// Whether a step is `note "nothing"`, which the reader makes of “Do nothing.”
fn says_nothing(step: &Term) -> bool {
    matches!(step, Term::Node("note", parts) if parts[0].text() == "nothing")
}

/// Compare the steps of an algorithm with the standard's.
fn compare(language: Language, lines: &[Line], steps: &[Step], place: &str, found: &mut Found) {
    if untranscribed(lines) && !steps.is_empty() {
        leave(steps, place, found);
        return;
    }
    for (i, step) in steps.iter().enumerate() {
        let place = format!("{place}{}", i + 1);
        let Some(line) = lines.get(i) else {
            found.wrong.push(format!("step {place} is missing: {}", step.text));
            return;
        };
        if line.label != step.label {
            let shown = |label: &Option<String>| {
                label.as_ref().map_or_else(|| "no label".to_string(), |label| format!("the label `{label}`"))
            };
            found.wrong.push(format!(
                "step {place} has {}, and the entry {}",
                shown(&step.label),
                shown(&line.label)
            ));
        }
        if line.step.is(UNTRANSCRIBED) {
            // It stands for this step.
            found.left_out.push((place.clone(), step.text.to_string()));
            leave(&step.body, &format!("{place}."), found);
            continue;
        }
        // What only tells something behind a line with steps under it is the first of those.
        let notes =
            line.body.iter().take_while(|inner| inner.step.is("note") && !says_nothing(&inner.step)).count();
        if opens(&line.step) && notes > 0 && !line.step.is(SEVERAL) {
            let said = read_step(language, &Step { label: None, text: step.text.clone(), body: vec![] });
            if said.is_some_and(|read| read.step == line.step && read.body == line.body[..notes]) {
                found.compared += 1;
                compare(language, &line.body[notes..], &step.body, &format!("{place}."), found);
                continue;
            }
        }
        // “Do nothing.” does nothing, and the steps after it follow. So does a sentence that only explains something.
        if line.step.is("note")
            && only_tells(language, &step.text)
            && line.step.parts()[0].text() == &*step.text
        {
            found.compared += 1;
        } else if line.step.is("note") && !says_nothing(&line.step) {
            // A run would go on as if the step were not there.
            found.wrong.push(format!(
                "step {place} is only a note, and a run would go past it: transcribe it, or write `{UNTRANSCRIBED}`\n  \
                 standard:  {}",
                step.text
            ));
        } else if line.step.is(SEVERAL) {
            // A line for each sentence of the step, as reading them gives, and the steps under it under the last one.
            let mut said = line.body.clone();
            let under = said.last_mut().map(|last| std::mem::take(&mut last.body)).unwrap_or_default();
            if !under.is_empty() {
                compare(language, &under, &step.body, &format!("{place}."), found);
            }
            match read_step(language, &Step { label: None, text: step.text.clone(), body: vec![] }) {
                Some(read) if read.step.is(SEVERAL) && read.body == said => found.compared += 1,
                read => {
                    let shown = |lines: &[Line]| {
                        lines.iter().map(|l| print::step(&l.step)).collect::<Vec<_>>().join("\n             ")
                    };
                    let read = read.map_or_else(
                        || "nothing".to_string(),
                        |line| {
                            if line.step.is(SEVERAL) { shown(&line.body) } else { print::step(&line.step) }
                        },
                    );
                    found.wrong.push(format!(
                        "step {place} says something else\n  standard:  {}\n  it reads:  {read}\n  committed: {}",
                        step.text,
                        shown(&said),
                    ));
                }
            }
            if step.body.is_empty() != under.is_empty() {
                found.wrong.push(format!(
                    "step {place} has steps under it, which belong under the last of its sentences"
                ));
            }
            continue;
        } else if says(language, &line.step, &step.text) {
            found.compared += 1;
        } else {
            let read: Vec<String> = match readings(language, &step.text) {
                Ok(read) => read.iter().map(print::step).collect(),
                Err(e) => vec![e.to_string()],
            };
            let read = if read.is_empty() { "nothing".to_string() } else { read.join("\n             ") };
            found.wrong.push(format!(
                "step {place} says something else\n  standard:  {}\n  it reads:  {read}\n  committed: {}",
                step.text,
                print::step(&line.step),
            ));
        }
        compare(language, &line.body, &step.body, &format!("{place}."), found);
    }
    if lines.len() > steps.len() {
        found.wrong.push(format!("step {place}{} is not in the standard", steps.len() + 1));
    }
}

/// The values that an introduction gives to arguments that are left out: “(default false)”, “with default « »”, “defaulting to *"number"*”. What
/// it says is read as in a step, and one that is not read is an error, so that none is lost.
fn defaults_said(language: Language, words: &Text) -> Result<Vec<(String, String)>> {
    /// The alias that something is said of, outside of what the parentheses in between say about it.
    fn before(words: &str) -> Option<&str> {
        let mut depth = 0;
        let mut end = None;
        for (i, c) in words.char_indices().rev() {
            match c {
                ')' => depth += 1,
                '(' => depth -= 1,
                '_' if depth <= 0 => {
                    end = Some(i);
                    break;
                }
                _ => {}
            }
        }
        let name = words[..end?].rsplit('_').next().unwrap_or_default();
        (!name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric())).then_some(name)
    }
    const SAYS: &[&str] = &[
        "(default ",
        "(default: ",
        "(defaulting to ",
        " with default ",
        ", defaulting to ",
        " boolean defaulting to ",
    ];
    let mut found: Vec<(usize, usize, bool)> = Vec::new();
    for says in SAYS {
        found.extend(words.match_indices(says).map(|(i, _)| (i, i + says.len(), says.starts_with('('))));
    }
    found.sort_unstable();
    let mut out = Vec::new();
    for (at, from, is_in_parentheses) in found {
        // “return _pi_'s attribute map[_name_] with default null” (DOM §4.13) says what the map gives, and nothing of _name_.
        if words[..at].ends_with(']') {
            continue;
        }
        // “To add a token with default position” (URL Pattern §2.1.2) has it as a part of its name.
        let Some(name) = before(&words[..at]) else { continue };
        let rest = &words[from..];
        // The end of the parentheses, or else the first end of a part of the sentence with which the words are a value.
        let mut depth = 0;
        let mut ends: Vec<usize> = Vec::new();
        for (i, c) in rest.char_indices() {
            match c {
                '(' | '«' => depth += 1,
                ')' if depth == 0 => {
                    ends.push(i);
                    break;
                }
                ')' | '»' => depth -= 1,
                ',' | ':' | ' ' | '.' if depth == 0 && !is_in_parentheses => ends.push(i),
                _ => {}
            }
        }
        if !is_in_parentheses {
            ends.push(rest.len());
        }
        // “with default _node_'s node document”: the words of one link stay together, or the value would be _node_'s node, which something else has.
        let is_whole = |end: &&usize| {
            let at = from + **end;
            !words.links().iter().any(|link| link.start < at && at < link.end)
        };
        let read = |end: &usize| {
            let text = words.slice(from, from + end).trimmed();
            let text = ["if unspecified", "if not specified"]
                .iter()
                .find_map(|more| Some(text.slice(0, text.strip_suffix(more)?.len()).trimmed()))
                .unwrap_or(text);
            let found = read::every(language, "expr", &text).ok()?;
            let least = found.first()?.1;
            let mut best = found.into_iter().take_while(|(_, cost)| *cost == least).map(|(term, _)| term);
            best.next().filter(|_| best.next().is_none())
        };
        let value = ends.iter().filter(is_whole).find_map(read);
        let value = value.with_context(|| {
            format!("the default of _{name}_ is not read: {}", rest.chars().take(60).collect::<String>())
        })?;
        // “optional names (a list of strings) with default …” is about the last alias.
        out.push((name.to_string(), print::expr(&value)));
    }
    Ok(out)
}

/// The arguments of an algorithm that its steps never look at.
fn ignored(header: &Header, lines: &[Line]) -> Vec<String> {
    fn looks(term: &Term, name: &str) -> bool {
        matches!(term, Term::Node("var", x) if x[0].text() == name)
            || term.parts().iter().any(|t| looks(t, name))
    }
    fn some(lines: &[Line], name: &str) -> bool {
        lines.iter().any(|line| looks(&line.step, name) || some(&line.body, name))
    }
    let names = header.params.iter().map(|param| param.parts()[1].text().to_string());
    names.filter(|name| !some(lines, name)).collect()
}

/// Names one after the other, or that there are none.
fn in_words(names: &[String]) -> String {
    match names {
        [] => "nothing".to_string(),
        names => names.join(", "),
    }
}

/// Whether steps ask something and answer the same whatever comes out: `if x is ~a~ then return y` with `return y` behind it. What does more than ask and answer is none of these, and
/// conditions that only say `false` answer `true` behind the last one (`answer_at_the_end`): their last step asks, and has no other way.
fn answers_the_same_either_way(lines: &[Line]) -> bool {
    /// The answers of a step, or nothing when it does something else.
    fn of_step<'a>(step: &'a Term, body: &'a [Line], out: &mut Vec<&'a Term>) -> bool {
        match step {
            Term::Node("return", parts) => {
                out.push(&parts[0]);
                true
            }
            Term::Node("ifthen" | "elseifthen", parts) => of_step(&parts[1], &[], out),
            Term::Node("elsedo", parts) => of_step(&parts[0], &[], out),
            Term::Node("ifthenelse", parts) => of_step(&parts[1], &[], out) && of_step(&parts[2], &[], out),
            Term::Node("if" | "elseif" | "else", _) => of_lines(body, out),
            Term::Node("let" | "note" | "claim", _) => true,
            _ => false,
        }
    }
    fn of_lines<'a>(lines: &'a [Line], out: &mut Vec<&'a Term>) -> bool {
        lines.iter().all(|line| of_step(&line.step, &line.body, out))
    }
    let mut answers = Vec::new();
    let ends = lines
        .last()
        .is_some_and(|line| ["return", "ifthenelse", "elsedo", "else"].iter().any(|kind| line.step.is(kind)));
    of_lines(lines, &mut answers)
        && ends
        && answers.len() > 1
        && answers.iter().all(|answer| *answer == answers[0])
}

/// Whether steps look at nothing: not at an argument, not at a field, and they call nothing. What ECMA-262 asks a host
/// (`definition`) can have such an answer, and a Record is a new thing each time: a struct with what it starts with.
fn is_constant(lines: &[Line]) -> bool {
    fn looks(term: &Term) -> bool {
        const VALUES: &[&str] = &[
            "undefined",
            "null",
            "true",
            "false",
            "enum",
            "string",
            "number",
            "math",
            "bigint",
            "constant",
            "list",
        ];
        match term {
            Term::Node(head, parts) => !VALUES.contains(head) || parts.iter().any(looks),
            _ => term.parts().iter().any(looks),
        }
    }
    !lines.is_empty()
        && lines.iter().all(|line| match &line.step {
            Term::Node("return", value) => !looks(&value[0]),
            Term::Node("note" | "claim", _) => true,
            _ => false,
        })
}

/// Whose steps an entry has.
fn own_of(header: &file::Header) -> Option<Own> {
    let one = |param: &Term| -> Option<(String, bool)> {
        Some((param.parts().get(1)?.text().to_string(), param.parts().first()?.text() != "required"))
    };
    let params: Vec<(String, bool)> = header.params.iter().filter_map(one).collect();
    bulk::own(&header.name, params.iter().map(|(name, optional)| (name.as_str(), *optional)))
}

/// Whether the only step of an algorithm does something, and its entry gives what that gives: “To append _node_ to _parent_: pre-insert _node_
/// into _parent_ before null.”
fn is_done(language: Language, steps: &[Step], value: &[Term]) -> Result<bool> {
    let [only] = steps else { return Ok(false) };
    Ok(only.body.is_empty()
        && matches!(readings(language, &only.text)?.as_slice(), [Term::Node("perform", read)] if read == value))
}

/// The algorithm that an entry is about. A list that no id names has its number in its section, `RectElement/2`; one of several that share a
/// list has its own words.
fn algorithm_of(page: &Standard, id: &str, words: &str) -> Result<whatwg::Algorithm> {
    let listed = page.lists().iter().find(|listed| listed.id == *id).map(|listed| listed.algorithm.clone());
    match (page.algorithm(id), listed) {
        (Ok(algorithm), Some(listed))
            if rest_of(&algorithm.intro, words).is_none() || algorithm.steps != listed.steps =>
        {
            Ok(listed)
        }
        (Ok(algorithm), _) => Ok(algorithm),
        (Err(_), Some(listed)) => Ok(listed),
        (Err(e), None) => Err(e),
    }
}

fn check_entry(language: Language, page: Option<&Standard>, entry: &Entry) -> Result<Found> {
    let id = &entry.clause.id;
    if let (Some(_), Source::Prose) = (fields::member_of(entry), entry.source) {
        // “When an event is created the attribute must be initialized to null.” A second agent reads what is made of the words.
        let page = page.context("no standard to quote here")?;
        let mut found = Found::default();
        let words = &entry.words;
        // A name in a list, “dispatch flag”, is not a step that says to dispatch something.
        let is_the_name = page.algorithm(id).is_ok_and(|named| named.intro.contains(words));
        if !is_the_name && !page.paragraph(id)?.contains(words) && !page.says_under(id, words) {
            found.wrong.push(format!("the standard says nowhere there: {words}"));
        }
        return Ok(found);
    }
    if let Some((of, field, kind)) = fields::member_of(entry)
        && entry.source == Source::Clause
    {
        let held = fields::of_definition(
            page.context("no standard to quote here")?,
            language.vocabulary,
            language.standard,
            id,
        );
        let held =
            held.with_context(|| format!("no sentence says that something has what `{id}` defines"))?;
        let mut found = Found::default();
        let is_same = held.of == of && held.field == field && *held.intro == *entry.words;
        match fields::readings_of(language, &held.rest).as_slice() {
            [read] if is_same && read == kind => found.compared += 1,
            read => found.wrong.push(format!(
                "the standard says something else: {}.[[{}]], “{}” is {}",
                held.of,
                held.field,
                held.rest,
                read.iter().map(print::ty).collect::<Vec<_>>().join(" ∥ ")
            )),
        }
        return Ok(found);
    }
    if entry.source == Source::Data {
        // Its whole file is compared with the page (`tables::file`).
        return Ok(Found::default());
    }
    // A table of ours, from sentences of many places: which longhands each shorthand has.
    if entry.source == Source::Helper && matches!(entry.clause.items.as_slice(), [Item::Table(_)]) {
        return Ok(Found::default());
    }
    // What the objects of an interface have, where no definition says it: “Each `Module` object has the following internal slots:”.
    if entry.source == Source::Helper && matches!(entry.clause.items.as_slice(), [Item::Members(_)]) {
        return Ok(Found::default());
    }
    if let Some(table) = values::table_of(entry) {
        let again = values::entry(page.context("no standard to quote here")?, id)?;
        let mut found = Found::default();
        match values::are_the_same(&again, entry)? {
            true => found.compared += table.rows.len(),
            false => {
                let shown = [&again, entry].map(|entry| show(std::slice::from_ref(entry)));
                let other = shown[0].lines().zip(shown[1].lines()).find(|(one, other)| one != other);
                let (one, other) = other.unwrap_or(("more or fewer rows", ""));
                found.wrong.push(format!(
                    "the standard's table has something else\n  standard: {one}\n  notation: {other}"
                ));
            }
        }
        return Ok(found);
    }
    let [Item::Algorithm(header, lines)] = entry.clause.items.as_slice() else {
        bail!("an entry has one algorithm, one member or one table");
    };
    let own = own_of(header);
    let language = language.of(own.as_ref());
    let mut found = Found::default();
    let quoted = page.context("no standard to quote here");
    let is_answer = matches!(entry.source, Source::Prose | Source::Own | Source::Helper)
        && header.kind != Kind::Definition;
    let ignored = if is_answer && !untranscribed(lines) { ignored(header, lines) } else { vec![] };
    if !is_constant(lines) && ignored != entry.ignores {
        found.wrong.push(format!(
            "it never looks at {}, and says that it ignores {}: write what the words say about them, or \
             `ignores <names>: <why>` under its first line",
            in_words(&ignored),
            in_words(&entry.ignores)
        ));
    }
    if page.is_some() && entry.source != Source::Helper {
        let introduced = page.and_then(|page| page.algorithm(id).ok()).map(|algorithm| algorithm.intro);
        let own = Text::from(entry.words.as_str());
        let said = match defaults_said(
            language,
            introduced.as_ref().filter(|intro| intro.starts_with(&entry.words)).unwrap_or(&own),
        ) {
            Ok(said) => said,
            Err(why) => {
                found.wrong.push(format!("{why:#}"));
                vec![]
            }
        };
        let given: Vec<(String, String)> = header
            .params
            .iter()
            .filter_map(|param| {
                let [_, alias, _, default] = param.parts() else { return None };
                Some((alias.text().to_string(), print::expr(default)))
            })
            .collect();
        let sorted = |defaults: &[(String, String)]| defaults.iter().cloned().collect::<BTreeSet<_>>();
        if sorted(&given) != sorted(&said) {
            found
                .wrong
                .push(format!("the standard gives the defaults {said:?}, and the header has {given:?}"));
        }
    }
    let is_open = entry.source == Source::Open;
    if is_open != !entry.chosen.is_empty() {
        found.wrong.push("only what a standard leaves open is `chosen`, and always with what is".to_string());
    }
    if is_open && !OPEN.iter().any(|word| entry.words.contains(word)) {
        found.wrong.push(format!("these words leave nothing to the user agent: {}", entry.words));
    }
    if answers_the_same_either_way(lines) {
        found
            .wrong
            .push("it asks something and answers the same either way: write what the words say".to_string());
    }
    // “When the suspendRedraw method is called, it must return 1.” “The `type` IDL attribute must return the value *"textarea"*.” “… must return the string *"fieldset"*.”
    let says_so = lines.last().is_some_and(|line| {
        let Term::Node("return", value) = &line.step else { return false };
        let answer = print::expr(&value[0]);
        entry.words.contains(&format!("return {answer}"))
            || entry.words.contains(&format!("return the value *{answer}*"))
            || entry.words.contains(&format!("is the string *{answer}*"))
            || entry.words.contains(&format!("return the string *{answer}*"))
            || entry.words.contains(&format!("are to return *{answer}*"))
    });
    // The default of what a host defines can be one answer, where its words say that it is the default. And a method answers for the kind of Record that it is of.
    let is_default = header.kind == Kind::Host && entry.words.contains("default");
    let is_of_a_kind = header.kind == Kind::Method;
    // “must do nothing”, “defined to have no effect”: the words themselves have the only answer.
    let nothing = ["must do nothing", "are to do nothing", "defined to have no effect"];
    let does_nothing = nothing.iter().any(|says| entry.words.contains(says));
    if is_answer && !is_default && !is_of_a_kind && is_constant(lines) && !says_so && !does_nothing {
        found.wrong.push(format!(
            "it answers the same whatever it is asked: write what the words say, or `{UNTRANSCRIBED}`"
        ));
    }
    match entry.source {
        Source::Own => {
            ensure!(page.is_none(), "an algorithm of our own belongs in spec-data/{OWN}/");
            if entry.words.contains(['§', '“']) {
                found.wrong.push(format!(
                    "it has its words from a standard, so it belongs beside that standard: {}",
                    entry.words
                ));
            }
        }
        // The definition or the section that it is for, and the words are ours.
        Source::Helper => {
            let page = quoted?;
            if !page.has_a_heading(id) {
                page.paragraph(id)?;
            }
        }
        Source::Data => bail!("an entry of data has a table"),
        Source::Prose | Source::Open => {
            let page = quoted?;
            // A paragraph that defines nothing has no id of its own, and its section's is the nearest. That heading can be one without an id.
            // What an implementation may do can stand in a note, and nothing else is taken from one.
            let is_in_a_note =
                entry.source == Source::Open && !id.contains('#') && page.says_in_a_note(id, &entry.words);
            let is_under = is_in_a_note || page.says_under(id, &entry.words);
            let text = if is_under { Text::default() } else { page.paragraph(id)? };
            if !is_under && !text.contains(&entry.words) {
                let words = &entry.words;
                found.wrong.push(format!(
                    "the standard says something else\n  standard: {text}\n  notation: {words}"
                ));
            }
        }
        Source::Clause => {
            let algorithm = algorithm_of(quoted?, id, &entry.words)?;
            match rest_of(&algorithm.intro, &entry.words) {
                None => found.wrong.push(format!(
                    "the standard introduces it with other words\n  standard: {}\n  notation: {}",
                    algorithm.intro, entry.words
                )),
                Some(rest) if rest.is_empty() => compare(language, lines, &algorithm.steps, "", &mut found),
                // The only step, in the same paragraph.
                Some(rest) => {
                    let mut own = own_of(header);
                    if let Some(own) = &mut own {
                        own.it = said::it(header, &entry.words);
                    }
                    let language = language.of(own.as_ref());
                    let only = [only_step(&said::as_a_step(&rest, &entry.words), &algorithm.steps)];
                    if let [Line { step: Term::Node("return", value), body, .. }] = lines.as_slice()
                        && body.is_empty()
                        && is_done(language, &only, value)?
                    {
                        found.compared += 1;
                        return Ok(found);
                    }
                    compare(language, lines, &only, "", &mut found);
                }
            }
        }
    }
    if entry.source != Source::Clause {
        stops(lines, "", &mut found);
    }
    Ok(found)
}

/// The steps of a reading that are left out: a run that gets there stops.
fn stops(lines: &[Line], place: &str, found: &mut Found) {
    for (i, line) in lines.iter().enumerate() {
        let place = format!("{place}{}", i + 1);
        if line.step.is(UNTRANSCRIBED) {
            found.left_out.push((place.clone(), String::new()));
        }
        stops(&line.body, &format!("{place}."), found);
    }
}

/// The list beside a transcription of what is missing: the steps that are left out, the operations that nothing defines, and the words that
/// nothing has.
#[derive(Default)]
struct Lists {
    steps: String,
    operations: String,
    words: String,
    begun: String,
}

impl Lists {
    const HEAD: &str = "# What is missing here (spec 004 FR17, FR25): the steps that are left out, by algorithm and place, the operations that the algorithms\n\
         # call and nothing defines, and the words of the text that neither a step nor a unit has. A run that gets to such a step or\n\
         # operation stops and names it. `notation web lists` writes this list, and `gen --check` compares it.\n";
    /// What stands in front of the aliases that a text begins with “Set”, which are not missing.
    const BEGUN: &str = "# The aliases that the text begins with “Set” and not with “Let”: whoever reads the steps sees here that no name is one with a mistake.\n";
    fn add(&mut self, entry: &Entry, found: &Found) {
        let [Item::Algorithm(header, lines)] = entry.clause.items.as_slice() else { return };
        let name = &header.name;
        let begun = aliases::introduce(&header.given(), &mut lines.clone());
        if !begun.is_empty() {
            let begun: Vec<&str> = begun.iter().map(String::as_str).collect();
            self.begun.push_str(&format!("{name}: {}\n", begun.join(", ")));
        }
        if !found.left_out.is_empty() {
            let places: Vec<&str> = found.left_out.iter().map(|(place, _)| place.as_str()).collect();
            self.steps.push_str(&format!("{name}: {}\n", places.join(", ")));
        }
    }

    /// The operations that nothing defines, each with those that call it, and the words that nothing has.
    fn add_missing(&mut self, names: &names::Names, web: &Web) {
        for (operation, callers) in names.missing(&web.name) {
            let callers = callers.into_iter().collect::<Vec<_>>().join(", ");
            self.operations.push_str(&format!("{operation}: {callers}\n"));
        }
        for Lost { heading, words, .. } in web.standard.iter().flat_map(Standard::lost) {
            self.words.push_str(&format!("{heading}: {words}\n"));
        }
    }

    /// The file with its text.
    fn file(&self, data: &Path) -> (PathBuf, String) {
        let mut out = Lists::HEAD.to_string();
        let parts = [
            ("steps", &self.steps),
            ("operations", &self.operations),
            ("words", &self.words),
            ("begun with set", &self.begun),
        ];
        for (name, lines) in parts.into_iter().filter(|(_, lines)| !lines.is_empty()) {
            let says = if name == "begun with set" { Lists::BEGUN } else { "" };
            out += &format!("\n{says}[{name}]\n{lines}");
        }
        (data.join("missing.txt"), out)
    }
}

/// What to do with the comparison.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Show {
    /// What is wrong, and how much there is.
    Wrong,
    /// And every step that is left out.
    LeftOut,
    /// Write the lists beside the transcriptions.
    Lists,
    /// The wordings that pass over what a link of theirs leads to, and that nothing gives a reason for (`passed.rs`).
    Passed,
}

/// What the steps of all texts can call, to hold their calls against it.
struct Calls<'a> {
    library: &'a Library<'a>,
    primitives: arguments::Primitives,
    /// The algorithms of each text as the generator takes them: with its corrections.
    webs: BTreeMap<&'a str, Vec<Transcribed>>,
}

impl<'a> Calls<'a> {
    fn of(library: &'a Library) -> Result<Calls<'a>> {
        let parts =
            in_parallel(&library.webs, |web| web.corrected().with_context(|| format!("in {}", web.name)));
        let parts = parts.into_iter().collect::<Result<Vec<_>>>()?;
        let webs = library.webs.iter().map(|web| web.name.as_str()).zip(parts).collect();
        let primitives = arguments::Primitives::of(Path::new("."))?;
        Ok(Calls { library, primitives, webs })
    }

    /// The calls of a text that do not fit what they call. The steps of an algorithm are for a program with ECMA-262's edition, or for one with the texts that came after it,
    /// whose operations can take something else: all of its calls fit one of the two.
    fn wrong_in(&self, web: &Web) -> Result<Vec<String>> {
        let of_webs = self.webs.values().flat_map(|parts| headers_in(parts));
        // `Set` is an operation, and a function besides: a call by the plain name is one of the operation.
        let is_called = |header: &&Header| {
            !matches!(header.kind, Kind::Function | Kind::Internal | Kind::Method | Kind::Sdo)
        };
        let all = self.library.language_headers()?.iter().chain(of_webs).filter(is_called);
        let headers: arguments::Headers = all.map(|header| (header.name.as_str(), header)).collect();
        let mut with_later: Option<arguments::Headers> = None;
        let parts = self.webs.get(web.name.as_str()).context("a text of the library")?;
        let items = parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items);
        let mut out = Vec::new();
        for item in items {
            let Item::Algorithm(header, steps) = item else { continue };
            let wrong = arguments::wrong(steps, &headers, &self.primitives);
            if wrong.is_empty() {
                continue;
            }
            if with_later.is_none() {
                let later = self.library.later_headers()?.iter().filter(is_called);
                let mut all = headers.clone();
                all.extend(later.map(|header| (header.name.as_str(), header)));
                with_later = Some(all);
            }
            let later = with_later.as_ref().context("just made")?;
            if !arguments::wrong(steps, later, &self.primitives).is_empty() {
                out.extend(wrong.into_iter().map(|why| format!("{}: {why}", header.name)));
            }
        }
        Ok(out)
    }
}

/// Every committed file against its standard. How much of what it says is to be repaired is on its last line: a call for one text says forty lines that are none of that.
fn check(library: &Library, names: &[&str], what: Show) -> Result<bool> {
    let mut wrong = 0;
    let texts = library.wanted(names)?;
    for &web in &texts {
        if let (Show::Lists, Some(page), true) = (what, &web.standard, library::is_transcribed(&web.data)) {
            // First the tables, which the steps look something up in.
            let forms = tables::forms(web, page).with_context(|| format!("in {}", web.name))?;
            let (path, text) = tables::file(web, &forms);
            if text.is_empty() && path.is_file() {
                std::fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?;
                println!("removed {}", path.display());
            } else if !text.is_empty() && !std::fs::read_to_string(&path).is_ok_and(|old| old == text) {
                edition::write(&path, &text)?;
                println!("wrote {}", path.display());
            }
        }
    }
    // Then what several texts say together.
    if what == Show::Lists {
        for web in &library.webs {
            let Some((path, text)) = grammars::beside_a_text(library, &web.name)? else { continue };
            if !std::fs::read_to_string(&path).is_ok_and(|old| old == text) {
                edition::write(&path, &text)?;
                println!("wrote {}", path.display());
            }
        }
    }
    // What needs nothing of each other goes beside each other. The operations that nobody calls need the words and the names.
    let (words, defined, calls) = std::thread::scope(|scope| {
        let words = scope.spawn(|| vocabulary(library));
        let calls = scope.spawn(|| Calls::of(library));
        let defined = names::Names::of(library, Path::new("."));
        let ended = "no thread ends early";
        anyhow::Ok((words.join().expect(ended)?, defined?, calls.join().expect(ended)?))
    })?;
    let uncalled = defined.uncalled(library)?;
    let idl = all_idl(library)?;
    // Whoever pins a text that defines elements says which namespace they are in, for “is an ⟦`a`⟧ element” asks for that too.
    for (target, _) in words.iter().filter(|(_, meaning)| matches!(meaning, Meaning::Element(_))) {
        if vocabulary::element_kind(target).is_none() {
            println!("{target} is an element, and `element_kind` does not say of which namespace");
            wrong += 1;
        }
    }
    let texts: Vec<&Web> = texts.into_iter().filter(|web| library::is_transcribed(&web.data)).collect();
    // Beside each other: whoever asks for one text waits for the reading of all, and with this for no more when they ask for all.
    let read = Compared { library, words, defined, uncalled, calls, idl };
    // Which steps no run gets past is one question about all texts together, and goes beside those about each. Every value is followed through every step for it, which takes longer than all the rest: whoever writes the lists does not wait for it, for whoever compares them asks it, and `web stops lists` writes what came of it.
    let held = std::thread::scope(|scope| -> Result<_> {
        let held = (what == Show::Wrong).then(|| scope.spawn(|| kinds::hold(library, &texts, false)));
        for said in library::few_at_once(&texts, |web| read.check(web, what)) {
            let (said, own) = said?;
            print!("{said}");
            wrong += own;
        }
        held.map(|held| held.join().expect("no thread ends early")).transpose()
    })?;
    if let Some((said, own)) = held {
        print!("{said}");
        wrong += own;
    }
    to_repair(wrong).iter().for_each(|line| println!("{line}"));
    Ok(wrong == 0)
}

/// The last line of what is said of texts, when something of that is to be repaired.
fn to_repair(wrong: usize) -> Option<String> {
    let things = if wrong == 1 { "thing" } else { "things" };
    (wrong > 0).then(|| format!("{wrong} {things} to repair, in the lines above"))
}

/// What every text is held to, read of all of them.
struct Compared<'a> {
    library: &'a Library<'a>,
    words: Arc<Vocabulary>,
    defined: names::Names<'a>,
    uncalled: BTreeMap<&'a str, Vec<names::Uncalled>>,
    calls: Calls<'a>,
    idl: Arc<Idl>,
}

impl Compared<'_> {
    /// Every committed file of a text against its standard: what there is to say, and how much of that is to be repaired.
    fn check(&self, web: &Web, what: Show) -> Result<(String, usize)> {
        let Compared { library, words, defined, uncalled, calls, idl } = self;
        let (mut out, mut wrong) = (String::new(), 0);
        macro_rules! say {
            ($($what:tt)*) => {{ let _ = writeln!(out, $($what)*); }};
        }
        let (name, page) = (&web.name, web.standard.as_ref());
        let (mut algorithms, mut quoted) = (0, 0);
        let mut all = Found::default();
        let mut lists = Lists::default();
        let sections = web.sections()?;
        let read_again = |section: &Section| -> Result<()> {
            let again = parse(&show(&section.entries))?;
            ensure!(again == section.entries, "{name}/{} reads back differently", section.name);
            Ok(())
        };
        in_parallel(&sections, read_again).into_iter().collect::<Result<()>>()?;
        // The entries beside each other: HTML has as many as all other texts together.
        let entries: Vec<(&Section, &Entry)> = sections
            .iter()
            .flat_map(|section| section.entries.iter().map(move |entry| (section, entry)))
            .collect();
        let compared = in_parallel(&entries, |(section, entry)| -> Result<Found> {
            let mut found = check_entry(web.language(words), page, entry)
                .with_context(|| format!("{name}/{}: {}", section.name, entry.clause.id))?;
            if let [Item::Algorithm(header, _)] = entry.clause.items.as_slice() {
                found.wrong.extend(bulk::wrongly_also(idl, header));
            }
            Ok(found)
        });
        let mut compared = compared.into_iter();
        for section in &sections {
            for entry in &section.entries {
                let is_data = entry.source == Source::Data;
                ensure!(
                    !is_data
                        || [tables::FILE, grammars::FILE, grammars::PROPERTIES]
                            .contains(&section.name.as_str()),
                    "{name}/{} has a table of the page",
                    section.name
                );
                algorithms += usize::from(!is_data);
                quoted += usize::from(entry.source != Source::Clause && !is_data);
                let found = compared.next().context("each entry was compared")??;
                lists.add(entry, &found);
                for message in &found.wrong {
                    say!("{name}/{}: {}: {message}", section.name, entry.clause.id);
                }
                all.wrong.extend(found.wrong);
                all.compared += found.compared;
                if what == Show::LeftOut && !found.left_out.is_empty() {
                    say!("{name}/{}: {}: {}", section.name, entry.clause.id, entry.words);
                    for (place, text) in &found.left_out {
                        say!("  {}{place}. {text}", "  ".repeat(place.matches('.').count()));
                    }
                }
                all.left_out.extend(found.left_out);
            }
        }
        say!(
            "{name}: {algorithms} algorithms ({quoted} from a sentence or our own), {} corrections, {} steps equal the \
             standard's, {} left out, {} wrong",
            web.corrections()?.len(),
            all.compared,
            all.left_out.len(),
            all.wrong.len()
        );
        let added = answers_added(&web.corrected()?);
        if added > 0 {
            say!(
                "{name}: {added} algorithms say only when their answer is no, and have the answer yes at their end from us"
            );
        }
        let calls = calls.wrong_in(web)?;
        let callers = names::wrong_callers(library, web, &uncalled[web.name.as_str()]);
        calls.iter().chain(&callers).for_each(|message| say!("{name}: {message}"));
        wrong += all.wrong.len() + calls.len() + callers.len();
        lists.add_missing(defined, web);
        let mut files = vec![lists.file(&web.data)];
        if page.is_some() {
            for message in declared::wrong_arguments(library, web)? {
                say!("{name}: {message}");
                wrong += 1;
            }
            files.extend(declared::files(library, web)?);
            let back = back::back(web, words)?;
            for (place, text, why) in &back.wrong {
                say!("{name}: {place}: {why}\n  standard: {text}");
            }
            say!(
                "{name}: {} sentences are printed back with {} wordings, {} are not",
                back.same,
                back.dictionary.len(),
                back.wrong.len()
            );
            wrong += back.wrong.len();
            let is_a_thing = |target: &str| library.is_a_thing(target);
            let passed = passed::all(name, words, defined, &back.dictionary, is_a_thing);
            if what == Show::Passed {
                out.push_str(&format!("{name}\n{}", passed::show(&web.data, &passed)?));
                return Ok((out, wrong));
            }
            let passed = passed::wrong(&web.data, &passed)?;
            passed.iter().for_each(|message| say!("{name}: {message}"));
            wrong += passed.len();
            files.push((web.data.join("dictionary.txt"), back.dictionary.show()));
        }
        files.extend(grammars::beside_a_text(library, name)?);
        if let Some(page) = page {
            let forms = tables::forms(web, page).with_context(|| format!("in {name}"))?;
            let (path, text) = tables::file(web, &forms);
            if !text.is_empty() {
                files.push((path, text));
            } else if path.is_file() {
                say!("{} has tables, and the page has none of these", path.display());
                wrong += 1;
            }
            let rows: usize = forms.tables.values().map(|table| table.rows.len()).sum();
            if rows > 0 {
                say!("{name}: {rows} rows of {} tables are the page's", forms.tables.len());
            }
            for (words, why) in &forms.others {
                say!("{name}: a table is not read, {why}: {}", words.chars().take(120).collect::<String>());
            }
        }
        for (path, text) in files {
            if std::fs::read_to_string(&path).is_ok_and(|old| old == text) {
                continue;
            }
            if what == Show::Lists {
                edition::write(&path, &text)?;
                say!("wrote {}", path.display());
            } else {
                say!("{} is not what the transcription has: `notation web lists` writes it", path.display());
                wrong += 1;
            }
        }
        Ok((out, wrong))
    }
}

impl Web {
    /// Where the generated Lean goes: `lean/Web/Gen/Dom/R202612`, and `lean/Web/Gen/Page` for ours.
    fn edition(&self) -> Edition {
        let name = crate::code::module_of(&self.name);
        let version: String = self.version.chars().filter(char::is_ascii_alphanumeric).collect();
        let (directory, namespace) = match version.as_str() {
            "" => (name.clone(), name),
            _ => (format!("{name}/R{version}"), format!("{name}.R{version}")),
        };
        Edition {
            name: self.version.clone(),
            title: self.title.clone(),
            source: PathBuf::new(),
            data: self.data.clone(),
            lean: Path::new("lean/Web/Gen").join(directory),
            namespace: format!("Web.Gen.{namespace}"),
            input: self.name.clone(),
            file: String::new(),
            after: vec![],
            without: vec![],
        }
    }

    /// Whether the phrasebook says that a list has no steps: “`mode: no steps`” under `[definitions]`.
    fn has_no_steps(&self, listed: &Listed) -> bool {
        self.book.definitions.iter().any(|(id, what)| *id == listed.id && what == "no steps")
    }

    /// The steps that can not run as the standard writes them, and what is generated for them (spec 010 FR7).
    fn corrections(&self) -> Result<Vec<Correction>> {
        let path = self.data.join("corrections.txt");
        if !path.is_file() {
            return Ok(vec![]);
        }
        let all =
            corrections::parse(&edition::read(&path)?).with_context(|| format!("in {}", path.display()))?;
        // An operation that a text does not have is a helper beside it.
        let other = all.iter().find(|correction| !correction.is_of_steps());
        ensure!(other.is_none(), "{}: only steps are corrected in a text of the web", path.display());
        // What is ours has no text that could be wrong, and its second reader reads what the file says.
        for entry in self.sections()?.iter().flat_map(|section| &section.entries) {
            let (Source::Helper | Source::Own, [Item::Algorithm(header, _)]) =
                (entry.source, entry.clause.items.as_slice())
            else {
                continue;
            };
            let is_changed = |correction: &Correction| {
                correction.is_about(&entry.clause.id) && correction.is_of_the_steps_of(&header.name)
            };
            ensure!(
                !all.iter().any(is_changed),
                "{}: a correction of {}, which is ours: change its steps",
                path.display(),
                header.name
            );
        }
        Ok(all)
    }

    /// The Lean files of the transcription.
    fn lean(&self) -> Result<Files> {
        self.generated(self.corrected()?)
    }

    /// Whether the text defines a grammar that `gen` takes from its page.
    fn has_grammar(&self) -> bool {
        GRAMMARS.contains(&self.name.as_str())
    }

    /// The Lean of the grammar that the text defines, if it does: the file and what is in it. It is made from the page itself, with no
    /// transcription between them.
    fn grammar(&self, versions: &VersionSet) -> Result<Option<(String, String)>> {
        if !self.has_grammar() {
            return Ok(None);
        }
        let page = versions.directory(&self.name)?.join("spec.html");
        let grammar = idl_grammar::of_page(&whatwg::page(&edition::read(&page)?)?)?;
        let grammar = grammar.with_context(|| format!("{} has no grammar", page.display()))?;
        let namespace = format!("{}.Grammar", self.edition().namespace);
        let (productions, terminals) = grammar.sizes();
        println!(
            "{}: a grammar with {productions} productions, and {terminals} terminals with a regular expression",
            self.name
        );
        Ok(Some(("Grammar.lean".to_string(), idl_grammar::module(&grammar, &self.title, &namespace)?)))
    }

    /// The Lean of the tables of the Encoding Standard, made from its page and the files beside it, with no transcription between them.
    fn indexes(&self, versions: &VersionSet) -> Result<Option<String>> {
        if self.name != indexes::TEXT {
            return Ok(None);
        }
        let directory = versions.directory(&self.name)?;
        let page = whatwg::page(&edition::read(&directory.join("spec.html"))?)?;
        // The phrasebook says which value a definition is: `utf-8: value ~UTF-8~`.
        let value = |id: &str| {
            let (_, what) = self.book.definitions.iter().find(|(own, _)| own == id)?;
            Some(what.strip_prefix("value ~")?.strip_suffix('~')?.to_string())
        };
        Ok(Some(indexes::module(&page, &directory, value, &self.edition().namespace)?))
    }

    /// The transcription with its corrections, and the operations that make its structs.
    fn corrected(&self) -> Result<Vec<Transcribed>> {
        let sections = self.sections()?;
        let makers = makers(&self.name, &sections)?;
        let parts = sections.into_iter().map(transcribed).collect();
        let mut parts = corrections::apply(parts, &self.corrections()?)?;
        if !makers.is_empty() {
            parts.push(Transcribed {
                id: MAKERS.to_string(),
                top: String::new(),
                clauses: makers,
                layout: String::new(),
                words: Words::default(),
            });
        }
        Ok(parts)
    }

    /// What each of its algorithms calls in the generated Lean, by its name.
    fn calls(&self) -> Result<BTreeMap<String, BTreeSet<Name>>> {
        let parts = self.settled(self.corrected()?)?;
        let edition = self.edition();
        program::calls(&target(&edition), &self.book, &parts.iter().collect::<Vec<_>>())
    }

    /// The Lean of some parts.
    fn generated(&self, parts: Vec<Transcribed>) -> Result<Files> {
        let parts = self.settled(parts)?;
        let edition = self.edition();
        let parts: Vec<&Transcribed> = parts.iter().collect();
        program::generate(&target(&edition), &self.book, &parts, &[])
    }

    /// Some parts whose steps are such as the machine has them.
    fn settled(&self, parts: Vec<Transcribed>) -> Result<Vec<Transcribed>> {
        let others = declared::algorithms_of_members(&self.data)?;
        let part = |mut part: Transcribed| -> Result<Transcribed> {
            for item in part.clauses.iter_mut().flat_map(|clause| &mut clause.items) {
                if let Item::Algorithm(header, lines) = item
                    && !untranscribed(lines)
                {
                    let at = || format!("in {}: {}", part.id, header.name);
                    without_remarks(lines);
                    before::settle(&header.params, lines).with_context(at)?;
                    with_the_realm_of_this(header, lines);
                    aliases::resolve(&header.given(), lines).with_context(at)?;
                    stop_where_left_out(lines, &header.name, &[], 1);
                    answer_at_the_end(lines);
                    ends::return_at_the_end(lines);
                    give_the_defaults(header, lines);
                    let is_run = is_member(&header.name)
                        || declared::is_run_by_web_idl(&header.name)
                        || others.contains(&header.name) && !declared::is_asked_by_web_idl(&header.name);
                    if is_run && header.returns.is_none() {
                        // Its caller is an algorithm of Web IDL, which expects what a step that can throw gives.
                        header.returns = file::header("operation X(): normal(anything) | throw")?.returns;
                    }
                }
            }
            Ok(part)
        };
        parts.into_iter().map(part).collect()
    }
}

/// Where the Lean of a text goes, and what its types are called.
fn target(edition: &Edition) -> Target<'_> {
    Target { namespace: &edition.namespace, title: &edition.title }
}

/// The file with the operations that make the structs of a text.
const MAKERS: &str = "new-structs";

/// The operations that make the structs of a text (Infra §5.3): “a new request whose method is _x_” is a Record with what these words say, and with the
/// first values that the text's sentences give its other fields. One that an entry of the text defines itself, `a new request`, can call
/// `WithTheFirstValuesOfARequest`. An interface is no struct: its objects are made by Web IDL.
///
/// No text makes an agent, and several say what one has: a custom element reactions stack by HTML §4.13.6, live ranges by DOM §5.3. So what each says has the text's name behind it,
/// `a new similar-origin window agent of html`, and the host that makes an agent calls all of them.
fn makers(text: &str, sections: &[Section]) -> Result<Vec<Clause>> {
    let mut structs: BTreeMap<&str, (&str, Vec<String>)> = BTreeMap::new();
    let mut own: BTreeSet<&str> = BTreeSet::new();
    for entry in sections.iter().flat_map(|section| &section.entries) {
        if let [Item::Algorithm(header, _)] = entry.clause.items.as_slice() {
            own.insert(&header.name);
        }
        let Some((of, field, kind)) = fields::member_of(entry) else { continue };
        if of.starts_with(|c: char| c.is_ascii_uppercase()) && !of.contains(' ') {
            continue;
        }
        let (_, steps) = structs.entry(of).or_insert((&entry.clause.id, vec![]));
        if let Term::Node("tdefault", parts) = kind {
            let first = print::expr(&parts[1]);
            steps.push(format!("if given has no field [[{field}]] then set given.[[{field}]] = {first}"));
        }
    }
    let mut out = Vec::new();
    for (of, (id, steps)) in structs {
        let mut name = format!("a new {of}");
        if of == "agent" || of.ends_with(" agent") {
            name = format!("{name} of {text}");
        }
        if own.contains(name.as_str()) {
            name = format!("WithTheFirstValuesOfA{}", vocabulary::name_of(of));
        }
        let steps: String = steps.iter().map(|step| format!("    {step}\n")).collect();
        let text = format!("clause {id}\n\n  operation {name}(given)\n{steps}    return given\n");
        out.extend(file::parse(&text).with_context(|| format!("what makes a {of}: {text}"))?);
    }
    Ok(out)
}

/// A section as the generator takes it. The words are in the standard's own file, so there is no layout.
fn transcribed(section: Section) -> Transcribed {
    Transcribed {
        id: section.name,
        top: String::new(),
        clauses: section.entries.into_iter().map(|entry| entry.clause).collect(),
        layout: String::new(),
        words: Words::default(),
    }
}

/// Steps that are left out inside an algorithm become a call of an operation that nothing defines, so a
/// run that gets there stops as unsupported and says where (spec 004 FR17).
fn stop_where_left_out(lines: &mut [Line], algorithm: &str, path: &[usize], first: usize) {
    for (i, line) in lines.iter_mut().enumerate() {
        let here: Vec<usize> = path.iter().copied().chain([first + i]).collect();
        if line.step.is(UNTRANSCRIBED) {
            let place = here.iter().map(usize::to_string).collect::<Vec<_>>().join(".");
            let what = Term::word(format!("{}{algorithm} at {place}", names::LEFT_OUT_AT));
            let call = Term::node("call", vec![what, Term::List(vec![])]);
            line.step = Term::node("perform", vec![call]);
        }
        // Steps that a closure has from after its line keep their place in the text.
        let moved = match &line.step {
            Term::Node(before::FOLLOWING, parts) => before::place_of(parts),
            _ => None,
        };
        let (path, first) = moved.unwrap_or((here, 1));
        stop_where_left_out(&mut line.body, algorithm, &path, first);
    }
}

/// What a member's steps are called with first: “this”.
const THIS: &str = "thisObject";

/// “A new `Range` object” in the steps of a member, where the text says no realm, is one of this object's relevant realm: “web platform specifications
/// should use the relevant concept, applied to the object being operated on (usually the this value of the current method)” (HTML §8.1.3). A static
/// operation has no such object, and `NewObject` takes the current realm there, as every other algorithm does that says none.
fn with_the_realm_of_this(header: &Header, lines: &mut [Line]) {
    fn term(of: &mut Term) {
        if let Term::Node("call", parts) = of
            && let [name, Term::List(given)] = parts.as_mut_slice()
            && name.text() == "NewObject"
            && given.len() == 1
        {
            let this = Term::node("var", vec![Term::word(THIS)]);
            given.push(Term::node("field", vec![this, Term::word("Realm")]));
        }
        match of {
            Term::Node(_, parts) | Term::List(parts) => parts.iter_mut().for_each(term),
            Term::Word(_) | Term::Meta(_) => {}
        }
    }
    fn steps(lines: &mut [Line]) {
        for line in lines {
            term(&mut line.step);
            steps(&mut line.body);
        }
    }
    let first = header.params.first().and_then(|param| param.parts().get(1)).map(Term::text);
    if is_member(&header.name) && first == Some(THIS) {
        steps(lines);
    }
}

/// Take out what only tells something at the head of the steps under a line. It is no step of the text, whose own keep their numbers without it.
fn without_remarks(lines: &mut [Line]) {
    for line in lines {
        if opens(&line.step) && !line.step.is(SEVERAL) {
            let notes =
                line.body.iter().take_while(|line| line.step.is("note") && !says_nothing(&line.step)).count();
            line.body.drain(..notes);
        }
        without_remarks(&mut line.body);
    }
}

/// Whether an algorithm is the steps of a member of an interface: `get Node.firstChild`, `Node.appendChild`,
/// `new Event`.
fn is_member(name: &str) -> bool {
    name.contains('.') || name.starts_with("new ")
}

/// The steps that give an optional parameter its default value, in front of the standard's (Infra §3.4). They have the number 0.
fn give_the_defaults(header: &Header, lines: &mut Vec<Line>) {
    let steps: Vec<Line> = header
        .params
        .iter()
        .filter_map(|param| {
            let [_, alias, _, default] = param.parts() else { return None };
            let var = Term::node("var", vec![alias.clone()]);
            let given = Term::node("not", vec![Term::node("present", vec![var.clone()])]);
            Some(Line::of(Term::node("ifthen", vec![given, Term::node("set", vec![var, default.clone()])])))
        })
        .collect();
    if !steps.is_empty() {
        lines.push(Line { label: None, step: Term::node(BEFORE, vec![]), body: steps });
    }
}

/// The operation that runs requirements and says whether all of them are met.
const REQUIREMENTS: &str = "RequirementsAreMet";

/// “_x_ is valid if: • _y_ must be 1.” (WebGPU) says when the answer is no, and nowhere that it is yes: an algorithm whose steps return `false` and never
/// `true` has the answer `true` when it comes to its end. One that ends with its requirements has the answer of those. The step that is added is marked, so that
/// the Lean says that it is none of the text's (`lean::ADDED`), and the check of a text counts them.
fn answer_at_the_end(lines: &mut Vec<Line>) {
    let returns = |lines: &[Line], value: &str| {
        fn some(lines: &[Line], value: &str) -> bool {
            lines.iter().any(|line| {
                has_return(&line.step, value) || !aliases::has_closure(&line.step) && some(&line.body, value)
            })
        }
        fn has_return(step: &Term, value: &str) -> bool {
            match step {
                Term::Node("return", parts) => parts[0].is(value),
                Term::Node("closure", _) => false,
                _ => step.parts().iter().any(|part| has_return(part, value)),
            }
        }
        some(lines, value)
    };
    let Some(last) = lines.last_mut() else { return };
    if let Term::Node("perform", parts) = &last.step
        && let Term::Node("call", call) = &parts[0]
        && call[0].text() == REQUIREMENTS
    {
        last.step = Term::node("return", vec![parts[0].clone()]);
        return;
    }
    // A step that returns can have something under it: the notes of a table.
    let answers = match &last.step {
        Term::Node("goeson", parts) => parts[0].is("return"),
        step => step.is("return"),
    };
    if !answers && returns(lines, "false") && !returns(lines, "true") {
        lines.push(Line {
            label: None,
            step: Term::node("return", vec![Term::node("true", vec![]), Term::word("added")]),
            body: vec![],
        });
    }
}

/// How many algorithms of some parts have an answer at their end that their text does not say.
fn answers_added(parts: &[Transcribed]) -> usize {
    let ends = |item: &Item| {
        let Item::Algorithm(_, lines) = item else { return false };
        let mut lines = lines.clone();
        answer_at_the_end(&mut lines);
        lines.last().is_some_and(|line| matches!(&line.step, Term::Node("return", parts) if parts.len() == 2))
    };
    parts
        .iter()
        .flat_map(|part| &part.clauses)
        .flat_map(|clause| &clause.items)
        .filter(|item| ends(item))
        .count()
}

/// The intrinsic objects that the web standards' algorithms name, such as %JSON.parse%, which ECMA-262 names nowhere.
pub fn named_intrinsics(versions: &Versions) -> Result<BTreeSet<String>> {
    let mut out = BTreeSet::new();
    for web in Library::transcribed(Path::new("."), versions)?.webs {
        for item in
            web.sections()?.iter().flat_map(|section| &section.entries).flat_map(|entry| &entry.clause.items)
        {
            if let Item::Algorithm(_, lines) = item {
                realm::intrinsics_of_lines(lines, &mut out);
            }
        }
    }
    Ok(out)
}

/// Where the Lean of the web standards is, which nothing else writes.
pub const LEAN: &str = "lean/Web/Gen";

/// The Lean of the web standards' transcriptions, by its paths in `LEAN`. With `compare` the transcriptions are checked against their standards, too;
/// what is wrong is printed, and `ok` is not true then.
pub fn generate(versions: &Versions, compare: bool, ok: &mut bool) -> Result<generated::Files> {
    let root = Path::new(".");
    let library = Library::transcribed(root, versions)?;
    let mut all = generated::Files::new();
    let (mut programs, mut declaring) = (Vec::new(), Vec::new());
    let states = declared::first_states(&library)?;
    // Each text by itself, beside the others.
    let made = in_parallel(&library.webs, |web| {
        lean_of(&library, web, compare, states.get(&web.name).map_or(&[][..], Vec::as_slice))
            .with_context(|| format!("in {}", web.name))
    });
    for (web, made) in library.webs.iter().zip(made) {
        let (files, is_the_same) = made?;
        if !is_the_same {
            println!("{}: generating twice gives two results", web.name);
            *ok = false;
        }
        let edition = web.edition();
        if files.contains_key("Declared.lean") {
            declaring.push(edition.namespace.clone());
        }
        programs.push(edition.namespace);
        let inside =
            edition.lean.strip_prefix(LEAN).context("a standard is in the directory of the web's")?;
        all.extend(files.into_iter().map(|(path, text)| (format!("{}/{path}", inside.display()), text)));
    }
    let mut named = Vec::new();
    for web in &library.webs {
        for section in &web.sections()? {
            let place = format!("{}/{}.notation", web.data.display(), section.name);
            named.extend(names_in(&section.entries).map(|name| (name.to_string(), place.clone())));
        }
    }
    for said in defined_twice(named) {
        println!("{said}");
        *ok = false;
    }
    if compare {
        *ok &= check(&to_the_end(Library::read_with_the_language(root, versions)?), &[], Show::Wrong)?;
    }
    all.insert("Latest.lean".to_string(), latest(&programs, &declaring));
    Ok(all)
}

/// The operations that some entries define, without what one of them only declares.
fn names_in(entries: &[Entry]) -> impl Iterator<Item = &str> {
    entries.iter().flat_map(|entry| &entry.clause.items).filter_map(|item| match item {
        Item::Algorithm(header, _) => Some(header.name.as_str()),
        _ => None,
    })
}

/// What is wrong with the names of operations and the files that define them: the texts are one program where they run, which takes each name once. Within one text `program.rs` says it.
fn defined_twice(named: Vec<(String, String)>) -> Vec<String> {
    let mut first: BTreeMap<String, String> = BTreeMap::new();
    let mut out = Vec::new();
    for (name, place) in named {
        match first.get(&name) {
            Some(other) if *other != place => out.push(format!(
                "{name} is defined twice, in {other} and in {place}: all texts are one program, so the one that came later takes another name"
            )),
            _ => {
                first.insert(name, place);
            }
        }
    }
    out
}

/// The Lean of one of the texts, and whether it is the same when it is made twice, for whoever compares.
fn lean_of(
    library: &Library,
    web: &Web,
    compare: bool,
    states: &[declared::FirstState],
) -> Result<(generated::Files, bool)> {
    let mut files = web.lean()?;
    let is_the_same = !compare || web.lean()? == files;
    if let Some((file, grammar)) = web.grammar(&library.versions)? {
        files.insert(file, grammar);
    }
    if let Some(indexes) = web.indexes(&library.versions)? {
        files.insert("Indexes.lean".to_string(), indexes);
    }
    if web.name == suffixes::TEXT {
        let directory = library.versions.directory(suffixes::LIST)?;
        files.insert("Suffixes.lean".to_string(), suffixes::module(&directory, &web.edition().namespace)?);
    }
    if let Some(module) = declared::module(web, &web.edition().namespace, states)? {
        files.insert("Declared.lean".to_string(), module);
    }
    Ok((files, is_the_same))
}

/// The module that names the versions of the default set, so that no other does (spec 003 FR13): `declaring` are those that declare something in IDL.
fn latest(programs: &[String], declaring: &[String]) -> String {
    let imports = programs.iter().map(|namespace| format!("{namespace}.Program"));
    let imports = imports.chain(declaring.iter().map(|namespace| format!("{namespace}.Declared"))).collect();
    let mut definitions = Definitions::new();
    let of = |all: &[String], name: &str| {
        Code::List(all.iter().map(|namespace| code::atom(format!("{namespace}.{name}"))).collect())
    };
    let doc = "The web standards' programs, and that of our own algorithms.";
    code::define("programs", "List Program", doc, &of(programs, "program"), &mut definitions);
    let doc = "What each of them declares in IDL.";
    let kind = "List (List Web.Idl.Definition)";
    code::define("declared", kind, doc, &of(declaring, "Declared.declarations"), &mut definitions);
    let doc = "The algorithms that have the steps of a member and another name than the member's own.";
    let kind = "List (List (Name × Name))";
    code::define("otherNames", kind, doc, &of(declaring, "Declared.otherNames"), &mut definitions);
    let doc = "The algorithms that give the objects of an interface their first state, each with the slots that it sets.";
    let kind = "List (List (Name × Name × List Name))";
    code::define("firstStates", kind, doc, &of(declaring, "Declared.firstStates"), &mut definitions);
    let doc = "The web standards at the versions of the default set.".to_string();
    code::module(&Module { imports, doc, definitions, ..Module::default() }, "Web.Gen.Latest")
}

/// Which units of ECMA-262 define what the web standards call of it.
fn defined_in_the_language(inputs: &Versions, versions: &VersionSet) -> Result<Defined> {
    let edition = Edition::new(versions.version("ecma262")?, &versions.directory("ecma262")?);
    crate::clauses::defined(inputs, &edition)
}

/// The headers of ECMA-262's algorithms, which the web standards call by their names.
fn language_headers(versions: &VersionSet) -> Result<Vec<Header>> {
    let language = Edition::new(versions.version("ecma262")?, &versions.directory("ecma262")?);
    let parts = language.read()?;
    Ok(headers_in(&parts).cloned().collect())
}

/// The headers of the algorithms in some parts.
fn headers_in(parts: &[Transcribed]) -> impl Iterator<Item = &Header> {
    let items = parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items);
    items.filter_map(|item| match item {
        Item::Algorithm(header, _) => Some(header),
        _ => None,
    })
}

/// The fields that the web standards' algorithms use and that no definition of a text, no list of slots, no Record and no algorithm of ECMA-262
/// names, each with the algorithms that use it. One that is misspelled is among them.
fn unnamed(library: &Library) -> Result<()> {
    let language = library.versions.version("ecma262")?;
    let language = Edition::new(language, &library.versions.directory("ecma262")?);
    let (parts, words) = (language.read()?, vocabulary(library)?);
    let sections = library.webs.iter().map(Web::sections).collect::<Result<Vec<_>>>()?;
    let entries = sections.iter().flatten().flat_map(|section| &section.entries).map(|entry| &entry.clause);
    let clauses = parts.iter().flat_map(|part| &part.clauses).chain(entries);
    let items: Vec<&Item> = clauses.flat_map(|clause| &clause.items).collect();
    let book = language.phrasebook()?;
    let books = library.webs.iter().map(|web| &web.book).chain([&book]);
    let slots = books.flat_map(|book| book.slots.iter().chain(&book.forms)).flat_map(|(_, names)| names);
    let known = words.fields().chain(slots.map(|name| name.trim_end_matches('?'))).collect();
    let found = crate::members::unnamed(&items, known);
    for (field, users) in &found {
        println!("[[{field}]]: {}", users.iter().copied().collect::<Vec<_>>().join(", "));
    }
    println!("{} fields are used and not named", found.len());
    Ok(())
}

/// `web loose [<text> …]`: a line for each operation of the texts that no steps call and of which nobody says who has to (`names::Uncalled`),
/// `html#concept-canvas-alpha AsThePixelOfTheContext`: the unit that defines it with its text, or `html#helper:…`, and its name.
fn loose(library: &Library, wanted: &[&str]) -> Result<()> {
    let all = names::Names::of(library, Path::new("."))?.uncalled(library)?;
    for web in library.wanted(wanted)? {
        let is_said = |name: &str| web.book.callers.iter().any(|(operation, _)| operation == name);
        for one in all[web.name.as_str()].iter().filter(|one| one.is_loose && !is_said(&one.name)) {
            println!("{}#{} {}", web.name, one.unit, one.name);
        }
    }
    Ok(())
}

/// `web missing [<text> …]`: the operations that the algorithms of the texts call and nothing defines, each with those that call it. A run that
/// needs one stops as unsupported, with its name.
fn missing(library: &Library, wanted: &[&str]) -> Result<()> {
    let names = names::Names::of(library, Path::new("."))?;
    let mut all = BTreeSet::new();
    for web in library.wanted(wanted)? {
        for (operation, callers) in names.missing(&web.name) {
            println!("{}: {operation}: {}", web.name, callers.into_iter().collect::<Vec<_>>().join(", "));
            all.insert(operation);
        }
    }
    println!("{} operations are called and not defined", all.len());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 020 FR1, spec 006 FR15: one call is for many names, of several texts too: each is shown, one that nobody has is said, and whoever asks for one hears how many are asked
    /// for at once.
    #[test]
    fn one_call_is_for_many_names() {
        let page = |id: &str| {
            let page = format!(
                "<p>To <dfn id={id}>do</dfn> it with a <var>node</var>:<ol><li><p>Return <var>node</var>.</ol>"
            );
            Standard::parse(&page).unwrap()
        };
        let (one, two) = (page("one"), page("two"));
        let (shown, are_all_there) = said_for(&[&one, &two], &["two", "none", "one"]);
        let places = ["two: ", "none: none of these texts", "one: "].map(|what| shown.find(what));
        assert!(places.iter().all(Option::is_some) && places.is_sorted() && !are_all_there, "{shown}");
        assert_eq!(shown.matches("Return _node_.").count(), 2, "{shown}");
        assert!(said_for(&[&one, &two], &["one", "two"]).1);
        for (command, names, how) in [
            ("text", &["dom", "one"][..], "`web text dom <id> <id> …`"),
            ("units", &["dom"], "`web listing dom <text> …`"),
            ("check", &["dom"], "`web check dom <text> …`"),
            ("agree", &["net", "dom", "one"], "`web agree net dom <unit> <unit> …`"),
        ] {
            let said = in_one_call(command, names).unwrap();
            assert!(said.contains(how) && said.contains("`web shell`"), "{said}");
        }
        for (command, names) in
            [("text", &["dom", "one", "two"][..]), ("listing", &["dom", "url"]), ("lists", &[])]
        {
            assert_eq!(in_one_call(command, names), None, "{command}");
        }
    }

    /// spec 020 FR1: whoever compares a text with its standard sees on the last line how much is to be repaired: most of what stands above it only says how much there is.
    #[test]
    fn what_is_to_be_repaired_is_counted() {
        let last = |wrong: usize| to_repair(wrong).unwrap_or_default();
        assert_eq!(
            [0, 1, 12].map(last),
            ["", "1 thing to repair, in the lines above", "12 things to repair, in the lines above"]
        );
    }

    /// spec 020 FR1, spec 010 FR3: what a step calls with `!` or `?` gives a Completion Record, wherever the step stands, and what it calls without one of these need not.
    #[test]
    fn what_is_called_with_a_mark_gives_a_completion_record() {
        let page = Standard::parse(
            "<p>To <dfn id=a>do it</dfn> with <var>x</var>:<ol><li>If ! <a href=#locked>IsLocked</a>(<var>x</var>) is true, then:<ol><li>Perform ? <a href=#close>Close</a>(<var>x</var>).</ol>\
             <li>Return <a href=#size>Size</a>(<var>x</var>).</ol>",
        );
        let page = page.expect("the page reads");
        let mut called = BTreeSet::new();
        called_with_a_mark("a", &page.lists()[0].algorithm.steps, &mut called);
        assert_eq!(called.into_iter().collect::<Vec<_>>(), ["a#close", "a#locked"]);
    }

    const PAGE: &str = "<p>To <dfn id=append>append</dfn> a <var>node</var> to a <var>parent</var>:\
        <ol><li><p>If <var>node</var> is null, then return.<li><p>Append <var>node</var> to <var>parent</var>.\
        <li><p>Record it for <var>node</var>.</ol>\
        <p>The <dfn id=root>root</dfn> of a node is the node itself. It is one.";

    const BOOK: &str = "[atom]\n@var($x)\n  _$x_\n[test]\n$x is null\n  $x is null\n[step]\nreturn ~unused~\n  return\n\
        #append($x, $y)\n  append $x to $y\n[line]\nif $c then $s\n  If $c, then $s.\n$s\n  $s:Step.\n@note($t)\n  $t:rest {unread}\n";

    fn check(book: &Phrasebook, page: Option<&Standard>, entry: &Entry) -> Result<Found> {
        let vocabulary = Vocabulary::default();
        check_entry(Language { book, vocabulary: &vocabulary, standard: "a", own: None }, page, entry)
    }

    fn found(entries: &str) -> Found {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let page = Standard::parse(PAGE).expect("the page reads");
        let entries = parse(entries).expect("the entries read");
        check(&book, Some(&page), &entries[0]).expect("the entry is compared")
    }

    const APPEND: &str = "clause append: To append a _node_ to a _parent_:\n\n  operation Append(node, parent)\n\
        \x20   if node is null then return ~unused~\n    #append(node, parent)\n    untranscribed\n";

    /// spec 020 FR1: what a step says in several sentences, the last of which opens the steps under it, has them there; and what only tells
    /// something behind a line that opens steps is the first of them.
    #[test]
    fn steps_under_several_sentences() {
        let page = Standard::parse(
            "<p>To <dfn id=a>do it</dfn> with <var>x</var>:<ol><li>If <var>x</var> is null, then return. Otherwise:<ol><li>Return.</ol>\
             <li>If <var>x</var> is null, do this. This is slow.<ol><li>Return.</ol></ol>",
        );
        let page = page.expect("the page reads");
        let book =
            format!("{BOOK}else\n  Otherwise:\nif $c then\n  If $c, do this.\n[notes]\nThis is slow.\n");
        let book = Phrasebook::parse(&book).expect("the phrasebook reads");
        let vocabulary = Vocabulary::default();
        let language = Language { book: &book, vocabulary: &vocabulary, standard: "a", own: None };
        let mut left = 0;
        let steps = &page.lists()[0].algorithm.steps;
        let lines = read_steps(language, steps, &mut left);
        assert_eq!(left, 0);
        assert!(lines[0].step.is(SEVERAL) && lines[0].body.len() == 2, "{lines:?}");
        assert_eq!(lines[0].body[1].body.len(), 1, "the step under it is the last sentence's");
        assert!(
            lines[1].step.is("if") && lines[1].body.len() == 2 && lines[1].body[0].step.is("note"),
            "{lines:?}"
        );
        let mut found = Found::default();
        compare(language, &lines, steps, "", &mut found);
        assert_eq!(found.wrong, Vec::<String>::new());
        // One that is not there, or somewhere else, is found.
        let mut lines = lines;
        lines[0].body[1].body.clear();
        let mut found = Found::default();
        compare(language, &lines, steps, "", &mut found);
        assert_eq!(found.wrong.len(), 1, "{:?}", found.wrong);
    }

    /// spec 020 FR1: a String that a text gives a meaning to, `"⟦unsafe-none⟧"` (HTML §7.1.4), is that String where it is linked. The name of an exception stands
    /// in the same marks in Web IDL's table, and “an ⟦`AbortError`⟧” is an exception that a step makes.
    #[test]
    fn a_defined_string_is_a_string_and_an_error_is_none() {
        let page = Standard::parse(
            "<h2 id=a>A</h2><dl><dt>\"<dfn id=none><code>unsafe-none</code></dfn>\"<dd><p>This is the default.</dl>\
             <table><tr><td>\"<dfn id=aborterror><code>AbortError</code></dfn>\"<td>The operation was aborted.</table>",
        )
        .expect("a page");
        let mut words = Vocabulary::default();
        words.add("a", &page.definitions());
        let value = |id: &str| match words.meaning(id) {
            Some(Meaning::Value(value)) => print::expr(value),
            other => format!("{}", other.is_some()),
        };
        assert_eq!(value("a#none"), "\"unsafe-none\"");
        assert_ne!(value("a#aborterror"), "\"AbortError\"");
    }

    /// spec 020 FR1: “Do it. If _x_ is null: ↪” opens the cases under it with its last sentence, and does the first one before; a sentence that only
    /// opens cases is read with them. One that somebody has read as a whole is that, and not its cases.
    #[test]
    fn cases_can_stand_under_the_last_of_several_sentences() {
        let book = Phrasebook::parse(&BOOK.replace("[line]\n", "[line]\nif $c then\n  If $c:\n"))
            .expect("the phrasebook reads");
        let whole =
            BOOK.replace("[line]\n", "[line]\nset it = closure()\n  The steps for _x_ are as follows: ↪\n");
        let whole = Phrasebook::parse(&whole).expect("the phrasebook reads");
        let vocabulary = Vocabulary::default();
        let of = |book: &Phrasebook, words: &str| {
            let language = Language { book, vocabulary: &vocabulary, standard: "a", own: None };
            let step = Step { label: None, text: words.into(), body: vec![] };
            read_step(language, &step).map(|line| {
                (
                    print::step(&line.step),
                    line.body.iter().map(|one| print::step(&one.step)).collect::<Vec<_>>(),
                )
            })
        };
        let text = |words: &str| words.to_string();
        assert_eq!(
            of(&book, "Append _y_ to _z_. If _x_ is null: ↪"),
            Some((text("in one step"), vec![text("#append(y, z)"), text("if x is null then")]))
        );
        assert_eq!(of(&book, "Switch on _x_: ↪"), Some((text("in parts"), vec![])));
        assert_eq!(of(&book, "The steps for _x_ are as follows: ↪"), None);
        assert_eq!(
            of(&whole, "The steps for _x_ are as follows: ↪"),
            Some((text("set it = closure()"), vec![]))
        );
    }

    /// spec 020 FR1, spec 004 FR25, spec 002 FR13: a sentence only explains something when the phrasebook lists it word for word. Any other has to
    /// be read, however it begins, and takes the whole step with it when it is not.
    #[test]
    fn a_remark_is_one_that_is_listed() {
        let page = Standard::parse(
            "<p>To <dfn id=a>do it</dfn> with <var>x</var>:<ol><li>If <var>x</var> is null, then return.<li>Return. (See below.) \
             Return.<li>Return. This function executes it.<li>Return. (This MAY differ.)<li>Return. This is slow.</ol>",
        );
        let page = page.expect("the page reads");
        let steps = &page.lists()[0].algorithm.steps;
        let read = |notes: &str| {
            let book = Phrasebook::parse(&format!("{BOOK}[notes]\n{notes}")).expect("the phrasebook reads");
            let vocabulary = Vocabulary::default();
            let language = Language { book: &book, vocabulary: &vocabulary, standard: "a", own: None };
            let lines = read_steps(language, steps, &mut 0);
            lines.iter().map(|line| line.step.is(SEVERAL)).collect::<Vec<_>>()
        };
        assert_eq!(read(""), [false; 5]);
        assert_eq!(read("This is slow.\n"), [false, false, false, false, true]);
        assert_eq!(read("(See below.)\nThis is slow.\n"), [false, true, false, false, true]);
        // It can be a whole step, which a run goes past, and the round trip has it in the dictionary.
        let page = "<p>To <dfn id=a>do it</dfn> with <var>x</var>:<ol><li>If <var>x</var> is null, then return.<li>This is slow.<li>Return.</ol>";
        let page = Standard::parse(page).expect("the page reads");
        let steps = &page.lists()[0].algorithm.steps;
        for (notes, expected) in [("", UNTRANSCRIBED), ("[notes]\nThis is slow.\n", "note")] {
            let book = Phrasebook::parse(&format!("{BOOK}{notes}")).expect("the phrasebook reads");
            let vocabulary = Vocabulary::default();
            let language = Language { book: &book, vocabulary: &vocabulary, standard: "a", own: None };
            let lines = read_steps(language, steps, &mut 0);
            assert!(lines[1].step.is(expected), "{lines:?}");
            let mut found = Found::default();
            compare(language, &lines, steps, "", &mut found);
            assert_eq!((found.wrong.len(), found.left_out.len()), (0, usize::from(notes.is_empty())));
        }
        // One that asks for something is no remark, and a list has each once.
        for notes in ["(This MAY differ.)\n", "This must be so.\n", "This is slow.\nThis is slow.\n"] {
            assert!(Phrasebook::parse(&format!("[notes]\n{notes}")).is_err(), "{notes}");
        }
    }

    /// spec 004 FR25, spec 020 FR1: a list that a phrasebook says has no steps is no algorithm, and its items count as sentences do, with the paragraph
    /// that introduces it.
    #[test]
    fn a_list_without_steps_is_said_to_be_one() {
        let page = "<h2 id=s>Modes</h2><ol><li>Return an element. An encoder must do so.<li>Append it, or be detached.</ol>\
            <p>Two more must be there:<ol><li>Return one.</ol><h2 id=t>Hats</h2><p>Two more must be there:<ol><li>Return two.</ol>";
        let mut web = Web {
            name: "a".to_string(),
            version: "1".to_string(),
            title: String::new(),
            data: PathBuf::new(),
            book: Phrasebook::parse("[definitions]\ns: no steps\ns/2: no steps\nt: no steps\n")
                .expect("it reads"),
            standard: Some(Standard::parse(page).expect("the page reads")),
        };
        let listed = web.standard().expect("there").lists()[0].clone();
        assert!(web.has_no_steps(&listed));
        let page = web.standard().expect("there");
        let units = outside::items_without_steps(&web, page);
        let items: Vec<(&str, &str)> =
            units.iter().map(|(unit, _)| (unit.unit.as_str(), unit.kind)).collect();
        assert_eq!(
            items,
            [
                ("s/item-1", "requirement"),
                ("s/item-2", "prose"),
                ("s/2/intro", "requirement"),
                ("s/2/item-1", "prose"),
                ("t/intro", "requirement"),
                ("t/item-1", "prose")
            ]
        );
        web.book = Phrasebook::default();
        assert!(!web.has_no_steps(&listed));
        assert!(outside::items_without_steps(&web, web.standard().expect("there")).is_empty());
    }

    /// spec 020 FR1: a helper is for a definition that there is, with words of ours, and it says nothing of what the definition is.
    #[test]
    fn a_helper_is_beside_a_definition() {
        let helper = "helper root: what “the root's first item” is\n\n  operation FirstOf(node)\n    return RootOf(node)[0]\n";
        assert_eq!(found(helper).wrong, Vec::<String>::new());
        // As a quotation of the text these words are wrong.
        assert_eq!(found(&helper.replace("helper", "prose")).wrong.len(), 1);
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let page = Standard::parse(PAGE).expect("the page reads");
        let entries = parse(&helper.replace("root:", "roots:")).expect("it reads");
        assert!(check(&book, Some(&page), &entries[0]).is_err(), "no definition has this id");
        // One that never looks at an argument says so, like every other entry.
        assert!(!found(&helper.replace("RootOf(node)[0]", "« »")).wrong.is_empty());
    }

    /// spec 020 FR1: a transcription reads back as it is written, with the source of each algorithm.
    #[test]
    fn a_transcription_reads_back() {
        let text = format!(
            "{APPEND}\nprose root: The root of a node is the node itself.\n\n  operation Root(node)\n    return node\n\n\
             own do-nothing: no standard has it.\n\n  operation DoNothing()\n    return ~unused~\n"
        );
        let entries = parse(&text).expect("the entries read");
        let sources: Vec<Source> = entries.iter().map(|entry| entry.source).collect();
        assert_eq!(sources, [Source::Clause, Source::Prose, Source::Own]);
        assert_eq!(show(&entries), text);
        assert_eq!(show(&parse(&format!("# A comment.\n\n{text}")).expect("it reads")), text);
        assert!(parse("other id: words\n\n  operation A()\n    return 1\n").is_err());
    }

    /// spec 020 FR1, spec 010 FR3: a transcription is compared with its standard word by word: another step, a missing
    /// step, one too many, another introduction and a wrong quotation are found.
    #[test]
    fn a_transcription_is_its_standard() {
        let right = found(APPEND);
        assert!(right.wrong.is_empty(), "{:?}", right.wrong);
        assert_eq!((right.compared, right.left_out.len()), (2, 1));
        for (from, to, message) in [
            ("#append(node, parent)", "#append(parent, node)", "step 2 says something else"),
            ("    untranscribed\n", "", "step 3 is missing"),
            (
                "    untranscribed",
                "    #append(node, parent)\n    untranscribed",
                "step 3 says something else",
            ),
            ("To append a _node_", "To add a _node_", "introduces it with other words"),
        ] {
            let wrong = found(&APPEND.replacen(from, to, 1)).wrong.join("\n");
            assert!(wrong.contains(message), "{to}: {wrong}");
        }
        let root =
            "prose root: The root of a node is the node itself.\n\n  operation Root(node)\n    return node\n";
        assert!(found(root).wrong.is_empty());
        assert_eq!(found(&root.replace("itself", "above it")).wrong.len(), 1);
    }

    /// spec 020 FR1: what no step may do is refused: go past a step with a note, answer the same whatever is asked, leave an
    /// argument out without a word, name a cause that no standard has, and call a standard's words our own.
    #[test]
    fn nothing_is_skipped_without_a_word() {
        let wrong = |entries: &str| found(entries).wrong.join("\n");
        let noted = APPEND.replace("    untranscribed\n", "    note \"Record it for _node_.\"\n");
        assert!(wrong(&noted).contains("step 3 is only a note"), "{}", wrong(&noted));
        let root = |params: &str, steps: &str| {
            format!(
                "prose root: The root of a node is the node itself.\n\n  operation Root({params})\n{steps}"
            )
        };
        for constant in ["true", "null", "~unused~", "« »", "\"\"", "0", "« 1, « \"a\" » »"] {
            let entry = root("node", &format!("    return {constant}\n"));
            assert!(wrong(&entry).contains("answers the same"), "{constant}: {}", wrong(&entry));
        }
        // Asking something without an effect on the answer is no better.
        for steps in [
            "    if node is null then return node\n    return node\n",
            "    if node is null then return node else return node\n",
            "    if node is null then\n      return node\n    else\n      return node\n",
        ] {
            let entry = root("node", steps);
            assert!(wrong(&entry).contains("the same either way"), "{steps}: {}", wrong(&entry));
        }
        assert_eq!(wrong(&root("node", "    if node is null then return ~none~\n    return node\n")), "");
        assert_eq!(wrong(&root("node", "    untranscribed\n")), "");
        // What a host defines can have one answer by default, and only where the words say so.
        let of_host = |words: &str| {
            format!(
                "helper root: {words}\n\n  host operation CanBeRoot(): normal | throw\n    return ~unused~\n"
            )
        };
        assert_eq!(wrong(&of_host("whether a host allows a root; by default it does")), "");
        assert!(wrong(&of_host("whether a host allows a root")).contains("answers the same"));
        // A method can have one answer for all Records of its kind, and its steps have the alias of the Record.
        let method =
            "helper root: a tree has a root\n\n  method HasRoot() for Tree Record as tree\n    return true\n";
        assert_eq!(wrong(method), "");
        let mut lines =
            parse(&method.replace("return true", "return tree")).expect("it reads").remove(0).clause.items;
        let [Item::Algorithm(header, steps)] = lines.as_mut_slice() else { panic!("a method") };
        assert!(aliases::resolve(&header.params, &mut steps.clone()).is_err(), "nothing defines _tree_");
        aliases::resolve(&header.given(), steps).expect("the Record is given");
        // The words can say that it has only one answer.
        let nothing = "prose root: The root of a node must do nothing.\n\n  operation Root(node)\n    note \"nothing\"\n";
        assert!(!wrong(nothing).contains("answers the same"), "{}", wrong(nothing));
        let without_effect = nothing.replace("must do nothing", "is now defined to have no effect");
        assert!(!wrong(&without_effect).contains("answers the same"), "{}", wrong(&without_effect));
        assert!(wrong(&nothing.replace("must do nothing", "is one")).contains("answers the same"));
        assert_eq!(wrong(&root("", "    return Record { [[parent]]: null }\n")), "");
        assert!(
            wrong(&root("node", "    return Record { [[parent]]: null }\n")).contains("never looks at node")
        );
        assert_eq!(wrong(&root("node", "    return node\n")), "");
        let another = root("node, tree", "    return node\n");
        assert!(wrong(&another).contains("never looks at tree"), "{}", wrong(&another));
        let said =
            |names: &str| another.replacen("\n\n", &format!("\n  ignores {names}: there is one\n\n"), 1);
        assert_eq!(wrong(&said("tree")), "");
        assert!(wrong(&said("node")).contains("ignores node"));
        assert_eq!(show(&parse(&said("tree")).expect("it reads")), said("tree"));
        assert!(parse(&said("tree").replace("there is one", " ")).is_err(), "it says no reason");
        let ours = |words: &str| {
            let entries =
                parse(&format!("own a: {words}\n\n  operation A(x)\n    return x\n")).expect("it reads");
            check(&Phrasebook::parse(BOOK).expect("it reads"), None, &entries[0]).expect("compared").wrong
        };
        assert!(ours("what the scenario says.").is_empty());
        assert_eq!(ours("“the root” of a node.").len(), 1);
        assert_eq!(ours("see HTML §8.1.").len(), 1);
    }

    /// spec 020 FR1: only what a standard leaves to the user agent can have an answer that we choose, and the entry says what is
    /// chosen. The words have to leave something open.
    #[test]
    fn what_is_open_is_chosen() {
        let page =
            Standard::parse("<p>A <dfn id=a>user agent</dfn> may stop. <p>The <dfn id=b>b</dfn> is one.")
                .expect("the page reads");
        let book = Phrasebook::parse(BOOK).expect("it reads");
        let wrong = |entry: &str| {
            let entries = parse(entry).expect("it reads");
            assert_eq!(show(&entries), entry, "it reads back");
            check(&book, Some(&page), &entries[0]).expect("compared").wrong.join("\n")
        };
        let open = "open a: A user agent may stop.\n  chosen: it never stops\n\n  operation Stops()\n    return false\n";
        assert_eq!(wrong(open), "");
        assert!(wrong(&open.replace("  chosen: it never stops\n", "")).contains("always with what is"));
        let closed = open.replace("open a: A user agent may stop.", "open b: The b is one.");
        assert!(wrong(&closed).contains("leave nothing to the user agent"));
        let said = "prose b: The b is one.\n  chosen: it is\n\n  operation B(x)\n    return x\n";
        assert!(wrong(said).contains("only what a standard leaves open"));
        // The note right behind a definition can leave something open too, but not one further on, and no `prose` is taken from it.
        let page = Standard::parse(
            "<p>The <dfn id=b>b</dfn> is one.<p class=note>It may be two.<p>More.<p class=note>It may be three.",
        )
        .expect("the page reads");
        let wrong = |entry: &str| {
            let entries = parse(entry).expect("it reads");
            check(&book, Some(&page), &entries[0]).expect("compared").wrong.join("\n")
        };
        let two = "open b: It may be two.\n  chosen: it is one\n\n  operation IsTwo()\n    return false\n";
        assert_eq!(wrong(two), "");
        assert!(wrong(&two.replace("two", "three")).contains("the standard says something else"));
        let prose = "prose b: It may be two.\n\n  operation B(x)\n    return x\n";
        assert!(wrong(prose).contains("the standard says something else"));
    }

    /// spec 020 FR1, spec 004 FR17: every reading is listed, and every step that is left out with its place.
    #[test]
    fn readings_and_missing_steps_are_listed() {
        let text = format!(
            "{APPEND}\nprose root: The root of a node is the node itself.\n\n  operation Root(node)\n    if node is null then\n      \
             untranscribed\n    return node\n"
        );
        let book = Phrasebook::parse(BOOK).expect("it reads");
        let page = Standard::parse(PAGE).expect("it reads");
        let mut lists = Lists::default();
        for entry in &parse(&text).expect("they read") {
            lists.add(entry, &check(&book, Some(&page), entry).expect("compared"));
        }
        assert_eq!(lists.steps, "Append: 3\nRoot: 1.1\n");
        // An alias that a text begins with “Set” is one that somebody has to look at.
        let set = "own a: b\n\n  operation Last(xs)\n    set n = 0\n    return xs[n]\n";
        let mut begun = Lists::default();
        parse(set).expect("it reads").iter().for_each(|entry| begun.add(entry, &Found::default()));
        assert!(begun.file(Path::new("a")).1.ends_with("\n[begun with set]\nLast: n\n"));
        let lists = Lists { words: "s: Mind this.\n".to_string(), ..lists };
        let (_, text) = lists.file(Path::new("a"));
        assert!(text.ends_with("\n[steps]\nAppend: 3\nRoot: 1.1\n\n[words]\ns: Mind this.\n"), "{text}");
    }

    /// spec 010 FR7, spec 020 FR1: every correction of a web standard has its page and its entry, and is about steps that the
    /// transcriptions have.
    #[test]
    fn corrections_of_the_web_standards_have_a_page_and_fit() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let versions = Versions::load(&root).expect("the versions read");
        let library = Library::transcribed(&root, &versions).expect("the transcriptions read");
        let differences = std::fs::read_to_string(root.join("DIFFERENCES.md")).expect("the page reads");
        for web in &library.webs {
            let corrections = web.corrections().expect("they read");
            let of_the_idl = declared::pages_of_corrected_idl(web).expect("they read");
            for name in corrections.iter().map(|correction| &correction.name).chain(&of_the_idl) {
                let page = format!("docs/spec-issues/{name}.md");
                assert!(root.join(&page).is_file(), "no page {page}");
                assert!(differences.contains(&page), "no entry in DIFFERENCES.md for {page}");
            }
            let parts = web.sections().expect("they read").into_iter().map(transcribed).collect();
            corrections::apply(parts, &corrections).expect("they fit");
        }
    }

    /// spec 004 FR25, spec 003 FR7: this program can count an older commit, which pins no IDL beside the texts; who pins it has to have it.
    #[test]
    fn an_older_checkout_has_the_idl_of_its_texts_only() {
        let extracts_of = |name: &str| {
            let pins = format!(
                "[{name}]\ntitle = \"T\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"it is a test\" }}\n[{name}.versions.1]\n\
                 files = {{ \"a.idl\" = \"https://example.com/a.idl\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            );
            let set = format!("latest = {{ {name} = \"1\" }}\n");
            let versions = Versions::parse(Path::new("/checkout"), &pins, &set).unwrap();
            extracts(&versions.set(versions::DEFAULT_SET).unwrap()).map_err(|why| why.to_string())
        };
        assert_eq!(extracts_of("another"), Ok(None));
        let missing = extracts_of("wpt-interfaces").unwrap_err();
        assert!(missing.contains("cargo xtask fetch wpt-interfaces"), "{missing}");
    }

    /// spec 020 FR1, spec 010 FR3: a default that a standard's introduction gives a parameter is in the header, the same one, and a
    /// header has no other. In the generated Lean a step in front gives it, with the number 0, and the others keep theirs.
    #[test]
    fn defaults_are_the_standards() {
        let page = Standard::parse(
            "<p>To <dfn id=a>do</dfn> given a node <var>x</var>, an optional boolean <var>flag</var> (default false), and an \
             optional string-or-null <var>name</var> (default null):<ol><li>Return <var>flag</var>.<li>Return <var>name</var>.</ol>",
        )
        .expect("the page reads");
        let book = format!(
            "{BOOK}\n[atom]\nfalse\n  false\nnull\n  null\n\n[step]\nreturn $e\n  return $e\n\n[line]\n$s\n  $s:Step.\n"
        );
        let book = Phrasebook::parse(&book).expect("it reads");
        let words = "To do given a node _x_, an optional boolean _flag_ (default false), and an optional string-or-null _name_ \
                     (default null):";
        let of = |params: &str| {
            let text =
                format!("clause a: {words}\n\n  operation Do({params})\n    return flag\n    return name\n");
            let mut entries = parse(&text).expect("it reads");
            assert_eq!(show(&entries), text, "it reads back");
            let wrong = check(&book, Some(&page), &entries[0]).expect("compared").wrong.join("\n");
            let Item::Algorithm(header, lines) = &mut entries[0].clause.items[0] else {
                panic!("an algorithm")
            };
            give_the_defaults(header, lines);
            (wrong, lines.clone())
        };
        let (wrong, lines) = of("x, optional flag = false, optional name = null");
        assert_eq!(wrong, "");
        for other in
            ["x, optional flag, optional name = null", "x, optional flag = true, optional name = null"]
        {
            assert!(of(other).0.contains("the standard gives the defaults"), "{other}: {}", of(other).0);
        }
        assert!(crate::file::header("operation Do(x = 1)").is_err(), "it is always given");
        let alternatives = crate::alternatives::Alternatives::new([]).expect("there are none");
        let (shorthands, errors) = Default::default();
        let writer = crate::lean::Writer {
            shorthands,
            alternatives,
            errors,
            types: &[],
            on_symbols: BTreeSet::new(),
            web: true,
            within: Default::default(),
            scopes: Default::default(),
        };
        let Code::List(steps) = writer.lines(&lines, &[]).expect("they are steps") else { panic!("a list") };
        let numbers: Vec<String> = steps
            .iter()
            .map(|step| match step {
                Code::Apply(_, args) => args[0].flat(false),
                other => panic!("a step has a number: {other:?}"),
            })
            .collect();
        assert_eq!(numbers, ["0x00", "0x00", "0x01", "0x02"]);
    }

    /// spec 010 FR1, spec 020 FR1: a quotation mark and a backslash in a String of a web text, which the notation writes with a backslash in front, are in the Lean what the text has. ECMA-262 writes its escape
    /// sequences out, and there the backslash is meant.
    #[test]
    fn a_quotation_mark_in_a_string_is_one() {
        let alternatives = crate::alternatives::Alternatives::new([]).expect("there are none");
        let (shorthands, errors) = Default::default();
        let mut writer = crate::lean::Writer {
            shorthands,
            alternatives,
            errors,
            types: &[],
            on_symbols: BTreeSet::new(),
            web: true,
            within: Default::default(),
            scopes: Default::default(),
        };
        let written = |writer: &crate::lean::Writer, text: &str| {
            writer.expr(&Term::node("string", vec![Term::word(text)])).expect("a value").flat(false)
        };
        assert_eq!(written(&writer, r#"realm=\""#), r#".lit (.string u%"realm=\"")"#);
        assert_eq!(written(&writer, r#"\"\\\""#), r#".lit (.string u%"\"\\\"")"#);
        assert_eq!(written(&writer, r"\|a\n"), r#".lit (.string u%"\\|a\\n")"#);
        writer.web = false;
        assert_eq!(written(&writer, r#"\""#), r#".lit (.string u%"\\\"")"#);
    }

    /// spec 020 FR1, spec 002 FR7: the words of one link of a default stay together (DOM §4.4, clone a node: “with default _node_'s node document”), though the shorter value could be read, too.
    #[test]
    fn a_default_ends_where_no_link_does() {
        let book = format!("{BOOK}\n[single]\n$x.[[box]]\n  $x's box\n$x.[[box lid]]\n  $x's box lid\n");
        let book = Phrasebook::parse(&book).expect("it reads");
        let vocabulary = Vocabulary::default();
        let of = |lid: &str| {
            let page = format!(
                "<p>To <dfn id=a>do</dfn> it given <var>x</var> and an optional <var>y</var> with default <var>x</var>'s {lid}:<ol><li>Return.</ol>"
            );
            let page = Standard::parse(&page).expect("the page reads");
            let language = Language { book: &book, vocabulary: &vocabulary, standard: "a", own: None };
            defaults_said(language, &page.algorithm("a").expect("it is there").intro).expect("it is read")
        };
        assert_eq!(of("<a href=#box-lid>box lid</a>"), [("y".to_string(), "x.[[box lid]]".to_string())]);
        assert_eq!(of("<a href=#box>box</a> lid"), [("y".to_string(), "x.[[box]]".to_string())]);
    }

    /// spec 014 FR1: ECMA-262 leaves an answer to the host, so a definition of its own can have the same one always.
    #[test]
    fn a_host_can_always_answer_the_same() {
        let text = "own a: b\n\n  definition HostRequiresGlobalObject(realm)\n    return true\n";
        let entries = parse(text).expect("it reads");
        let book = Phrasebook::parse(BOOK).expect("it reads");
        assert!(check(&book, None, &entries[0]).expect("compared").wrong.is_empty());
    }

    /// spec 020 FR1: an operation of our own can give one and the same string where its words say that it is that one (URL Pattern §2.1: “The full wildcard regexp value is the string *".*"*”), and
    /// where they don't, it asks for nothing of what it was asked.
    #[test]
    fn words_can_say_which_string_it_is() {
        let wrong = |words: &str| {
            let page = Standard::parse(&format!("<p>The <dfn id=a>wildcard</dfn> is {words}."))
                .expect("the page reads");
            let said = page.paragraph("a").expect("it is there");
            let text = format!("prose a: {said}\n\n  operation TheWildcard()\n    return \".*\"\n");
            let entries = parse(&text).expect("it reads");
            let book = Phrasebook::parse(BOOK).expect("it reads");
            check(&book, Some(&page), &entries[0]).expect("compared").wrong
        };
        assert!(
            wrong("the string \"<code>.*</code>\"").is_empty(),
            "{:?}",
            wrong("the string \"<code>.*</code>\"")
        );
        assert!(!wrong("some string").is_empty());
    }

    /// spec 004 FR17, spec 020 FR1: steps that are left out are counted, and a run that gets there stops with their place.
    #[test]
    fn steps_that_are_left_out_stop_a_run() {
        let text = APPEND.replace("    #append(node, parent)\n", "    untranscribed\n");
        let left = found(&text);
        assert!(left.wrong.is_empty() && left.left_out.len() == 2, "{:?}", left.wrong);
        let mut entries = parse(&text).expect("the entries read");
        let Item::Algorithm(header, lines) = &mut entries[0].clause.items[0] else { panic!("an algorithm") };
        stop_where_left_out(lines, &header.name, &[], 1);
        assert_eq!(print::step(&lines[1].step), "perform the steps of Append at 2()");
    }

    /// spec 020 FR1: “a new row whose name is _x_” has what these words say, and the first values that the text's sentences give its other fields, each made anew;
    /// where the text has steps for it, these can ask for the same.
    #[test]
    fn a_new_struct_has_its_first_values() {
        let fields = "clause row-name: A row has a name (a string), initially empty.\n\n  fields row\n    [[name]]: String default \"\"\n\n\
            clause row-cells: A row has cells (a list), initially empty.\n\n  fields row\n    [[cells]]: List of String default « »\n\n\
            clause row-index: A row has an index.\n\n  fields row\n    [[index]]: integer\n\n\
            clause table-rows: A `Table` object has rows.\n\n  fields Table\n    [[rows]]: List of row default « »\n";
        let made = |entries: &str| -> String {
            let sections = [Section { name: "a".into(), entries: parse(entries).expect("the entries read") }];
            file::show(&makers("a", &sections).expect("they are made"))
        };
        let steps = "    if given has no field [[name]] then set given.[[name]] = \"\"\n    \
            if given has no field [[cells]] then set given.[[cells]] = « »\n    return given\n";
        // An object of an interface is made by Web IDL, and has none.
        assert_eq!(made(fields), format!("clause row-name\n\n  operation a new row(given)\n{steps}"));
        let own = "\nclause row: To make one:\n\n  operation a new row(given)\n    return WithTheFirstValuesOfARow(given)\n";
        assert_eq!(
            made(&format!("{fields}{own}")),
            format!("clause row-name\n\n  operation WithTheFirstValuesOfARow(given)\n{steps}")
        );
        // Another text says what an agent has, too, so this one's part has its name.
        let agent = "clause loop: Each agent has an event loop.\n\n  fields agent\n    [[event loop]]: event loop default null\n";
        let own = "    if given has no field [[event loop]] then set given.[[event loop]] = null\n    return given\n";
        assert_eq!(made(agent), format!("clause loop\n\n  operation a new agent of a(given)\n{own}"));
    }

    /// spec 020 FR1: two texts that each have an operation `ParseError` are no program together, and whoever brings the second one hears where the first is.
    #[test]
    fn a_name_is_defined_once() {
        let of = |entries: &str, place: &str| -> Vec<(String, String)> {
            let entries = parse(entries).expect("the entries read");
            names_in(&entries).map(|name| (name.to_string(), place.to_string())).collect()
        };
        let css =
            of("clause parse-error: It is one.\n\n  operation ParseError()\n    return ~unused~\n", "css");
        let html = "helper parse-errors: it is one\n\n  operation ParseError(code)\n    return ~unused~\n";
        let other =
            "helper parse-errors: it is one\n\n  operation HTMLParseError(code)\n    return ~unused~\n";
        assert_eq!(css, [("ParseError".to_string(), "css".to_string())]);
        let both = defined_twice([css.clone(), of(html, "html")].concat());
        assert_eq!(both.len(), 1);
        assert!(both[0].starts_with("ParseError is defined twice, in css and in html"), "{}", both[0]);
        assert!(defined_twice([css, of(other, "html")].concat()).is_empty());
    }

    /// spec 020 FR1: an object that a member of an interface makes belongs to the realm of the object whose member it is, when the text names none, and one that any other
    /// steps make to the realm that they are given, or to the current one.
    #[test]
    fn a_member_makes_objects_of_its_own_realm() {
        let of = |header: &str| {
            let text = format!(
                "own a: b\n\n  operation {header}\n    let x = NewObject(I)\n    let f = closure()\n      return NewObject(I, r)\n    return f\n"
            );
            let mut entries = parse(&text).expect("the entries read");
            let Item::Algorithm(header, lines) = &mut entries[0].clause.items[0] else {
                panic!("an algorithm")
            };
            with_the_realm_of_this(header, lines);
            (print::step(&lines[0].step), print::step(&lines[1].body[0].step))
        };
        let given = "return NewObject(I, r)".to_string();
        let of_this = "let x = NewObject(I, thisObject.[[Realm]])".to_string();
        assert_eq!(of("Range.cloneRange(thisObject, I, r)"), (of_this.clone(), given.clone()));
        assert_eq!(of("get Element.attributes(thisObject, I, r)"), (of_this, given.clone()));
        for others in ["static URL.parse(I, r)", "MakeOne(thisObject, I, r)"] {
            assert_eq!(of(others), ("let x = NewObject(I)".to_string(), given.clone()), "{others}");
        }
    }

    /// spec 020 FR1: a first value that no literal says is made each time, by an algorithm that the member names.
    #[test]
    fn a_first_value_is_made_each_time() {
        let text = "clause a: A.\n\n  fields row\n    [[cells]]: List of String default « »\n\n\
            clause b: B.\n\n  fields row\n    [[mark]]: Boolean default false\n";
        let web = Web {
            name: "a".into(),
            title: "A".into(),
            version: "1".into(),
            standard: None,
            data: PathBuf::new(),
            book: Phrasebook::parse(BOOK).expect("it reads"),
        };
        let entries = parse(text).expect("the entries read");
        let files =
            web.generated(vec![transcribed(Section { name: "a".into(), entries })]).expect("it generates");
        let lean = files.values().flat_map(|text| text.split_whitespace()).collect::<Vec<_>>().join(" ");
        assert!(lean.contains("steps := some n%\"the first cells of row\""), "{lean}");
        assert!(lean.contains("def «the first cells of row» : Alg"), "{lean}");
        assert!(lean.contains("default := some (.bool false)") && !lean.contains("the first mark"), "{lean}");
    }

    /// The steps of an algorithm in the generated Lean, on one line.
    fn lean_of(steps: &str) -> Result<String> {
        let steps: String = steps.lines().map(|line| format!("    {line}\n")).collect();
        let entries = parse(&format!("own a: b\n\n  operation A(x, y)\n{steps}"))?;
        let web = Web {
            name: "a".into(),
            title: "A".into(),
            version: "1".into(),
            standard: None,
            data: PathBuf::new(),
            book: Phrasebook::parse(BOOK)?,
        };
        let files = web.generated(vec![transcribed(Section { name: "a".into(), entries })])?;
        let module = files.values().find(|text| text.contains("def «A»")).context("it has a module")?;
        let (_, body) = module.split_once("body := ").context("it has steps")?;
        Ok(body.split_whitespace().collect::<Vec<_>>().join(" "))
    }

    /// spec 010 FR4, spec 020 FR1: the steps after “perform the remaining steps in parallel” (Payment Request §3.3) are those of the closure in the
    /// generated Lean, each with the number that it has in the text, also when that sentence says more, stands behind a condition, or has a list of
    /// its own.
    #[test]
    fn the_remaining_steps_are_in_the_lean() {
        let has = |lean: &str, expected: &str, times: usize| {
            assert_eq!(lean.matches(expected).count(), times, "`{expected}` in {lean}");
        };
        let lean =
            lean_of("perform Later(rest()); return y\nperform One(x)\nif x is null then\n  perform Two(y)");
        let lean = lean.expect("it generates");
        has(
            &lean,
            "(.call n%\"Later\" [ .closure false [] [n%\"x\", n%\"y\"] [ .perform 0x02 (.call n%\"One\" [.var n%\"x\"])",
            1,
        );
        has(&lean, "[.perform 0x0301 (.call n%\"Two\" [.var n%\"y\"])]", 1);
        has(&lean, ".return_ 0x01 (.var n%\"y\")", 1);
        // Nothing else runs them.
        has(&lean, "n%\"One\"", 1);
        // Behind a condition they also run without it, and one that is left out has its place in both.
        let lean = lean_of(
            "if x is null then\n  perform Later(rest()); return y\n  perform One(x)\nperform Two(y)\nuntranscribed",
        );
        let lean = lean.expect("it generates");
        has(&lean, ".perform 0x0102 (.call n%\"One\"", 1);
        has(&lean, ".perform 0x02 (.call n%\"Two\"", 2);
        has(&lean, ".perform 0x03 (.call n%\"the steps of A at 3\"", 2);
    }

    /// spec 020 FR1, spec 010 FR4: a row of a table keeps the headings of its columns, also where another operation gets it, and a lookup has their numbers.
    #[test]
    fn a_row_is_the_same_in_every_operation() {
        let entries = parse(
            "data a: a table\n\n  table hats (\"Name\", \"Initial value\")\n    \"cap\" => 1\n    \"top\" => 2\n\nown b: b\n\n  operation Row(name)\n    \
             for each row in #tableRows(~hats~)\n      if row.[[Name]] is name then return row\n    return null\n\nown c: c\n\n  \
             operation Value(name)\n    if #isInTable(~hats~, \"Name\", name) then return Row(name).[[Initial value]]\n    return 0\n",
        )
        .expect("it reads");
        let web = Web {
            name: "a".into(),
            title: "A".into(),
            version: "1".into(),
            standard: None,
            data: PathBuf::new(),
            book: Phrasebook::parse(BOOK).expect("it reads"),
        };
        let files =
            web.generated(vec![transcribed(Section { name: "a".into(), entries })]).expect("it generates");
        let lean: String =
            files.values().flat_map(|text| text.split_whitespace()).collect::<Vec<_>>().join(" ");
        let has = |expected: &str| assert!(lean.contains(expected), "`{expected}` in {lean}");
        has(
            ".record n%\"Record\" [n%\"Name\", n%\"Initial value\"] [.lit (.string u%\"cap\"), .lit (.math 1 1)]",
        );
        has(".field (.call n%\"Row\" [.var n%\"name\"]) n%\"Initial value\"");
        has(".enum n%\"hats:1\"");
    }

    /// spec 020 FR1, spec 010 FR4, spec 002 FR13: no steps get lost on the way to the generated Lean: a closure without steps and steps that belong
    /// to nothing are errors, where the notation is read and in the generator, and what only tells something counts for nothing.
    #[test]
    fn no_step_is_lost_in_the_lean() {
        let alternatives = crate::alternatives::Alternatives::new([]).expect("there are none");
        let (shorthands, errors) = Default::default();
        let writer = crate::lean::Writer {
            shorthands,
            alternatives,
            errors,
            types: &[],
            on_symbols: BTreeSet::new(),
            web: true,
            within: Default::default(),
            scopes: Default::default(),
        };
        let closure = || Term::node("closure", vec![Term::List(vec![]), Term::List(vec![])]);
        let later = |args: Vec<Term>| {
            let call = Term::node("call", vec![Term::word("Later"), Term::List(args)]);
            Line::of(Term::node("perform", vec![call]))
        };
        let under = |line: Line| Line { body: vec![later(vec![])], ..line };
        for (line, expected) in [
            (later(vec![closure()]), "the closure of step 1 has no steps"),
            (under(later(vec![])), "step 1 has steps under it, and no place for them: perform Later()"),
            (
                under(later(vec![closure(), closure()])),
                "step 1 has steps under it, and no place for them: perform Later(closure(), closure())",
            ),
        ] {
            assert_eq!(writer.lines(&[line], &[]).expect_err(expected).to_string(), expected);
        }
        assert!(writer.lines(&[under(later(vec![closure()]))], &[]).is_ok());
        for steps in ["perform Later(closure())\nreturn y", "perform Later(x)\n  set x = 1\nreturn y"] {
            assert!(lean_of(steps).is_err(), "{steps}");
        }
        let lean = lean_of("if x is null then\n  note \"This is slow.\"\n  perform One(x)\nreturn y");
        let lean = lean.expect("it generates");
        assert!(lean.contains("[.perform 0x0101 (.call n%\"One\"") && !lean.contains(".note"), "{lean}");
    }

    /// spec 020 FR1: an algorithm that says when its answer is `false`, and never that it is `true`, has the answer `true` at its end, and one that ends
    /// with requirements has theirs. What a closure returns is no answer of the algorithm around it.
    #[test]
    fn an_answer_that_is_never_no_is_yes() {
        let last = |steps: &str| {
            let text = format!("own a: b\n\n  operation A(x)\n{steps}");
            let mut entries = parse(&text).expect("the entries read");
            let Item::Algorithm(_, lines) = &mut entries[0].clause.items[0] else { panic!("an algorithm") };
            answer_at_the_end(lines);
            print::step(&lines.last().expect("a line").step)
        };
        assert_eq!(last("    if x is 1 then return false\n"), "return true");
        // The Lean says that this step is none of the text's.
        let text = "own a: b\n\n  operation A(x)\n    if x is 1 then return false\n";
        let mut entries = parse(text).expect("the entries read");
        let Item::Algorithm(_, lines) = &mut entries[0].clause.items[0] else { panic!("an algorithm") };
        answer_at_the_end(lines);
        assert_eq!(lines.last().expect("a line").step.parts().len(), 2);
        assert_eq!(lines[0].step.parts()[1].parts().len(), 1);
        assert_eq!(last("    if x is 1 then\n      if x is 2 then return false\n"), "return true");
        assert_eq!(
            last(
                "    let y = 1\n    perform RequirementsAreMet(closure())\n      if x is 1 then return false\n"
            ),
            "return RequirementsAreMet(closure())"
        );
        // A step that returns is the last one also with a note under it, as those of a table have.
        let noted = "return x and then\n      note \"Mind this.\"\n";
        assert_eq!(last(&format!("    if x is 1 then return false\n    {noted}")), "return x and then");
        // These say it themselves, or are not asked for an answer.
        assert_eq!(last("    if x is 1 then return false\n    return x\n"), "return x");
        assert_eq!(
            last("    if x is 1 then return true\n    if x is 2 then return false\n"),
            "if x is 2 then return false"
        );
        assert_eq!(
            last("    perform F(x, closure())\n      if x is 1 then return false\n"),
            "perform F(x, closure())"
        );
        assert_eq!(
            last("    let f = closure()\n      if x is 1 then return false\n    perform G(f)\n"),
            "perform G(f)"
        );
    }
}
