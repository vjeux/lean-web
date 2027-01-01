//! The files of one edition: where its text, its transcription and its generated Lean are.
//!
//! A part of the standard is a clause of the second level (`sec-if-statement`) with everything under
//! it, or a clause of the first level without its subclauses. Each part has a notation file, and
//! beside it, under `layout/`, its layout and its words.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::Production;
use notation::library::in_parallel;
use versions::Versions;

use crate::corrections::{self, Correction};
use crate::file::{self, Clause, Item};
use crate::later::{Instead, defined_in};
use crate::layout::{Filler, Words};
use crate::names::{Names, on_one_line};
use crate::phrase::Phrasebook;
use crate::places;
use crate::spec::{At, Changes, Spec};

/// An edition of ECMA-262, or a text that adds to one and changes it. Its name, such as `es2026`, says where everything about it is.
#[derive(Clone, Debug)]
pub struct Edition {
    pub name: String,
    /// `ECMA-262, ES2026`
    pub title: String,
    /// The directory with its text.
    pub source: PathBuf,
    /// The file there: `spec.html`.
    pub file: String,
    /// The transcription: `spec-data/ecma262/es2026`.
    pub data: PathBuf,
    /// The generated modules: `lean/Ecma/Gen/Es2026`. Those of a later text are where its layers say (`layers.rs`).
    pub lean: PathBuf,
    /// Their namespace: `Ecma.Gen.Es2026`.
    pub namespace: String,
    /// For a text that adds to others and changes them: these, the edition first and then the later texts that it is read after. An edition has none.
    pub after: Vec<Edition>,
    /// The name that the text has among the project's inputs.
    pub input: String,
    /// The clauses of its first level that are about another standard.
    pub without: Vec<String>,
}

/// The file that says of a text that it is a later one, and of what.
const ABOUT: &str = "about.txt";

/// The input that is ECMA-404.
pub const JSON: &str = "ecma404";

/// The file with the marks of a text that has no layouts.
const MARKS: &str = "marks.txt";

/// A part of the standard's text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    /// The id of its clause.
    pub id: String,
    /// The id of the first-level clause it is in.
    pub top: String,
    /// The number of its clause.
    pub number: String,
    /// Its lines in `spec.html`.
    pub start: usize,
    pub end: usize,
    /// For a clause of the first level, the lines of its subclauses, and their ids.
    pub without: Vec<(usize, usize, String)>,
}

/// The parts of a standard, in order.
pub fn parts(spec: &Spec) -> Vec<Part> {
    let mut out = Vec::new();
    for top in &spec.clauses {
        let part = |clause: &crate::spec::Clause, without| Part {
            id: clause.id.clone(),
            top: top.id.clone(),
            number: clause.number.clone(),
            start: clause.start,
            end: clause.end,
            without,
        };
        out.push(part(top, top.children.iter().map(|c| (c.start, c.end, c.id.clone())).collect()));
        out.extend(top.children.iter().map(|c| part(c, vec![])));
    }
    out
}

impl Part {
    /// The part's own lines, each with its place. A subclause that is a part of its own is one line that names it.
    pub fn text(&self, spec: &Spec) -> Vec<(At, String)> {
        let mut out = Vec::new();
        let mut i = self.start;
        while i < self.end {
            match self.without.iter().find(|(start, ..)| *start == i) {
                Some((_, end, id)) => {
                    out.push((spec.places[i].clone(), format!("  {{{{clause {id}}}}}")));
                    i = *end;
                }
                None => {
                    out.push((spec.places[i].clone(), spec.lines[i].clone()));
                    i += 1;
                }
            }
        }
        out
    }
}

/// A clause that a text takes away from another one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gone {
    pub clause: String,
    pub text: String,
    /// The id that it has in the text that strikes it, if one does.
    pub struck: Option<String>,
}

/// The three files of a part.
pub struct Files {
    pub notation: PathBuf,
    pub layout: PathBuf,
    pub words: PathBuf,
}

/// The productions that some parts define.
pub fn productions<'t>(transcribed: &'t [&'t Transcribed]) -> impl Iterator<Item = &'t Production> {
    let items = transcribed.iter().flat_map(|part| &part.clauses).flat_map(|c| &c.items);
    items
        .filter_map(|item| match item {
            Item::Grammar(productions) => Some(productions),
            _ => None,
        })
        .flatten()
}

/// A part's transcription.
#[derive(Clone, Debug)]
pub struct Transcribed {
    pub id: String,
    /// The id of the first-level clause it is in.
    pub top: String,
    pub clauses: Vec<Clause>,
    pub layout: String,
    pub words: Words,
}

impl Edition {
    pub fn new(name: &str, source: &Path) -> Edition {
        let module = module_of(name);
        Edition {
            name: name.to_string(),
            title: format!("ECMA-262, {}", name.to_uppercase()),
            source: source.to_path_buf(),
            file: "spec.html".to_string(),
            data: directory_of(name),
            lean: Path::new("lean/Ecma/Gen").join(&module),
            namespace: format!("Ecma.Gen.{module}"),
            after: vec![],
            input: "ecma262".to_string(),
            without: vec![],
        }
    }

    /// ECMA-404, which is written as ECMA-262 is: a standard by itself, with a phrasebook and marks of its own. Its title is that of the input, under which
    /// `docs/open-points.md` has what it leaves open.
    pub fn json(versions: &Versions) -> Result<Edition> {
        let set = versions.set(versions::DEFAULT_SET)?;
        let version = set.version(JSON)?;
        let name = format!("{JSON}/{version}");
        let title = versions.inputs().find(|(name, _)| *name == JSON);
        Ok(Edition {
            title: title.with_context(|| format!("external.toml has no {JSON}"))?.1.title.clone(),
            data: directory_of(&name),
            lean: Path::new("lean/Ecma/Gen/Ecma404").to_path_buf(),
            namespace: "Ecma.Gen.Ecma404".to_string(),
            input: JSON.to_string(),
            ..Edition::new(&name, &versions.fetched(JSON, version)?)
        })
    }

    /// The edition or the later text with a name.
    pub fn named(versions: &Versions, name: &str) -> Result<Edition> {
        match directory_of(name).join(ABOUT).is_file() {
            true => later_text(versions, Path::new(DATA), name),
            false => Ok(Edition::new(name, &versions.fetched("ecma262", name)?)),
        }
    }

    /// The directory of all texts, of `spec-data/ecma262/es2026` two above.
    fn texts(&self) -> Result<&Path> {
        self.data.ancestors().nth(2).context("the directory of all texts")
    }

    /// The input that a text is which came after this edition, whether it is here or not.
    pub fn input_of(&self, name: &str) -> Result<String> {
        let path = directory_in(self.texts()?, name).join(ABOUT);
        let text = read(&path)?;
        let input = text.lines().find_map(|line| line.strip_prefix("input: "));
        input.map(str::to_string).with_context(|| format!("{} does not say its input", path.display()))
    }

    /// A text that came after this edition, by its name.
    pub fn later(&self, versions: &Versions, name: &str) -> Result<Edition> {
        let text = later_text(versions, self.texts()?, name)?;
        let of = &text.after[0].name;
        ensure!(*of == self.name, "{name} comes after {of}, and not after {}", self.name);
        Ok(text)
    }
    /// Whether it is a text that comes after an edition.
    pub fn is_later(&self) -> bool {
        !self.after.is_empty()
    }

    /// The texts that it is after, with their clauses.
    pub fn before(&self) -> Result<Vec<(&str, Spec)>> {
        self.after.iter().map(|text| Ok((text.name.as_str(), text.text()?))).collect()
    }

    /// Which text each clause is of among those that it is after, by the ids: the last that has one with that id.
    pub fn whose(&self) -> Result<BTreeMap<String, String>> {
        let mut out = BTreeMap::new();
        for (name, spec) in self.before()? {
            out.extend(spec.all().iter().map(|clause| (clause.id.clone(), name.to_string())));
        }
        Ok(out)
    }

    /// The path in the directory of the text of a file that `Spec` names: the main one, or one that this imports, which is beside it.
    pub fn page(&self, name: &str) -> PathBuf {
        let main = Path::new(&self.file);
        if name == crate::spec::MAIN { main.to_path_buf() } else { main.with_file_name(name) }
    }

    /// The text, with its changes made when it is a later one.
    pub fn text(&self) -> Result<Spec> {
        self.text_with(if self.is_later() { Changes::Made } else { Changes::None })
    }

    /// A later text without its changes: what it says was there.
    pub fn text_before(&self) -> Result<Spec> {
        self.text_with(Changes::Undone)
    }

    fn text_with(&self, changes: Changes) -> Result<Spec> {
        let spec = Spec::read(&self.source.join(&self.file), changes)?;
        let chosen = self.chosen()?;
        if chosen.is_empty() { Ok(spec) } else { spec.only(&chosen) }
    }

    /// The text with all of its clauses, also with those that are not read: what a mark can name.
    pub fn whole_text(&self) -> Result<Spec> {
        Spec::read(&self.source.join(&self.file), Changes::Made)
    }

    /// The clauses that are read of a text that is a whole standard, as the draft of the next edition: `has: explicit resource management:
    /// sec-disposeresources, …`, a line for each thing that it is read for. A text without such lines is read whole.
    pub fn chosen(&self) -> Result<BTreeSet<String>> {
        let mut out = BTreeSet::new();
        for line in if self.is_later() { self.about("has")? } else { vec![] } {
            let clauses =
                line.split_once(": ").with_context(|| format!("not `<what>: <clauses>`: {line}"))?.1;
            for clause in clauses.split(", ") {
                ensure!(out.insert(clause.to_string()), "{} has {clause} twice", self.name);
            }
        }
        Ok(out)
    }

    /// Fail when a clause of a later text that takes the place of one of the edition was written for other steps than that one has: what the
    /// edition says there would get lost. `about.txt` has the differences that somebody has looked at, by a number made of the lines:
    /// `differs: sec-timestring #0123456789abcdef`.
    pub fn check_old_steps(&self, transcribed: &[Transcribed]) -> Result<()> {
        // A whole standard says nothing of what was there before: each of its clauses has all of its steps, and what differs is what it is read for.
        if !self.is_later() || !self.chosen()?.is_empty() {
            return Ok(());
        }
        let (before, texts) = (self.text_with(Changes::Undone)?, self.before()?);
        let known = self.about("differs")?;
        let mut open: Vec<&String> = known.iter().collect();
        let mut problems = Vec::new();
        // The clauses in the place of others, and those that it strikes, each with the id of the other.
        let mut changed: Vec<(String, String)> = Vec::new();
        for gone in self.taken_away()? {
            changed.extend(gone.struck.map(|id| (id, gone.clause)));
        }
        for clause in transcribed.iter().flat_map(|part| &part.clauses) {
            let Some(old) = &clause.of else { continue };
            // It has all of the steps, and none of the old ones to compare.
            if old.is_said {
                continue;
            }
            if old.adds {
                let shown = words_of_rows(&before, &clause.id);
                let shows = |line: &String| {
                    format!("{} shows a row that is not new, and only new ones are read: {line}", clause.id)
                };
                problems.extend(shown.first().map(shows));
                continue;
            }
            changed.push((clause.id.clone(), old.clause.clone()));
        }
        for (id, old) in changed {
            // A clause that is all new says nothing about what was there.
            let now = with_clause(&texts, &old).map(|(_, now)| own_words_of(now, &old));
            let (was, is) = (own_words_of(&before, &id), now.unwrap_or_default());
            if was == is || was.is_empty() {
                continue;
            }
            let differs = format!("{id} #{}", places::number_of(&format!("{was:?}{is:?}")));
            match open.iter().position(|line| **line == differs) {
                Some(at) => drop(open.remove(at)),
                None => {
                    let only = |these: &[String], those: &[String]| {
                        these
                            .iter()
                            .filter(|line| !those.contains(line))
                            .map(|line| format!("\n    {line}"))
                            .collect::<String>()
                    };
                    problems.push(format!(
                        "differs: {differs}\n  its text before the changes has:{}\n  the edition has:{}",
                        only(&was, &is),
                        only(&is, &was)
                    ));
                }
            }
        }
        problems.extend(open.iter().map(|line| format!("nothing differs like this any more: {line}")));
        ensure!(
            problems.is_empty(),
            "about.txt of {} says something else:\n{}",
            self.name,
            problems.join("\n")
        );
        Ok(())
    }

    /// The edition's phrasebook, which is data like the transcription. A later text has those of the texts that it adds to, and one of its own.
    pub fn phrasebook(&self) -> Result<Phrasebook> {
        match self.after.split_first() {
            Some((edition, later)) => {
                edition.phrasebook_with(&later.iter().chain([self]).collect::<Vec<_>>())
            }
            None => self.phrasebook_with(&[]),
        }
    }

    /// The phrasebook that that of a later text goes on with.
    pub fn phrasebook_before(&self) -> Result<Phrasebook> {
        let (edition, later) = self.after.split_first().context("an edition goes on with nothing")?;
        edition.phrasebook_with(&later.iter().collect::<Vec<_>>())
    }

    /// What `phrasebook.txt` of this text has, with the words that it has by their place.
    pub fn own_phrasebook(&self) -> Result<String> {
        let path = self.data.join("phrasebook.txt");
        let text = read(&path)?;
        match self.is_later() {
            true => places::words(&text, &self.text()?).with_context(|| format!("in {}", path.display())),
            false => Ok(text),
        }
    }

    /// The edition's phrasebook, and after it those of some later texts.
    pub fn phrasebook_with(&self, later: &[&Edition]) -> Result<Phrasebook> {
        self.phrasebooks(later, true)
    }

    /// The same for a program with these texts, none of which has to know what the others say.
    pub fn phrasebook_of_program(&self, later: &[&Edition]) -> Result<Phrasebook> {
        self.phrasebooks(later, false)
    }

    fn phrasebooks(&self, later: &[&Edition], is_of_a_text: bool) -> Result<Phrasebook> {
        let mut all = Vec::new();
        // Which lines are whose, for what is wrong with one.
        let (mut whose, mut lines) = (Vec::new(), 1);
        for text in [self].iter().chain(later) {
            let own = text.own_phrasebook()?.trim_end_matches('\n').to_string() + "\n";
            whose.push(format!("{} from line {lines}", text.data.display()));
            lines += own.lines().count();
            all.push(own);
        }
        Phrasebook::of_texts(&all, is_of_a_text).with_context(|| format!("in {}", whose.join(", ")))
    }

    /// Whether the notation is there. Where the terms of a text do not let us keep what it says, it is made from the text each time.
    pub fn is_committed(&self) -> bool {
        self.data.join("contents.txt").is_file()
    }

    /// The marks of the sentences of a text without layouts, from lines `<unit> <mark>`.
    pub fn marks(&self) -> Result<String> {
        let path = self.data.join(MARKS);
        if path.is_file() { read(&path) } else { Ok(String::new()) }
    }

    /// Write them.
    pub fn write_marks(&self, marks: &BTreeMap<String, String>) -> Result<()> {
        let mut text = format!(
            "# What makes the sentences of {} true here (docs/notation.md, \"Sentences outside the lists\").\n\n",
            self.title
        );
        marks.iter().for_each(|(unit, mark)| text += &format!("{unit} {mark}\n"));
        write(&self.data.join(MARKS), &text)
    }

    /// What `about.txt` says with a word: every line that starts with it.
    fn about(&self, key: &str) -> Result<Vec<String>> {
        let text = read(&self.data.join(ABOUT))?;
        let lines = text.lines().filter_map(|line| line.strip_prefix(key)?.strip_prefix(": "));
        Ok(lines.map(str::to_string).collect())
    }

    /// The clauses that show only a part of the one that they are in the place of, `shows-some: sec-modules, sec-imports`: what they do not show stays. None of a
    /// whole standard that is read for some of its clauses, each of which has everything.
    pub fn shows_some(&self) -> Result<Option<BTreeSet<String>>> {
        let named = self.about("shows-some")?;
        let named =
            named.iter().flat_map(|line| line.split(", ")).map(str::to_string).collect::<BTreeSet<_>>();
        if self.chosen()?.is_empty() {
            return Ok(Some(named));
        }
        ensure!(named.is_empty(), "{} is a whole standard, whose clauses show everything", self.name);
        Ok(None)
    }

    /// The clauses that `about.txt` says something of: `older: sec-patterns, sec-regular-expressions-patterns` those that were written for another edition than the
    /// one that is there, and `adds-rows: sec-code-realms` those that show only the new rows of a table.
    pub fn clauses_that(&self, key: &str) -> Result<BTreeSet<String>> {
        let named = self.about(key)?;
        Ok(named.iter().flat_map(|line| line.split(", ")).map(str::to_string).collect())
    }

    /// The clauses for older editions whose changes are there by now: `there-by-now: sec-hats, a List of Hat Records is what the edition has`.
    pub fn there_by_now(&self) -> Result<BTreeSet<String>> {
        let older = self.clauses_that("older")?;
        let one = |line: String| {
            let (clause, why) =
                line.split_once(", ").with_context(|| format!("not `<clause>, <why>`: {line}"))?;
            ensure!(
                !why.trim().is_empty() && older.contains(clause),
                "{clause} is no clause for an older edition"
            );
            Ok(clause.to_string())
        };
        self.about("there-by-now")?.into_iter().map(one).collect()
    }

    /// The clauses for older editions that stand for one of today by another id: `stands-for: sec-old-hats sec-hats`.
    pub fn stands_for(&self) -> Result<BTreeMap<String, String>> {
        let older = self.clauses_that("older")?;
        let one = |line: String| {
            let (clause, now) =
                line.split_once(' ').with_context(|| format!("not `<clause> <clause of today>`: {line}"))?;
            ensure!(older.contains(clause), "{clause} is no clause for an older edition");
            Ok((clause.to_string(), now.to_string()))
        };
        self.about("stands-for")?.into_iter().map(one).collect()
    }

    /// What each clause defines with the changes of the text undone, by the names that `later::defined_in` gives. Only the headings of what is there
    /// matter: a step that is older than the edition does not have to be read.
    pub fn names_shown(&self, book: &Phrasebook) -> Result<BTreeMap<String, BTreeSet<String>>> {
        if !self.chosen()?.is_empty() {
            return Ok(BTreeMap::new());
        }
        let spec = self.text_with(Changes::Undone)?;
        let names = self.names(&spec, book)?;
        let own: Vec<Part> = parts(&spec).into_iter().filter(|part| !self.leaves_out(&part.top)).collect();
        let drafts = in_parallel(&own, |part| crate::draft::draft(book, &names, part.text(&spec)));
        let clauses = drafts.into_iter().flat_map(|draft| draft.clauses);
        clauses.map(|clause| Ok((clause.id.clone(), defined_in(&clause.items)?))).collect()
    }

    /// Whether a clause of a later text's first level is about another standard: `without: sec-temporal-intl amends ECMA-402`.
    pub fn leaves_out(&self, top: &str) -> bool {
        self.without.iter().any(|id| id == top)
    }

    /// The clauses of other texts that this one takes away. The text strikes them: a clause that is between `<del>` and `</del>` with the id of
    /// another one, or with that and `-deleted` behind it or `del-` in front of it. And `about.txt` has what goes although the text does not say so, with the
    /// reason: `takes-away: sec-hats of ecma402/13, for …`. A clause that another one has in its `oldids` is there under that one's id. Only one that has a
    /// place of its own in the other text, too, can have taken in what was elsewhere, and then the text has to strike that.
    pub fn taken_away(&self) -> Result<Vec<Gone>> {
        let mut out = Vec::new();
        for line in self.about("takes-away")? {
            let read = || {
                let (clause, rest) = line.split_once(" of ")?;
                let (text, why) = rest.split_once(", ")?;
                let gone = Gone { clause: clause.to_string(), text: text.to_string(), struck: None };
                (!why.trim().is_empty()).then_some(gone)
            };
            out.push(read().with_context(|| format!("not `<clause> of <text>, <why>`: {line}"))?);
        }
        let (now, before, texts) = (self.text()?, self.text_with(Changes::Undone)?, self.before()?);
        // Its clauses, but for those of the chapters that are another text's.
        let mut own = Vec::new();
        now.clauses.iter().filter(|top| !self.leaves_out(&top.id)).for_each(|top| top.walk(&mut own));
        let left: Vec<&str> = own.iter().map(|clause| clause.id.as_str()).collect();
        let has = |id: &str| with_clause(&texts, id).is_some();
        let old_ids = |clause: &crate::spec::Clause| {
            crate::spec::old_ids(&now.lines[clause.start]).map(str::to_string).collect::<Vec<_>>()
        };
        let renamed: Vec<String> =
            own.iter().filter(|clause| !has(&clause.id)).flat_map(|clause| old_ids(clause)).collect();
        for top in before.clauses.iter().filter(|top| !self.leaves_out(&top.id)) {
            let mut all = Vec::new();
            top.walk(&mut all);
            for id in all.iter().map(|clause| clause.id.as_str()).filter(|id| !left.contains(id)) {
                let id_there = id.strip_suffix("-deleted").or(id.strip_prefix("del-")).unwrap_or(id);
                let clause = id_there.to_string();
                if renamed.contains(&clause) {
                    continue;
                }
                let (of, _) = with_clause(&texts, &clause)
                    .with_context(|| format!("it strikes {id}, and no text before it has {clause}"))?;
                out.push(Gone { clause, text: of.to_string(), struck: Some(id.to_string()) });
            }
        }
        for clause in own.iter().filter(|clause| has(&clause.id)) {
            let is_left = |old: &&String| has(old) && !out.iter().any(|gone| gone.clause == **old);
            if let Some(old) = old_ids(clause).iter().find(is_left) {
                bail!(
                    "{} has taken in {old}, which a text before it has, and nothing says that that one goes",
                    clause.id
                );
            }
        }
        // With a clause goes what is in it, and the text has to know that.
        for Gone { clause, text, .. } in &out {
            let (_, spec) = texts.iter().find(|(name, _)| name == text).with_context(|| {
                format!("it takes {clause} of {text} away, and does not come after that text")
            })?;
            let all = spec.all();
            let gone = all.iter().find(|known| known.id == *clause);
            let gone = gone.with_context(|| format!("{text} has no {clause}, which it takes away"))?;
            let is_gone = |id: &str| out.iter().any(|other| other.text == *text && other.clause == id);
            if let Some(left) = gone.children.iter().find(|child| !is_gone(&child.id)) {
                bail!("it takes {clause} of {text} away, and says nothing of {} in it", left.id);
            }
        }
        Ok(out)
    }

    /// The productions that a later text has in the place of some of the edition: `instead: Hat of sec-hats #<number>`.
    pub fn instead(&self) -> Result<Vec<Instead>> {
        let one = |line: String| {
            let read = || {
                let (name, rest) = line.split_once(" of ")?;
                let (clause, number) = rest.split_once(" #")?;
                Some(Instead {
                    name: name.to_string(),
                    clause: clause.to_string(),
                    number: number.to_string(),
                })
            };
            read().with_context(|| format!("not `<name> of <clause> #<number>`: {line}"))
        };
        self.about("instead")?.into_iter().map(one).collect()
    }

    /// The operations that the text can name, with those of the texts that it adds to.
    pub fn names(&self, spec: &Spec, book: &Phrasebook) -> Result<Names> {
        let mut out = Names::new(spec, book)?;
        for (_, text) in self.before()? {
            let mut theirs = Names::new(&text, book)?;
            let words = |start: usize, end: usize| on_one_line(&text.lines[start..end]);
            let all = text.all();
            theirs.edition =
                all.iter().map(|clause| (clause.id.clone(), words(clause.start, clause.end))).collect();
            out = out.with(theirs);
        }
        Ok(out)
    }

    /// The steps that are generated differently from how the edition writes them.
    pub fn corrections(&self) -> Result<Vec<Correction>> {
        let path = self.data.join("corrections.txt");
        match path.is_file() {
            true => corrections::parse(&read(&path)?).with_context(|| format!("in {}", path.display())),
            false => Ok(vec![]),
        }
    }

    /// Where the files of a part are.
    pub fn files(&self, top: &str, id: &str) -> Files {
        let layout = self.data.join("layout").join(top);
        Files {
            notation: self.data.join(top).join(format!("{id}.notation")),
            layout: layout.join(format!("{id}.html")),
            words: layout.join(format!("{id}.words")),
        }
    }

    /// Write the parts of the standard in its order, each with its number.
    pub fn write_contents(&self, spec: &Spec) -> Result<()> {
        let lines: Vec<String> = parts(spec).iter().map(|p| format!("{} {}\n", p.number, p.id)).collect();
        write(&self.data.join("contents.txt"), &lines.concat())
    }

    /// The clauses with something that is not transcribed yet, and how much, as the edition lists them.
    pub fn missing(&self) -> Result<Vec<(String, usize)>> {
        let path = self.data.join("missing.txt");
        let one = |line: &str| {
            let (id, count) = line.split_once(' ')?;
            Some((id.to_string(), count.parse().ok()?))
        };
        let text = read(&path)?;
        let lines = text.lines().filter(|line| !line.starts_with('#'));
        lines.map(|line| one(line).with_context(|| format!("in {}: {line}", path.display()))).collect()
    }

    /// Write that list.
    pub fn write_missing(&self, missing: &[(String, usize)]) -> Result<()> {
        let mut text = "\
# The clauses with something that is not transcribed yet: algorithms, rules, early errors, grammars and
# tables, by their number. `notation draft --write` writes this list, and `gen --check` checks it.
"
        .to_string();
        for (id, count) in missing {
            text += &format!("{id} {count}\n");
        }
        write(&self.data.join("missing.txt"), &text)
    }

    /// The ids of the parts, in the order of the standard.
    fn contents(&self) -> Result<Vec<String>> {
        let text = read(&self.data.join("contents.txt"))?;
        let id =
            |line: &str| Ok(line.split_once(' ').with_context(|| format!("no part: {line}"))?.1.to_string());
        text.lines().map(id).collect()
    }

    /// Read the transcription, by part, in the order of the standard.
    pub fn read(&self) -> Result<Vec<Transcribed>> {
        let contents = self.contents()?;
        let mut out = self.read_all()?;
        for part in &out {
            ensure!(contents.contains(&part.id), "contents.txt has no part {}", part.id);
        }
        out.sort_by_key(|part| contents.iter().position(|id| *id == part.id));
        Ok(out)
    }

    fn read_all(&self) -> Result<Vec<Transcribed>> {
        let mut out = Vec::new();
        for top in sorted(&self.data)? {
            if !top.is_dir() || top.ends_with("layout") {
                continue;
            }
            let top_name = name_of(&top)?;
            for path in sorted(&top)? {
                let name = name_of(&path)?;
                let Some(id) = name.strip_suffix(".notation") else {
                    bail!("not a notation file: {}", path.display())
                };
                let files = self.files(&top_name, id);
                let text = read(&files.notation)?;
                let clauses = file::parse(&text).with_context(|| format!("in {}", path.display()))?;
                let words = if files.words.exists() { read(&files.words)? } else { String::new() };
                let words = Words::parse(&words).with_context(|| format!("in {}", files.words.display()))?;
                let layout = read(&files.layout)?;
                out.push(Transcribed { id: id.to_string(), top: top_name.clone(), clauses, layout, words });
            }
        }
        // What a part without anything in the notation says is in its layout only.
        let known: Vec<String> = out.iter().map(|part| part.id.clone()).collect();
        for top in sorted(&self.data.join("layout"))? {
            for path in sorted(&top)? {
                let name = name_of(&path)?;
                let id = name.strip_suffix(".html").filter(|id| !known.iter().any(|known| known == id));
                let Some(id) = id else { continue };
                let (layout, top) = (read(&path)?, name_of(&top)?);
                let words = Words::default();
                out.push(Transcribed { id: id.to_string(), top, clauses: vec![], layout, words });
            }
        }
        Ok(out)
    }

    /// Write the three files of a part.
    pub fn write(&self, part: &Part, transcribed: &Transcribed) -> Result<()> {
        let files = self.files(&part.top, &part.id);
        if !transcribed.clauses.is_empty() {
            write(&files.notation, &file::show(&transcribed.clauses))?;
        }
        write(&files.layout, &transcribed.layout)?;
        match transcribed.words.0.is_empty() {
            true if files.words.exists() => {
                std::fs::remove_file(&files.words).context("removing a words file")?
            }
            true => {}
            false => write(&files.words, &transcribed.words.show())?,
        }
        Ok(())
    }
}

impl Transcribed {
    /// Whether it is in an annex. Annex B changes the grammar and the rules of the clauses.
    pub fn in_annex(&self) -> bool {
        self.top == "sec-additional-ecmascript-features-for-web-browsers"
    }

    /// The part's text as the transcription prints it.
    pub fn print(&self, book: &Phrasebook) -> Result<Vec<String>> {
        Filler { book, words: &self.words }.fill(&self.clauses, &self.layout)
    }

    /// Fail unless the notation says the same when it is written and read again.
    pub fn check_notation(&self) -> Result<()> {
        let again = file::parse(&file::show(&self.clauses))?;
        let mut items = again.iter().zip(&self.clauses).flat_map(|(a, b)| a.items.iter().zip(&b.items));
        let other = items.find(|(a, b)| a != b).map(|(a, b)| format!("{a:?}\n  is not {b:?}"));
        ensure!(
            again == self.clauses,
            "the notation of {} reads back differently: {}",
            self.id,
            other.unwrap_or_default()
        );
        Ok(())
    }
}

/// The lines of a clause that are in no clause under it.
fn own_lines_of<'a>(spec: &'a Spec, id: &str) -> Vec<&'a str> {
    let all = spec.all();
    let Some(clause) = all.iter().find(|clause| clause.id == id) else { return vec![] };
    let is_own = |i: &usize| !clause.children.iter().any(|child| (child.start..child.end).contains(i));
    (clause.start..clause.end).filter(is_own).map(|i| spec.lines[i].trim()).collect()
}

/// What a clause defines, in the words of the text: its heading without the link that it can be, its steps and its grammars. Of a clause that
/// has only the heading there is nothing.
fn own_words_of(spec: &Spec, id: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut heading = String::new();
    // What ends the block that a line is in.
    let mut end = None;
    for line in own_lines_of(spec, id) {
        match end {
            Some(last) if line == last => end = None,
            Some("</h1>") => heading += &format!(" {line}"),
            Some(_) => out.push(line.to_string()),
            None => {
                let blocks =
                    [("<emu-alg", "</emu-alg>"), ("<emu-grammar", "</emu-grammar>"), ("<h1", "</h1>")];
                let block = blocks.iter().find(|(start, _)| line.starts_with(start));
                match line.strip_prefix("<h1>").and_then(|line| line.strip_suffix("</h1>")) {
                    Some(whole) => heading = whole.to_string(),
                    None => end = block.filter(|(_, last)| !line.ends_with(last)).map(|(_, last)| *last),
                }
            }
        }
    }
    if !out.is_empty() {
        out.insert(0, crate::names::linked(heading.trim()).1.trim().to_string());
    }
    out
}

/// What stands in the rows of the tables of a clause.
fn words_of_rows(spec: &Spec, id: &str) -> Vec<String> {
    let mut is_inside = false;
    let mut out = Vec::new();
    for line in own_lines_of(spec, id) {
        is_inside = is_inside && line != "</tr>" || line == "<tr>";
        let words = crate::terms::without_tags(line);
        out.extend((is_inside && !words.trim().is_empty()).then(|| line.to_string()));
    }
    out
}

fn name_of(path: &Path) -> Result<String> {
    let name = path.file_name().and_then(|n| n.to_str()).context("a file name")?;
    Ok(name.to_string())
}

/// The directory of all transcriptions.
const DATA: &str = "spec-data";

/// Where the transcription with a name is.
fn directory_of(name: &str) -> PathBuf {
    directory_in(Path::new(DATA), name)
}

/// The same in a directory of all: `ecma262/temporal` for `temporal`, and `ecma402/13` of another standard.
fn directory_in(texts: &Path, name: &str) -> PathBuf {
    if name.contains('/') { texts.join(name) } else { texts.join("ecma262").join(name) }
}

/// The last of some texts that has a clause with this id, and its name.
fn with_clause<'a>(texts: &'a [(&'a str, Spec)], id: &str) -> Option<(&'a str, &'a Spec)> {
    let has = |(_, spec): &&(&str, Spec)| spec.all().iter().any(|clause| clause.id == id);
    texts.iter().rev().find(has).map(|(name, spec)| (*name, spec))
}

/// A text that adds to an edition and changes it: a proposal, what the standard's draft has after the edition, or a standard that takes the
/// place of some clauses. `about.txt` has its title, the input that it is, the file there, the edition, and the later texts that it also comes
/// after, a line for each.
fn later_text(versions: &Versions, texts: &Path, name: &str) -> Result<Edition> {
    let data = directory_in(texts, name);
    let path = data.join(ABOUT);
    ensure!(path.is_file(), "there is no later text {name}: no {}", path.display());
    let text = read(&path)?;
    let all = |key| text.lines().filter_map(move |line| line.strip_prefix(key)?.strip_prefix(": "));
    let of = |key| all(key).next().with_context(|| format!("{} does not say its {key}", path.display()));
    let input = of("input")?;
    let version = versions.set(versions::DEFAULT_SET)?.version(input)?;
    let (title, edition) = (of("title")?.to_string(), of("edition")?);
    let source = versions.fetched(input, version).with_context(|| format!("reading {title}"))?;
    // It is read with the names that the texts before it declare, so they have to be there, too.
    let edition = Edition {
        data: directory_in(texts, edition),
        ..Edition::new(edition, &versions.fetched("ecma262", edition)?)
    };
    let mut after = vec![edition.clone()];
    for other in all("after").flat_map(|names| names.split(", ")) {
        let other = later_text(versions, texts, other)?;
        let is_there = |of: &Edition| after.iter().any(|known| known.name == of.name);
        if let Some(gap) = other.after.iter().find(|of| !is_there(of)) {
            bail!(
                "{name} comes after {}, and not after {}, which that one comes after",
                other.name,
                gap.name
            );
        }
        after.push(other);
    }
    Ok(Edition {
        name: name.to_string(),
        title,
        source,
        file: of("file")?.to_string(),
        data,
        lean: edition.lean.clone(),
        namespace: edition.namespace.clone(),
        after,
        input: input.to_string(),
        without: all("without").map(|line| line.split(' ').next().unwrap_or_default().to_string()).collect(),
    })
}

/// `Es2026`
fn module_of(name: &str) -> String {
    let mut chars = name.chars();
    chars.next().into_iter().flat_map(char::to_uppercase).chain(chars).collect()
}

/// The entries of a directory, by name.
pub fn sorted(dir: &Path) -> Result<Vec<PathBuf>> {
    let entries = std::fs::read_dir(dir).with_context(|| format!("reading {}", dir.display()))?;
    let mut paths = entries.map(|e| Ok(e?.path())).collect::<Result<Vec<_>>>()?;
    paths.sort();
    Ok(paths)
}

/// Read a text file.
pub fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

/// Write a text file, with its directory.
pub fn write(path: &Path, text: &str) -> Result<()> {
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir).with_context(|| format!("making {}", dir.display()))?;
    }
    std::fs::write(path, text).with_context(|| format!("writing {}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR10: what is compared of a clause is its own, and not what the clauses in it have, which are compared by themselves.
    #[test]
    fn the_words_of_a_clause_are_its_own() {
        let inner =
            "<emu-clause id=\"b\">\n<h1>B ( )</h1>\n<emu-alg>\n  1. Return 2.\n</emu-alg>\n</emu-clause>\n";
        let text = format!(
            "<emu-clause id=\"a\">\n<h1>A ( )</h1>\n{inner}<emu-alg>\n  1. Return 1.\n</emu-alg>\n</emu-clause>\n"
        );
        let spec = Spec::parse(&text).expect("it is cut");
        assert_eq!(own_words_of(&spec, "a"), ["A ( )", "1. Return 1."]);
        assert_eq!(own_words_of(&spec, "b"), ["B ( )", "1. Return 2."]);
    }
}
