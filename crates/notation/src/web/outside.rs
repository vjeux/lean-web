//! The units of the texts of the web, what makes each true here, and who has read it (spec 004 FR25, spec 010 FR12).
//!
//! A list of steps has an entry in the transcription, whose steps are read from the text's own words. What a text says outside of its
//! lists is told in one of four ways:
//!
//! - an entry of the kind `prose` or `open` that quotes it, with steps;
//! - what the reader takes from the sentence itself: “An _event_ has an associated ⟦path⟧ (a list)” is a field;
//! - a mark in `marks.txt` beside the transcription: the unit with its mark (`units::marks`), and under it how its words begin, since the
//!   name of a unit is only its place under a heading;
//! - a sentence that means the same wherever it stands, which has its mark once under `[sentences]` in the phrasebook.
//!
//! ```text
//! conformance/prose-1 reader
//!   All assertions, diagrams, examples, and notes are non-normative, as are
//! ```
//!
//! A text whose words may not be here has `#` and their number in the place of its words (`units::marks::number_of`).
//!
//! Whichever it is, a second agent has to read it. `readings.txt` has who did, with a number for the words of the text and for what they
//! are read as. When one of the two changes, the unit waits for a second reader again.

use super::names::{Helper, Names, leaves_out};
use super::numbered::Numbered;
use super::*;
use crate::coverage::{PROSE, READING, SECOND, SENTENCE, UNWRITTEN};
use crate::dictionary::{Claim, Dictionary};
use crate::flow::value::Name as Interned;
use crate::known::{self, Known};
use notation::whatwg::Other;
use units::marks::{self, Readings, Signed, in_one_word, marks};
use units::scope::Scope;

/// What a unit waits for whose steps call a helper that no second agent has read yet.
const HELPER: &str = "a second reader of a helper";

/// What an algorithm waits for whose steps are all printed back by the dictionary: whoever has read what each of its wordings means has read the steps
/// that are made of them.
const WORDINGS: &str = "a second reader of its wordings";

/// How the line of a wording begins in `readings.txt`, and that of a header which the phrasebook has.
const WORDING: &str = "wording:";
const HEADER: &str = "header:";
/// That of a sentence which is read in its place.
const PLACE: &str = "place:";

/// What a unit waits for where a step is left out: its own, of an entry that quotes the unit, or one of a helper that it calls.
const LEFT_OUT_THERE: &str = "a step that is left out";

/// What nobody has to do of a section that does not count: the reader has taken it by itself, and `scope.txt` says why it is left out.
const NOT_COUNTED: &str = "a section that does not count";

/// What an operation waits for that steps call and nothing defines, and how that begins of one that another text defines, whose lane writes it.
const UNDEFINED: &str = "an operation that nothing defines";
const ELSEWHERE: &str = "a definition of another text: ";

/// What a definition waits for whose words mean a field that nothing gives: no text says that something has it, no step sets it and no Record is made with it, and the host has none.
const UNGIVEN: &str = "something that gives the field";

/// What a member of an interface waits for where some of its steps are not written: its getter, its setter, or what it does.
const STEPS: &str = "the steps of a member";

/// How what a unit waits for begins whose operation nothing calls: the definition whose steps have to stands behind it.
const CALLER: &str = "a caller: ";

/// How many letters of a unit stand under its mark.
const SHOWN: usize = 72;

const HEAD_OF_MARKS: &str = "\
# What makes true what this text says outside of its lists of steps: a unit with its mark, and under it how its words begin
# (docs/notation.md, \"Sentences outside the lists\"). `notation web mark` writes the words, and `gen --check` compares them.
";

const HEAD_OF_READINGS: &str = "\
# Who has read what this text says and what it is read as, beside the one who wrote it: the unit, a number for both, and the lane.
# `notation web agree <lane> <text> <unit> …` writes it. When a number changes, somebody has to read the unit again.
";

/// A unit, and what it is read as.
pub struct Read {
    pub unit: Unit,
    /// What a second agent reads beside its words: the steps of an entry, a mark with the Lean that it names, or what the words mean.
    pub as_: String,
    /// What the steps of its entries call, and the operations that these define.
    called: BTreeSet<Name>,
    defines: BTreeSet<String>,
    /// What `readings.txt` calls it, and its number there.
    name: String,
    number: u64,
}

/// What some texts say and what is known about them.
pub struct Outside<'a> {
    library: &'a Library<'a>,
    words: Arc<Vocabulary>,
    known: Known,
    names: Names<'a>,
    /// The wordings that somebody has read, in whichever text.
    read: OnceLock<BTreeSet<u64>>,
    /// The words that mean several things, in all texts together.
    several: BTreeSet<String>,
    /// The sections that do not count, of all texts.
    scope: Scope,
    /// The names of the fields that something gives.
    given: BTreeSet<Interned>,
    /// The members that nobody has written the steps of, each with their names, by the definition that its name leads to.
    without_steps: OnceLock<BTreeMap<String, BTreeSet<String>>>,
    root: PathBuf,
    /// Whether the units are only counted, perhaps those of another commit, whose marks this reader can find under other names: a mark that does not fit marks nothing then, and is named.
    /// Everybody else is told, and `gen --check` refuses it.
    is_counting: bool,
    /// Whether somebody writes marks now: a number at a step can be about the mark that its sentence gets.
    is_marking: std::sync::atomic::AtomicBool,
}

/// The words of a unit with single spaces.
fn on_a_line(says: &str) -> String {
    says.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// How the words of a unit begin.
fn beginning(says: &str) -> String {
    let says = on_a_line(says);
    let mut out = String::new();
    for word in says.split(' ') {
        if out.len() + word.len() > SHOWN && !out.is_empty() {
            break;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out += word;
    }
    out
}

/// What stands under the mark of a unit in the place of its words, where those may not be here.
fn number_in_their_place(says: &str) -> String {
    format!("#{:016x}", marks::number_of(&on_a_line(says)))
}

/// Whether the words of a unit are what stands under its mark: their beginning, or their number.
fn are_its_words(says: &str, under: &str) -> bool {
    on_a_line(says).starts_with(under) || number_in_their_place(says) == under
}

/// The marks of a text, by unit, each with the beginning of its words.
pub fn marks_of(web: &Web) -> Result<BTreeMap<String, (String, String)>> {
    let path = web.data.join("marks.txt");
    let mut out = BTreeMap::new();
    let mut last: Option<(String, String)> = None;
    if !path.is_file() {
        return Ok(out);
    }
    for line in edition::read(&path)?.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
        match (line.strip_prefix("  "), last.take()) {
            (Some(words), Some((unit, mark))) => {
                ensure!(
                    out.insert(unit.clone(), (mark, words.to_string())).is_none(),
                    "{}: {unit} has two marks",
                    path.display()
                );
            }
            (None, None) => {
                let (unit, mark) = line
                    .split_once(' ')
                    .with_context(|| format!("{}: not a unit with its mark: {line}", path.display()))?;
                last = Some((unit.to_string(), mark.to_string()));
            }
            _ => bail!("{}: a unit with its mark and its words are two lines: {line}", path.display()),
        }
    }
    ensure!(last.is_none(), "{}: the last mark has no words under it", path.display());
    Ok(out)
}

fn write_marks(web: &Web, marks: &BTreeMap<String, (String, String)>, order: &[Read]) -> Result<()> {
    let mut out = HEAD_OF_MARKS.to_string();
    for read in order {
        if let Some((mark, words)) = marks.get(&read.unit.unit) {
            out += &format!("{} {mark}\n  {words}\n", read.unit.unit);
        }
    }
    edition::write(&web.data.join("marks.txt"), &out)
}

/// Whether a text is what a sentence of the phrasebook says, in which `…` stands for any words.
fn is_said(text: &str, pattern: &str) -> bool {
    match pattern.split_once('…') {
        None => text == pattern,
        Some((start, rest)) => {
            let Some(text) = text.strip_prefix(start) else { return false };
            let ends = text.char_indices().map(|(i, _)| i).chain([text.len()]);
            ends.into_iter().any(|i| is_said(&text[i..], rest))
        }
    }
}

/// What a definition means, in the words of `[definitions]`.
fn says(meaning: &Meaning) -> String {
    let params = |op: &crate::vocabulary::Operation| {
        let one = |param: &crate::vocabulary::Param| {
            format!("{}{}", if param.optional { "optional " } else { "" }, param.alias)
        };
        format!(
            "{}({}){}",
            op.name,
            op.params.iter().map(one).collect::<Vec<_>>().join(", "),
            if op.throws { " throw" } else { "" }
        )
    };
    match meaning {
        Meaning::Operation(op) => format!("operation {}", params(op)),
        Meaning::Condition(op) => format!("condition {}", params(op)),
        Meaning::Member(name) => format!("field {name}"),
        Meaning::Entry(name) => format!("entry {name}"),
        Meaning::Called(name) => format!("called {name}"),
        Meaning::Value(value) => format!("value {}", print::expr(value)),
        Meaning::Interface(name) => format!("interface {name}"),
        Meaning::Thing(name) => format!("thing {name}"),
        Meaning::Element(name) => format!("element {name}"),
        Meaning::Attribute(name) => format!("attribute {name}"),
        Meaning::Kind(name) => format!("kind {name}"),
    }
}

/// The items of the lists that have no steps, which ask for something as other sentences do: “PNG editors shall terminate on …”. In front of them is what
/// introduces the list, `hats/1/intro`: it can ask for something too, and is in no other unit.
pub fn items_without_steps(web: &Web, page: &Standard) -> Vec<(Unit, Text)> {
    let mut out = Vec::new();
    let mut introduced = BTreeSet::new();
    for listed in page.lists().iter().filter(|listed| web.has_no_steps(listed)) {
        let mut items = Vec::new();
        texts_of(&listed.algorithm.steps, &mut items);
        // A list right under a heading has that one's words for its own, and several lists can come after one paragraph. The same words under another heading are
        // about something else.
        let intro = &listed.algorithm.intro;
        let section = listed.under.last().cloned().unwrap_or_default();
        let has_its_own = **intro != *listed.title && introduced.insert((section, intro.to_string()));
        let intro = has_its_own.then(|| ("intro".to_string(), intro.clone()));
        let items = items.into_iter().enumerate().map(|(i, item)| (format!("item-{}", i + 1), item));
        for (name, item) in intro.into_iter().chain(items) {
            let asks = sentences(&item).iter().any(|sentence| coverage::asks(sentence));
            let (kind, waits) = if asks { ("requirement", SENTENCE) } else { ("prose", PROSE) };
            let unit = Unit {
                text: web.name.clone(),
                unit: format!("{}/{name}", listed.id),
                kind,
                waits: BTreeSet::from([waits.to_string()]),
                uses: BTreeSet::new(),
                // In a section that says that it is informative, a mark can say what does it all the same.
                excluded: listed.aside,
                under: listed.under.clone(),
                subsystem: subsystem(&web.name, &listed.under),
                page: listed.page.clone().into(),
                says: item.to_string(),
                mark: None,
            };
            out.push((unit, item));
        }
    }
    out
}

/// The ids of the definitions in a paragraph that introduce no list of steps.
fn own_ids<'p>(introduced: &BTreeSet<&str>, other: &'p Other) -> Vec<&'p String> {
    other.ids.iter().filter(|id| !introduced.contains(id.as_str())).collect()
}

/// The paragraphs that an entry with a sentence quotes, by their places in what the page says (`Standard::said`). They are where the entry says: around its id, or under the
/// heading that has it. The same words elsewhere are no quotation: `me` is a part of nearly every sentence, and what one element's `width` does is not what another's does.
pub fn quoted_by(page: &Standard, entry: &Entry) -> BTreeSet<usize> {
    if !matches!(entry.source, Source::Prose | Source::Open) {
        return BTreeSet::new();
    }
    let id = &entry.clause.id;
    let around = page.places(id).into_iter().filter(|at| {
        let words = on_a_line(&page.said()[*at].text);
        words.contains(&entry.words) || entry.words.contains(&words)
    });
    let under = page
        .said()
        .iter()
        .enumerate()
        .filter(|(_, other)| other.heading == *id && on_a_line(&other.text).contains(&entry.words));
    around.chain(under.map(|(at, _)| at)).collect()
}

/// The operations that some entries define.
pub fn operations<'e>(entries: impl IntoIterator<Item = &'e Entry>) -> BTreeSet<String> {
    let items = entries.into_iter().flat_map(|entry| &entry.clause.items);
    let name = |item: &Item| match item {
        Item::Algorithm(header, _) => Some(header.name.clone()),
        _ => None,
    };
    items.filter_map(name).collect()
}

/// The ids of the lists of steps, with and without the number of a list that shares its id.
fn introduced(page: &Standard) -> BTreeSet<&str> {
    let ids = page.lists().iter().map(|listed| listed.id.as_str());
    ids.flat_map(|id| [id.split('+').next().unwrap_or_default(), id]).collect()
}

/// What stands outside of the lists of steps, but for what introduces one, which belongs to it; each with its place in what the page says.
fn outside_of_lists(page: &Standard) -> impl Iterator<Item = (usize, &Other)> {
    let intros: BTreeSet<&str> = page.lists().iter().map(|listed| &*listed.algorithm.intro).collect();
    page.said().iter().enumerate().filter(move |(_, other)| !intros.contains(&*other.text))
}

/// The unit that an entry with a sentence is about: the paragraph that it quotes, or the definition or the list of steps with its id.
pub fn unit_of(page: &Standard, entry: &Entry) -> String {
    let quoted = quoted_by(page, entry).first().and_then(|at| page.said()[*at].name.clone());
    quoted.unwrap_or_else(|| entry.clause.id.split('#').next().unwrap_or_default().to_string())
}

impl<'a> Outside<'a> {
    pub fn new(
        library: &'a Library<'a>,
        root: &Path,
        inputs: BTreeMap<String, known::Input>,
    ) -> Result<Outside<'a>> {
        // Five things that need nothing of each other.
        let (words, known, names, several, given) = std::thread::scope(|scope| {
            let known = scope.spawn(|| Known::of_the_project(root, inputs));
            let names = scope.spawn(|| Names::of(library, root));
            let several = scope.spawn(|| several(library));
            let given = scope.spawn(|| fields::given(library, root));
            let words = vocabulary(library);
            fn of<T>(one: std::thread::ScopedJoinHandle<'_, Result<T>>) -> Result<T> {
                one.join().expect("no thread ends early")
            }
            anyhow::Ok((words?, of(known)?, of(names)?, of(several)?, of(given)?))
        })?;
        let scope = units::scope::of_a_tree(root)?;
        Ok(Outside {
            library,
            words,
            known,
            names,
            read: OnceLock::new(),
            several,
            scope,
            given,
            without_steps: OnceLock::new(),
            root: root.to_path_buf(),
            is_counting: false,
            is_marking: std::sync::atomic::AtomicBool::new(false),
        })
    }

    /// The members without steps, for whoever counts units. They need the page of every text.
    fn without_steps(&self) -> Result<&BTreeMap<String, BTreeSet<String>>> {
        if let Some(known) = self.without_steps.get() {
            return Ok(known);
        }
        let found = declared::without_steps(self.library, &self.root)?;
        Ok(self.without_steps.get_or_init(|| found))
    }

    /// The wordings that a second agent has read: by themselves, or in an algorithm that it has read whole.
    fn read_wordings(&self) -> Result<&BTreeSet<u64>> {
        if let Some(read) = self.read.get() {
            return Ok(read);
        }
        let mut found = BTreeSet::new();
        for web in self.library.webs.iter().filter(|web| web.data.join("readings.txt").is_file()) {
            let readings = Readings::at(&web.data)?;
            found.extend(readings.numbers(WORDING));
            let (sections, corrections) = (web.sections()?, web.corrections()?);
            let entries = sections.iter().flat_map(|section| &section.entries);
            let mut by_id: BTreeMap<&str, &Entry> = BTreeMap::new();
            for entry in entries.filter(|entry| entry.source == Source::Clause) {
                by_id.entry(&entry.clause.id).or_insert(entry);
            }
            let read = in_parallel(web.standard()?.lists(), |listed| -> Result<Vec<u64>> {
                let Some(entry) = by_id.get(listed.id.as_str()) else { return Ok(vec![]) };
                if !readings.has(&listed.id, number_of_a_list(listed, entry, &corrections)) {
                    return Ok(vec![]);
                }
                let mut back = back::Back::default();
                back.entry(web, &self.words, entry)?;
                let claims = back.dictionary.claims(&web.name);
                Ok(claims.iter().filter(|claim| self.holds_alone(claim)).map(|claim| claim.number).collect())
            });
            for numbers in read {
                found.extend(numbers?);
            }
        }
        Ok(self.read.get_or_init(|| found))
    }

    /// Whether a wording says all of what a sentence with it means, so that whoever has read it has read it everywhere. Words that mean something else in
    /// another place, and a meaning with a name that the words do not have, are right or wrong by what is around them.
    fn holds_alone(&self, claim: &Claim) -> bool {
        !claim.names_more && !self.several.contains(&claim.words)
    }

    /// What is still to be read of an algorithm that is printed back whole: its wordings, the sentences whose wordings do not say everything, and its
    /// header where the phrasebook has it.
    fn unread_of(
        &self,
        web: &Web,
        listed: &Listed,
        entry: &Entry,
        readings: &Readings,
    ) -> Result<Option<Unread>> {
        let mut back = back::Back::default();
        back.entry(web, &self.words, entry)?;
        if !back.is_whole() || back.same == 0 {
            return Ok(None);
        }
        let read = self.read_wordings()?;
        let whole = number_of_a_list(listed, entry, &[]);
        let (mut wordings, mut places) = (Vec::new(), Vec::new());
        // How many sentences of a step there have been: the second one of step 2 is `2/2`.
        let mut so_far: BTreeMap<(String, String), usize> = BTreeMap::new();
        for sentence in back.sentences {
            let nth = so_far.entry((sentence.of.clone(), sentence.place.clone())).or_default();
            *nth += 1;
            let nth = if *nth == 1 { String::new() } else { format!("/{nth}") };
            let claims = sentence.dictionary.claims(&web.name);
            let (alone, more): (Vec<Claim>, Vec<Claim>) =
                claims.into_iter().partition(|claim| self.holds_alone(claim));
            let example = (format!("{} {}", sentence.of, sentence.place), sentence.words.clone());
            wordings.extend(
                alone
                    .into_iter()
                    .filter(|claim| !read.contains(&claim.number))
                    .map(|claim| (claim, example.clone())),
            );
            // What is around it is all of the algorithm: when that changes, the sentence is read again.
            let line = format!("{PLACE}{}#{}{nth}", sentence.of, sentence.place);
            let number = marks::number_of(&format!("{whole:x}\n{}\n{}", sentence.words, sentence.line));
            if !more.is_empty() && !readings.has(&line, number) {
                places.push(Place { line, number, words: sentence.words, step: sentence.line });
            }
        }
        let header = by_hand(web, entry).filter(|(name, _, number)| !readings.has(name, *number));
        let Some(Item::Algorithm(own, _)) = entry.clause.items.first() else { return Ok(None) };
        let shown = format!("{}: {}", entry.clause.id, own.name);
        Ok(Some(Unread { unit: entry.clause.id.clone(), shown, wordings, places, header }))
    }

    /// The helpers of a text, by their names.
    fn helpers(&self, web: &Web) -> impl Iterator<Item = (&String, &Helper)> {
        self.names.helpers.iter().filter(|(_, helper)| helper.text == web.name)
    }

    /// What a unit rests on by what its entries call, whether its words link to it or not, and what it waits for besides its own reader.
    fn rests_on(&self, read: &mut Read) {
        let own = format!("{}:{}", read.unit.text, read.unit.unit);
        let rests = self.names.under(&read.called);
        read.unit.uses.extend(rests.uses.into_iter().filter(|used| *used != own));
        if read.unit.excluded.is_none() {
            let waits = [(rests.is_unread, HELPER), (rests.leaves_out, LEFT_OUT_THERE)];
            read.unit.waits.extend(waits.into_iter().filter(|(is, _)| *is).map(|(_, what)| what.to_string()));
        }
    }

    /// The units of a text, in its order: first its lists of steps, and then what stands outside of them.
    pub fn units(&self, web: &Web) -> Result<Vec<Read>> {
        let page = web.standard()?;
        let entries: Vec<Entry> = web.sections()?.into_iter().flat_map(|section| section.entries).collect();
        let by_id: BTreeMap<&str, &Entry> = entries
            .iter()
            .filter(|e| e.source == Source::Clause)
            .map(|e| (e.clause.id.as_str(), e))
            .collect();
        let lists: Vec<&Listed> = page.lists().iter().collect();
        let corrections = web.corrections()?;
        self.read_wordings()?;
        let readings = Readings::at(&web.data)?;
        let mut out = Vec::new();
        for read in in_parallel(&lists, |listed| -> Result<Read> {
            let entry = by_id.get(listed.id.as_str()).copied();
            let mut read = self.of_a_list(web, listed, entry, &corrections);
            // One with a correction is read whole.
            let is_corrected = corrections.iter().any(|correction| correction.is_about(&listed.id));
            if let Some(entry) = entry.filter(|_| {
                !is_corrected && read.unit.waits.contains(SECOND) && !readings.has(&read.name, read.number)
            }) && let Some(unread) = self.unread_of(web, listed, entry, &readings)?
            {
                read.unit.waits.clear();
                if !unread.is_none() {
                    read.unit.waits.insert(WORDINGS.to_string());
                }
            }
            Ok(read)
        }) {
            out.push(read?);
        }
        let listed = out.iter().map(|read| read.unit.unit.clone()).collect();
        // A sub-project's library can do what a list says: then its mark names the Lean, as that of any other sentence does.
        if entries.is_empty() {
            let marked = marks_of(web)?;
            let known = self.known.with(BTreeMap::new(), &web.book, |_| false);
            for read in &mut out {
                let Some((mark, begins)) = marked.get(&read.unit.unit) else { continue };
                let says = on_a_line(&read.unit.says);
                ensure!(
                    are_its_words(&says, begins),
                    "{}: the words of {} are others: {}",
                    web.data.join("marks.txt").display(),
                    read.unit.unit,
                    beginning(&says)
                );
                let all = marks(mark).with_context(|| format!("{}: {}", web.name, read.unit.unit))?;
                let is_lean = matches!(all[..], [marks::Mark::Lean(_)]);
                ensure!(
                    is_lean,
                    "{}: the list {} is done by Lean and nothing else",
                    web.name,
                    read.unit.unit
                );
                known
                    .check(&all, "")
                    .with_context(|| format!("{}: the mark of {}", web.name, read.unit.unit))?;
                let own = std::iter::once(mark.as_str()).chain(known.lean_of(&all));
                read.as_ = own.collect::<Vec<_>>().join("\n");
                read.number = known.number(&says, mark, &all);
                read.unit.mark = Some(mark.clone());
                let is_held =
                    readings.had(&read.name, read.number) || known.hold(&all, &says, &read.unit.unit);
                read.unit.waits = BTreeSet::from([marks::second(&all, is_held).to_string()]);
            }
        }
        out.extend(self.of_others(web, page, (&entries, &corrections), &listed, &readings)?);
        // Who has read which.
        for read in &mut out {
            // The reader knows a definition or a block of IDL before anything of its text is Lean. Nobody has written it for that.
            if entries.is_empty() && read.unit.mark.is_none() && read.unit.waits.contains(SECOND) {
                read.unit.waits = BTreeSet::from([UNWRITTEN.to_string()]);
            }
            if read.unit.waits.len() == 1 && read.unit.is_unread() && readings.has(&read.name, read.number) {
                read.unit.waits.clear();
                let own = read.unit.mark.as_deref().map(marks).transpose()?.unwrap_or_default();
                read.unit.excluded = read.unit.excluded.or(marks::nothing(&own));
            }
            self.rests_on(read);
            // What nothing calls does nothing yet, whoever has read it.
            let loose = web.book.callers.iter().filter(|(name, _)| read.defines.contains(name));
            let waits = loose.map(|(_, by)| format!("{CALLER}{by}"));
            read.unit.waits.extend(waits.filter(|_| read.unit.excluded.is_none()));
        }
        let page = out.first().map(|read| read.unit.page.clone()).unwrap_or_default();
        // A text of which nothing is written waits for that.
        if !entries.is_empty() {
            let of_members = self.of_members(web, &mut out, &page)?;
            out.extend(of_members);
        }
        out.extend(self.of_missing(web, page));
        Ok(out)
    }

    /// The members of the interfaces that a text declares and whose steps nobody has written (spec 020 FR1). The definition that a member's name leads to waits for them, whoever has read it: its
    /// words are no steps. Where that is no unit, because it only stands in the IDL, each algorithm is one, as an operation is that steps call and nothing defines: a program calls it.
    fn of_members(&self, web: &Web, out: &mut [Read], page: &Path) -> Result<Vec<Read>> {
        let own = format!("{}#", web.name);
        let without = self.without_steps()?.iter();
        let mut left: BTreeMap<&str, &BTreeSet<String>> =
            without.filter_map(|(link, names)| Some((link.strip_prefix(&own)?, names))).collect();
        for read in out {
            let id = read.unit.unit.split('+').next().unwrap_or_default();
            if left.remove(id).is_some() && read.unit.excluded.is_none() {
                read.unit.waits.insert(STEPS.to_string());
            }
        }
        let names: BTreeSet<&String> = left.into_values().flatten().collect();
        let of_one = |name: &String| {
            let home = declared::OF_ALL.iter().find(|(own, _)| own == name).map(|(_, home)| *home);
            let home = home.filter(|home| !home.starts_with(&own));
            let waits = home.map_or_else(|| UNDEFINED.to_string(), |home| format!("{ELSEWHERE}{home}"));
            nothing_defines(web, name.clone(), waits, "a program calls it by the IDL".to_string(), page)
        };
        Ok(names.into_iter().map(of_one).collect())
    }

    /// The operations that the steps call and nothing defines, each a unit in the first text that calls it, or in the one that declares it for the host: nobody can finish a text
    /// whose steps stop there, and the unit that calls one may be read and done. One that another text of ours defines waits for that text. `page` is a file of the text, for they
    /// are in none.
    fn of_missing(&self, web: &Web, page: PathBuf) -> Vec<Read> {
        let of_one = |(name, callers): (String, BTreeSet<&str>)| {
            // The words of a definition say which operation it is.
            let home = self.words.defining(&name).filter(|target| {
                let text = target.split('#').next().unwrap_or_default();
                text != web.name && self.library.webs.iter().any(|other| other.name == text)
            });
            let waits = home.map_or_else(|| UNDEFINED.to_string(), |target| format!("{ELSEWHERE}{target}"));
            let says = format!("{} calls it", callers.into_iter().collect::<Vec<_>>().join(", "));
            nothing_defines(web, name, waits, says, &page)
        };
        self.names.missing_here(&web.name).into_iter().map(of_one).collect()
    }

    /// The unit of a list of steps, whose entry is read step by step from its words.
    fn of_a_list(
        &self,
        web: &Web,
        listed: &Listed,
        entry: Option<&Entry>,
        corrections: &[Correction],
    ) -> Read {
        let words = &*self.words;
        let excluded = self.library.excluded(web, listed);
        let mut waits_for = BTreeSet::new();
        match entry.map(|entry| entry.clause.items.as_slice()) {
            _ if excluded.is_some() => {}
            Some([Item::Algorithm(header, lines)]) => {
                waits(
                    web.language(words).of(own_of(header).as_ref()),
                    &listed.algorithm.steps,
                    lines,
                    &mut waits_for,
                );
            }
            _ => {
                waits_for.insert("an entry".to_string());
            }
        }
        if waits_for.is_empty() {
            waits_for.insert(SECOND.to_string());
        }
        let mut said = Vec::new();
        texts_of(&listed.algorithm.steps, &mut said);
        let (says, as_) = shown(listed, entry, corrections);
        let unit = Unit {
            text: web.name.clone(),
            unit: listed.id.clone(),
            kind: "algorithm",
            waits: waits_for,
            uses: self.names.linked(words, &web.name, &said),
            excluded,
            under: listed.under.clone(),
            subsystem: subsystem(&web.name, &listed.under),
            page: listed.page.clone().into(),
            says,
            mark: None,
        };
        let called = entry.map(|entry| self.names.called_by(&web.name, entry)).unwrap_or_default();
        Read {
            name: unit.unit.clone(),
            number: marks::number_of(&format!("{}\n{as_}", on_a_line(&unit.says))),
            unit,
            as_,
            called,
            defines: operations(entry),
        }
    }

    /// The units outside of the lists.
    fn of_others(
        &self,
        web: &Web,
        page: &Standard,
        (entries, corrections): (&[Entry], &[Correction]),
        lists: &BTreeSet<String>,
        readings: &Readings,
    ) -> Result<Vec<Read>> {
        let name = &web.name;
        let introduced = introduced(page);
        let mut marked = marks_of(web)?;
        if entries.is_empty() {
            marked.retain(|unit, _| !lists.contains(unit));
        }
        let is_named =
            |other: &&Web| marked.values().any(|(mark, _)| mark.contains(&format!("text {}#", other.name)));
        let others_named: Vec<&Web> = self.library.webs.iter().filter(is_named).collect();
        let mut out: Vec<Read> = Vec::new();
        let mut counts: BTreeMap<(String, &'static str), usize> = BTreeMap::new();
        let mut number_under = |heading: &str, kind: &'static str| {
            let n = counts.entry((heading.to_string(), kind)).or_default();
            *n += 1;
            *n
        };
        // The units with what each is about: the id of a definition, or nothing; and with its place in what the page says.
        let mut found: Vec<(Unit, Option<String>, Text, Option<usize>)> = Vec::new();
        let mut ids: BTreeMap<String, String> = page.numbers();
        // What the grammars of all texts of CSS say stands beside one of them.
        if web.name == grammars::TEXT {
            ids.insert(grammars::TABLE.to_string(), grammars::TABLE.to_string());
        }
        found.extend(items_without_steps(web, page).into_iter().map(|(unit, item)| (unit, None, item, None)));
        let is_called =
            |other: &Other| other.ids.iter().any(|id| self.library.called.contains(&format!("{name}#{id}")));
        for (at, other) in outside_of_lists(page) {
            // Something in a section that is informative, or an index, unless what is to be done calls it.
            let excluded = other.aside.filter(|_| !is_called(other));
            let one = |unit: String, kind: &'static str, waits: &str| Unit {
                text: name.clone(),
                unit,
                kind,
                waits: BTreeSet::from([waits.to_string()]),
                uses: BTreeSet::new(),
                excluded,
                under: other.under.clone(),
                subsystem: subsystem(name, &other.under),
                page: other.page.clone().into(),
                says: other.text.to_string(),
                mark: None,
            };
            let mut numbered = |kind: &'static str, waits: &str| {
                let n = number_under(&other.heading, kind);
                let unit = one(format!("{}/{kind}-{n}", other.heading), kind, waits);
                (unit, None, other.text.clone(), Some(at))
            };
            let asks = sentences(&other.text).iter().any(|sentence| coverage::asks(sentence));
            match other.kind {
                OtherKind::Idl => {
                    let is_read = Idl::default().add_text(&other.text).is_ok();
                    found.push(numbered(
                        "structure",
                        if is_read { SECOND } else { "IDL in the syntax of its time" },
                    ));
                }
                OtherKind::Production => {
                    // `gen` takes those of a grammar that it knows from the page itself, and compares each block with the whole.
                    let waits = if web.has_grammar() { SECOND } else { "a production of another grammar" };
                    found.push(numbered("production", waits))
                }
                OtherKind::Property => {
                    found.push(numbered("structure", "the table of a property or an element"))
                }
                OtherKind::Table => found.push(numbered("table", "a table")),
                OtherKind::Css => found.push(numbered("data", "a style sheet")),
                OtherKind::Code => {
                    // That a block only shows something is in `aside`.
                    found.push(numbered("data", "a block of code"))
                }
                OtherKind::Paragraph => {
                    if let Some(name) = &other.name {
                        let (kind, waits) = if asks { ("requirement", SENTENCE) } else { ("prose", PROSE) };
                        found.push((one(name.clone(), kind, waits), None, other.text.clone(), Some(at)));
                    }
                    for id in own_ids(&introduced, other) {
                        // Two definitions in one heading have the heading's id.
                        let n = number_under(id, "definition");
                        let unit = if n == 1 { id.clone() } else { format!("{id}+{n}") };
                        let mut unit = one(unit, "definition", "");
                        // Its paragraph can ask for something beside the names.
                        if !asks && whatwg::is_defined_elsewhere(&other.text, id) && !is_called(other) {
                            unit.excluded = unit.excluded.or(Some(coverage::ELSEWHERE));
                        }
                        found.push((unit, Some(id.clone()), other.text.clone(), Some(at)));
                    }
                }
            }
        }
        // No word of a page is passed over without a unit that says so.
        for Lost { heading, page, words } in page.lost() {
            let unit = Unit {
                text: name.clone(),
                unit: format!("{heading}/lost-{}", number_under(&heading, "lost")),
                kind: "prose",
                waits: BTreeSet::from([coverage::LOST.to_string()]),
                uses: BTreeSet::new(),
                excluded: None,
                under: vec![heading.clone()],
                subsystem: None,
                page: page.into(),
                says: words,
                mark: None,
            };
            found.push((unit, None, Text::default(), None));
        }
        let number_of = |unit: &Unit| {
            ids.get(unit.unit.split('/').next().unwrap_or_default()).cloned().unwrap_or_default()
        };
        let units: Vec<(String, String)> =
            found.iter().map(|(unit, ..)| (unit.unit.clone(), number_of(unit))).collect();
        ids.extend(units);
        ids.extend(lists.iter().map(|id| (id.clone(), String::new())));
        let forms = tables::forms(web, page).with_context(|| format!("in {name}"))?;
        ids.extend(forms.tables.keys().map(|table| (table.clone(), String::new())));
        ids.extend(self.helpers(web).map(|(name, _)| (Helper::line(name), String::new())));
        let title = web.title.rsplit_once(", ").map_or(web.title.as_str(), |(title, _)| title);
        let known = self.known.with(ids, &web.book, |heading| heading == title);
        let quoted: Vec<BTreeSet<usize>> = entries.iter().map(|entry| quoted_by(page, entry)).collect();
        // A mark can name the sentence of an entry where a heading has several.
        let unit_at: BTreeMap<usize, &str> =
            found.iter().filter_map(|(unit, _, _, at)| Some(((*at)?, unit.unit.as_str()))).collect();
        let quoting = entries.iter().zip(&quoted).filter_map(|(entry, quoted)| {
            let unit = quoted.iter().find_map(|at| unit_at.get(at))?;
            Some((super::numbered::line_of(entry), unit.to_string()))
        });
        let numbered = Numbered::of(web, others_named.into_iter(), &quoting.collect())?;
        if !self.is_counting && !self.is_marking.load(std::sync::atomic::Ordering::Relaxed) {
            let of = |unit: &str| marked.get(unit).map(|(mark, _)| marks(mark)).transpose();
            numbered.check(of).with_context(|| format!("in the notation of {name}"))?;
        }
        let idl = all_idl(self.library)?;
        let is_an_attribute =
            |id: &str| matches!(idl.said.get(&format!("{name}#{id}")), Some(idl::Said::Field(_)));
        let mut others: Vec<String> = Vec::new();
        for (mut unit, id, text, at) in found {
            let words = on_a_line(&unit.says);
            // A term or a title says nothing but what it introduces, unless it asks for something, has a meaning or an entry, or is what steps ask for.
            let introduces = at
                .map(|at| &page.said()[at])
                .filter(|other| unit.kind != "requirement" && !is_called(other))
                .and_then(|other| other.introduces);
            // The entries that quote it: that of the definition, or those with its words.
            let quotes = |(entry, quoted): &(&Entry, &BTreeSet<usize>)| {
                // “The ⟦`x`⟧ setter steps are to …” has no definition of its own, and its entry has the id of the sentence.
                let is_of_it =
                    id.as_ref().is_some_and(|id| entry.clause.id.split(['#', '+']).next() == Some(id))
                        || entry.clause.id == unit.unit;
                match entry.source {
                    // The steps of an entry with the words of a sentence are the rest of the sentence.
                    Source::Clause => is_of_it && !lists.contains(&entry.clause.id),
                    Source::Prose | Source::Open => is_of_it || at.is_some_and(|at| quoted.contains(&at)),
                    Source::Own | Source::Helper | Source::Data => false,
                }
            };
            let quoting: Vec<&Entry> =
                entries.iter().zip(&quoted).filter(quotes).map(|(entry, _)| entry).collect();
            // Its section says why nobody has to read it, unless somebody has marked or transcribed it all the same.
            if unit.excluded.is_some_and(|why| why != coverage::CODE)
                && !marked.contains_key(&unit.unit)
                && quoting.is_empty()
            {
                let (name, number) = (unit.unit.clone(), marks::number_of(&words));
                unit.waits.clear();
                let (called, defines) = Default::default();
                out.push(Read { unit, as_: String::new(), name, number, called, defines });
                continue;
            }
            unit.excluded = unit.excluded.filter(|why| *why == coverage::CODE);
            let own = marked.remove(&unit.unit);
            let heading = unit.unit.split('/').next().unwrap_or_default();
            let own = own.filter(|(mark, begins)| {
                // A mark can name a unit that has another name to this reader, too.
                let names_what_is_there = || marks(mark).and_then(|all| known.check(&all, heading)).is_ok();
                let fits = !self.is_counting || are_its_words(&words, begins) && names_what_is_there();
                if !fits {
                    others.push(unit.unit.clone());
                }
                fits
            });
            let general = web
                .book
                .sentences
                .iter()
                .find(|(_, pattern)| is_said(&words, pattern))
                .filter(|_| own.is_none() && id.is_none());
            let (mark, name, says) = match (&own, general) {
                (Some((mark, begins)), _) => {
                    ensure!(
                        are_its_words(&words, begins),
                        "{}: the words of {} are others: {}",
                        web.data.join("marks.txt").display(),
                        unit.unit,
                        beginning(&words)
                    );
                    (Some(mark.clone()), unit.unit.clone(), words.clone())
                }
                (None, Some((mark, pattern))) => {
                    (Some(mark.clone()), crate::clauses::name_of_sentence(pattern), pattern.clone())
                }
                _ => (None, unit.unit.clone(), words.clone()),
            };
            if let Some(mark) = mark {
                let all = marks(&mark).with_context(|| format!("{}: {}", web.name, unit.unit))?;
                known
                    .check(&all, unit.unit.split('/').next().unwrap_or_default())
                    .with_context(|| format!("{}: the mark of {}", web.name, unit.unit))?;
                let number = known.number(&says, &mark, &all);
                let is_held = readings.had(&name, number)
                    || numbered.holds(&unit.unit, &all)
                    || known.hold(&all, &says, &unit.unit);
                unit.waits = BTreeSet::from([marks::second(&all, is_held).to_string()]);
                // A helper that it names is read, too, like one that steps call.
                let mut called = BTreeSet::new();
                for one in &all {
                    match one {
                        marks::Mark::Steps(ids) | marks::Mark::Data(ids) => {
                            for id in ids {
                                match Helper::named(id) {
                                    Some(name) => drop(called.insert(name)),
                                    None => drop(unit.uses.insert(format!("{}:{id}", web.name))),
                                }
                            }
                        }
                        marks::Mark::Text(section) => {
                            unit.uses.insert(section.replacen('#', ":", 1));
                        }
                        _ => {}
                    }
                }
                let is_out = all
                    .iter()
                    .any(|one| matches!(one, marks::Mark::Reader | marks::Mark::Head | marks::Mark::Out(_)));
                if unit.kind == "prose" && !is_out {
                    unit.kind = "requirement";
                }
                let as_ =
                    std::iter::once(mark.as_str()).chain(known.lean_of(&all)).collect::<Vec<_>>().join("\n");
                unit.mark = Some(mark);
                out.push(Read { unit, as_, name, number, called, defines: BTreeSet::new() });
                continue;
            }
            let own = quoting;
            // Every sentence that asks for something has to be in one of them.
            let is_quoted = |sentence: &Text| {
                own.iter().any(|entry| {
                    entry.source == Source::Clause
                        || entry.words.contains(sentence.trim_end_matches('.'))
                        || sentence.contains(&entry.words)
                })
            };
            let is_open =
                sentences(&text).iter().any(|sentence| coverage::asks(sentence) && !is_quoted(sentence));
            let shown =
                |entry: &&Entry| show(std::slice::from_ref(*entry)) + &corrected_as(entry, corrections);
            let mut as_: Vec<String> = own.iter().map(shown).collect();
            let meaning = id.as_ref().and_then(|id| self.words.meaning(&format!("{}#{id}", web.name)));
            let waits = match (&meaning, unit.kind) {
                (_, "definition" | "requirement" | "prose" | "table" | "data") if !own.is_empty() => {
                    Some(SECOND)
                }
                (Some(Meaning::Operation(_) | Meaning::Condition(_) | Meaning::Kind(_)), _) => Some(READING),
                // What an attribute of the IDL is, its steps say.
                (Some(Meaning::Member(field)), _)
                    if !self.given.contains(field.as_str())
                        && !id.as_ref().is_some_and(|id| is_an_attribute(id)) =>
                {
                    Some(UNGIVEN)
                }
                (Some(_), _) => Some(SECOND),
                (None, "definition") => Some("a definition without a meaning here"),
                _ => None,
            };
            if let Some(waits) = waits {
                unit.waits =
                    BTreeSet::from([if waits == SECOND && is_open { SENTENCE } else { waits }.to_string()]);
            }
            if own.is_empty() && meaning.is_none() && introduces.is_some() {
                unit.excluded = introduces;
                unit.waits.clear();
            }
            if unit.kind == "prose" && !own.is_empty() {
                unit.kind = "requirement";
            }
            as_.extend(meaning.map(says_with_a_newline));
            // What stands in a table of a fixed form is a row there, or a part of one.
            if as_.is_empty()
                && let Some(rows) = tables::read_as(&forms, &text)
            {
                as_.push(rows);
                unit.excluded = unit.excluded.filter(|why| Some(*why) != introduces);
                unit.waits = BTreeSet::from([SECOND.to_string()]);
                if unit.kind == "prose" {
                    unit.kind = "requirement";
                }
            }
            if !own.is_empty() {
                let linked = self.names.linked(&self.words, &web.name, std::slice::from_ref(&text));
                unit.uses
                    .extend(linked.into_iter().filter(|used| *used != format!("{}:{}", web.name, unit.unit)));
            }
            let is_left_out = |entry: &&&Entry| match entry.clause.items.as_slice() {
                [Item::Algorithm(_, lines)] => leaves_out(lines),
                _ => false,
            };
            if own.iter().any(|entry| is_left_out(&entry)) {
                unit.waits.insert(LEFT_OUT_THERE.to_string());
            }
            // What the reader takes by itself in a section that does not count is nobody's work, and nobody has to read it.
            if own.is_empty() && self.scope.of(&web.name, &unit.unit, &unit.under, &[]).is_some() {
                unit.waits = BTreeSet::from([NOT_COUNTED.to_string()]);
            }
            let as_ = as_.join("\n");
            let called = own.iter().flat_map(|entry| self.names.called_by(&web.name, entry)).collect();
            let defines = operations(own.iter().copied());
            let number = marks::number_of(&format!("{words}\n{as_}"));
            out.push(Read { name, number, unit, as_, called, defines });
        }
        if self.is_counting {
            others.extend(std::mem::take(&mut marked).into_keys());
            if !others.is_empty() {
                eprintln!(
                    "{name}: {} marks are for other words, and count for nothing: {}",
                    others.len(),
                    others.join(", ")
                );
            }
        }
        ensure!(
            marked.is_empty(),
            "{} has marks for what is not there: {}",
            web.data.join("marks.txt").display(),
            marked.into_keys().collect::<Vec<_>>().join(", ")
        );
        Ok(out)
    }
}

/// The unit that an operation is which something calls and nothing defines.
fn nothing_defines(web: &Web, name: String, waits: String, says: String, page: &Path) -> Read {
    let unit = Unit {
        text: web.name.clone(),
        unit: format!("{}{name}", units::UNDEFINED),
        kind: "algorithm",
        waits: BTreeSet::from([waits]),
        uses: BTreeSet::new(),
        excluded: None,
        under: Vec::new(),
        subsystem: None,
        page: page.to_path_buf(),
        says,
        mark: None,
    };
    let (called, defines) = Default::default();
    Read { name: unit.unit.clone(), number: 0, unit, as_: String::new(), called, defines }
}

/// The words that mean several things, by the dictionaries of all texts.
fn several(library: &Library) -> Result<BTreeSet<String>> {
    let mut meanings: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for path in library.webs.iter().map(|web| web.data.join("dictionary.txt")).filter(|path| path.is_file()) {
        for (words, meaning) in Dictionary::meanings(&edition::read(&path)?) {
            meanings.entry(words.to_string()).or_default().insert(meaning.to_string());
        }
    }
    Ok(meanings.into_iter().filter(|(_, meanings)| meanings.len() > 1).map(|(words, _)| words).collect())
}

/// What nobody has read yet of an algorithm that is printed back whole.
struct Unread {
    unit: String,
    /// Its id and its name.
    shown: String,
    /// Each with the place and the words of the first sentence that has it.
    wordings: Vec<(Claim, (String, String))>,
    places: Vec<Place>,
    /// The line of `readings.txt`, the introduction with the header, and their number.
    header: Option<(String, String, u64)>,
}

/// A sentence that is read in its place, with its line of `readings.txt`.
struct Place {
    line: String,
    number: u64,
    words: String,
    step: String,
}

impl Unread {
    /// The lines of `readings.txt` that they have when they are read.
    fn lines(&self) -> impl Iterator<Item = (String, u64)> + '_ {
        let wordings =
            self.wordings.iter().map(|(claim, _)| (format!("{WORDING}{:016x}", claim.number), claim.number));
        let places = self.places.iter().map(|place| (place.line.clone(), place.number));
        wordings.chain(places).chain(self.header.iter().map(|(name, _, number)| (name.clone(), *number)))
    }

    fn is_none(&self) -> bool {
        self.lines().next().is_none()
    }
}

/// A header that is not made of the words that introduce the algorithm: the phrasebook has a line for it.
fn by_hand(web: &Web, entry: &Entry) -> Option<(String, String, u64)> {
    let id = &entry.clause.id;
    let line = web.book.definitions.iter().find(|(own, _)| own == id)?;
    let shown = format!("{}\n  {}\n", entry.words, line.1);
    let number = marks::number_of(&shown);
    Some((format!("{HEADER}{id}"), shown, number))
}

/// What a list says, and what its entry has.
fn shown(listed: &Listed, entry: Option<&Entry>, corrections: &[Correction]) -> (String, String) {
    let mut says = format!("{}\n", listed.algorithm.intro);
    whatwg::show(&listed.algorithm.steps, 1, &mut says);
    let as_ = entry.map_or_else(String::new, |entry| {
        file::show(std::slice::from_ref(&entry.clause)) + &corrected_as(entry, corrections)
    });
    (says, as_)
}

fn number_of_a_list(listed: &Listed, entry: &Entry, corrections: &[Correction]) -> u64 {
    let (says, as_) = shown(listed, Some(entry), corrections);
    marks::number_of(&format!("{}\n{as_}", on_a_line(&says)))
}

/// `web wordings <text>`: what a second agent reads of the algorithms that are printed back whole: each wording that nobody has read, once, with its
/// meaning and the first sentence that has it; the sentences whose wordings do not say everything, under their algorithms; and each header that the
/// phrasebook has.
pub fn wordings(outside: &Outside, web: &Web) -> Result<()> {
    let all = unread(outside, web)?;
    let mut seen = BTreeSet::new();
    for (claim, (place, sentence)) in all.iter().flat_map(|unread| &unread.wordings) {
        if seen.insert(claim.number) {
            let meaning =
                if claim.meaning.is_empty() { "it only explains something" } else { &claim.meaning };
            println!(
                "{}\n    ⟶ {meaning}\n    {place}: {sentence}\n    {WORDING}{:016x}\n",
                claim.words, claim.number
            );
        }
    }
    for unread in all.iter().filter(|unread| !unread.places.is_empty()) {
        println!("{}", unread.shown);
        unread
            .places
            .iter()
            .for_each(|place| println!("    {}\n      ⟶ {}\n      {}", place.words, place.step, place.line));
        println!();
    }
    let headers: Vec<_> = all.iter().filter_map(|unread| unread.header.as_ref()).collect();
    headers.iter().for_each(|(name, shown, _)| println!("{shown}    {name}\n"));
    let places: usize = all.iter().map(|unread| unread.places.len()).sum();
    println!(
        "{}: {} wordings, {places} sentences in their places and {} headers are to be read",
        web.name,
        seen.len(),
        headers.len()
    );
    Ok(())
}

fn unread(outside: &Outside, web: &Web) -> Result<Vec<Unread>> {
    let readings = Readings::at(&web.data)?;
    let waits: BTreeSet<String> = outside
        .units(web)?
        .into_iter()
        .filter(|read| read.unit.waits.contains(WORDINGS))
        .map(|read| read.unit.unit)
        .collect();
    let mut out = Vec::new();
    let page = web.standard()?;
    for entry in web.sections()?.iter().flat_map(|section| &section.entries) {
        let listed = page.lists().iter().find(|listed| listed.id == entry.clause.id);
        if let Some(listed) =
            listed.filter(|_| entry.source == Source::Clause && waits.contains(&entry.clause.id))
        {
            out.extend(outside.unread_of(web, listed, entry, &readings)?);
        }
    }
    Ok(out)
}

/// The corrections of an entry, for whoever reads what its steps are here.
fn corrected_as(entry: &Entry, corrections: &[Correction]) -> String {
    let own = corrections.iter().filter(|correction| correction.is_about(&entry.clause.id));
    own.map(|correction| format!("\n{}\n", correction.text)).collect()
}

fn says_with_a_newline(meaning: &Meaning) -> String {
    format!("{}\n", says(meaning))
}

/// The units of the texts with these names (spec 004 FR25).
pub fn units(versions: &Versions, names: &BTreeSet<&str>) -> Result<Vec<Unit>> {
    let library = to_the_end(Library::read_with_the_language(Path::new("."), versions)?);
    let mut outside = to_the_end(Outside::new(&library, Path::new("."), known::inputs(versions)?)?);
    outside.is_counting = true;
    let webs: Vec<&Web> =
        library.wanted(&[])?.into_iter().filter(|web| names.contains(web.name.as_str())).collect();
    outside.read_wordings()?;
    outside.without_steps()?;
    let of_each = in_parallel(&webs, |web| -> Result<(Vec<Unit>, Option<String>)> {
        let units = outside.units(web).with_context(|| format!("in {}", web.name))?;
        let readings = Readings::at(&web.data)?;
        let had = units.iter().filter(|read| readings.had(&read.name, read.number));
        let again: Vec<&str> = had.map(|read| read.unit.unit.as_str()).collect();
        let says = (!again.is_empty()).then(|| {
            format!(
                "{}: {} units are read otherwise since somebody read them: {}",
                web.name,
                again.len(),
                again.join(", ")
            )
        });
        Ok((units.into_iter().map(|read| read.unit).collect(), says))
    });
    let mut out = Vec::new();
    for units in of_each {
        let (units, says) = units?;
        says.iter().for_each(|says| eprintln!("{says}"));
        out.extend(units);
    }
    Ok(out)
}

/// The units of a text, each on a line behind the text's name: what it is, what it waits for, the headings that it is under, its mark and its words.
pub fn listed(outside: &Outside, web: &Web) -> Result<String> {
    let mut out = String::new();
    for Read { unit, .. } in outside.units(web)? {
        let waits: Vec<&str> = unit.waits.iter().map(String::as_str).collect();
        let state = unit.excluded.map_or_else(|| waits.join("; "), |why| format!("({why})"));
        let mark = unit.mark.as_deref().unwrap_or("-");
        out += &format!(
            "{}\t{}\t{}\t{state}\t{}\t{mark}\t{}\n",
            web.name,
            unit.unit,
            unit.kind,
            unit.under.join(" "),
            on_a_line(&unit.says)
        );
    }
    Ok(out)
}

/// `web units <text> [<unit> …]`: a line for each unit, with what it waits for, its mark and its words; for named ones, or those under a
/// heading, everything that a second agent reads. With it come the names that one of its units has.
pub fn units_shown<'n>(outside: &Outside, web: &Web, names: &[&'n str]) -> Result<(String, Vec<&'n str>)> {
    let mut out = String::new();
    let mut found = Vec::new();
    let mut is_shown = |unit: &str| {
        let of = names.iter().copied().filter(|name| is_asked(unit, &[name]));
        let before = found.len();
        found.extend(of);
        found.len() > before
    };
    let mut once = marks::Once::default();
    for read in outside.units(web)? {
        let Read { unit, as_, .. } = &read;
        let waits: Vec<&str> = unit.waits.iter().map(String::as_str).collect();
        let state = unit.excluded.map_or_else(|| waits.join("; "), |why| format!("({why})"));
        if names.is_empty() {
            out += &format!(
                "{}\t{}\t{state}\t{}\t{}\n",
                unit.unit,
                unit.kind,
                unit.mark.as_deref().unwrap_or("-"),
                on_a_line(&unit.says)
            );
        } else if is_shown(&unit.unit) {
            out += &format!(
                "== {} ({}): {state}\n{}\n{}\n\n",
                unit.unit,
                unit.kind,
                unit.says.trim_end(),
                once.show(as_.trim_end()).replace('\n', "\n    ").replacen("", "  → ", 1)
            );
        }
    }
    for (name, helper) in outside.helpers(web) {
        let (line, state) = (Helper::line(name), if helper.is_read { "" } else { SECOND });
        if names.is_empty() {
            let first = helper.shown.lines().next().unwrap_or_default();
            out += &format!("{line}\thelper\t{state}\t-\t{first}\n");
        } else if is_shown(&line) {
            out += &format!("== {line}: {state}\n{}\n\n", helper.shown.trim_end());
        }
    }
    Ok((out, found))
}

/// Whether a unit is named, or the heading that it is under.
fn is_asked(unit: &str, names: &[&str]) -> bool {
    names.iter().any(|name| unit == *name || unit.split('/').next() == Some(name))
}

/// `web mark <text> <file>`: marks as `marks.txt` has them, a unit with its mark and some of its first words in the next line, or `#` and the
/// number of all of them. One of the two has to be there, because the number of a unit is only its place. `-` in the place of the mark takes
/// one away. A text of which `marks.txt` has numbers is one whose words may not be here, so it gets no words, whatever the file has.
///
/// Many units have one mark, and most of these stand behind each other: `= <mark>` in a line, and under it, with two spaces in front, their names as
/// `web units` prints them today, `hats/prose-1..4` for the four of that kind from 1 on. Whoever writes such a list has just read the words there.
/// `== <mark>` is the same for units that have another mark, which a reader found wrong.
pub fn mark(outside: &Outside, web: &Web, lines: &str) -> Result<()> {
    outside.is_marking.store(true, std::sync::atomic::Ordering::Relaxed);
    let units = outside.units(web);
    outside.is_marking.store(false, std::sync::atomic::Ordering::Relaxed);
    let units = units?;
    let mut all = marks_of(web)?;
    let has_numbers = all.values().any(|(_, words)| words.starts_with('#'));
    let mut count = 0;
    let has_entries = web.sections()?.iter().any(|section| !section.entries.is_empty());
    let mut changed: BTreeSet<String> = BTreeSet::new();
    let read_of = |unit: &str| {
        let read = units.iter().find(|read| read.unit.unit == unit);
        let read = read.with_context(|| format!("{} has no unit `{unit}`", web.name))?;
        ensure!(
            read.unit.kind != "algorithm" || !has_entries,
            "{unit} is a list of steps, which has an entry"
        );
        Ok(read)
    };
    let mut lines = lines.lines().filter(|line| !line.trim().is_empty() && !line.starts_with('#')).peekable();
    while let Some(line) = lines.next() {
        let again = line.strip_prefix("== ");
        if let Some(mark) = again.or(line.strip_prefix("= ")) {
            marks(mark)?;
            while let Some(line) = lines.next_if(|line| line.starts_with("  ")) {
                for name in line.split_whitespace() {
                    for unit in one_after_the_other(name)? {
                        let shown = number_in_their_place(&read_of(&unit)?.unit.says);
                        ensure!(changed.insert(unit.clone()), "{unit} is named twice");
                        match all.insert(unit.clone(), (mark.to_string(), shown)) {
                            Some((old, _)) => ensure!(
                                again.is_some(),
                                "{unit} has a mark already, `{old}`: `== <mark>` puts another one in its place"
                            ),
                            None => {
                                ensure!(again.is_none(), "{unit} has no mark yet: `= <mark>` gives it one")
                            }
                        }
                        count += 1;
                    }
                }
            }
            continue;
        }
        let (unit, mark) =
            line.split_once(' ').with_context(|| format!("not a unit with its mark: {line}"))?;
        let read = read_of(unit)?;
        let words = lines
            .next()
            .and_then(|line| line.strip_prefix("  "))
            .with_context(|| format!("no words under {unit}"))?;
        ensure!(
            are_its_words(&read.unit.says, words),
            "{unit} has other words: {}, which is {}",
            beginning(&read.unit.says),
            number_in_their_place(&read.unit.says)
        );
        if mark == "-" {
            all.remove(unit);
        } else {
            marks(mark)?;
            let shown = match has_numbers || words.starts_with('#') {
                true => number_in_their_place(&read.unit.says),
                false => beginning(&read.unit.says),
            };
            all.insert(unit.to_string(), (mark.to_string(), shown));
        }
        count += 1;
    }
    // Everything that they name has to be there, or the file stays as it was.
    let before = marks_of(web)?;
    write_marks(web, &all, &units)?;
    if let Err(why) = outside.units(web) {
        write_marks(web, &before, &units)?;
        return Err(why);
    }
    println!("{}: {count} marks", web.name);
    Ok(())
}

/// The names that a list of units has at one place: `hats/prose-1..4` is four, and any other is one.
pub fn one_after_the_other(name: &str) -> Result<Vec<String>> {
    let Some((first, last)) = name.split_once("..") else { return Ok(vec![name.to_string()]) };
    let range = || {
        let (start, first) = first.rsplit_once('-')?;
        Some((start, first.parse::<usize>().ok()?..=last.parse::<usize>().ok()?))
    };
    let (start, numbers) = range()
        .filter(|(_, numbers)| !numbers.is_empty())
        .with_context(|| format!("`{name}` is no range of units"))?;
    Ok(numbers.map(|number| format!("{start}-{number}")).collect())
}

/// `web agree <lane> <text> [<unit> …]`: the lane has read these units, or all that wait for it, and what they are read as. An algorithm that waits for its
/// wordings is read whole when it is named; `wordings` names them all, as `web wordings` shows them.
pub fn agree(outside: &Outside, lane: &str, web: &Web, names: &[&str]) -> Result<()> {
    let units = outside.units(web)?;
    let mut readings = Readings::at(&web.data)?;
    let signed = Signed::of(names)?;
    // What waits for a second reader and is asked for: units, with the name of what was read, helpers, and the wordings and headers of the algorithms
    // that are printed back whole. Such an algorithm can be read by itself too, when it is named.
    let of_unit = |read: &Read| (read.unit.unit.clone(), (read.name.clone(), read.number));
    let own = units.iter().filter(|read| {
        let is_named = !signed.names.is_empty() && is_asked(&read.unit.unit, &signed.names);
        read.unit.is_unread() || read.unit.waits.contains(WORDINGS) && is_named
    });
    let helpers = outside.helpers(web).filter(|(_, helper)| !helper.is_read);
    let helpers = helpers.map(|(name, helper)| (Helper::line(name), (Helper::line(name), helper.number())));
    let is_one = |(unit, _): &(String, _)| signed.names.is_empty() || is_asked(unit, &signed.names);
    let mut waiting: Vec<_> = own.map(of_unit).chain(helpers).filter(is_one).collect();
    if signed.names.is_empty() || signed.names.contains(&"wordings") {
        // Each stands under its own name and under that of every algorithm that has it: who leaves an algorithm out signs nothing that is in it.
        for unread in unread(outside, web)? {
            for (name, number) in unread.lines() {
                waiting
                    .extend([name.clone(), unread.unit.clone()].map(|unit| (unit, (name.clone(), number))));
            }
        }
    }
    let (signatures, left) = signed.of_waiting(&waiting, |unit, name| is_asked(unit, &[name]))?;
    let count = signatures.len();
    readings.sign(signatures, lane);
    let mut there: BTreeSet<String> = units.iter().map(|read| in_one_word(&read.name)).collect();
    there.extend(outside.helpers(web).map(|(name, _)| in_one_word(&Helper::line(name))));
    there.extend(web.book.definitions.iter().map(|(id, _)| format!("{HEADER}{id}")));
    // A wording is the same in every text, so one that this text has no more can be in another. A sentence goes with its algorithm.
    let is_there = |line: &str| match line.strip_prefix(PLACE).and_then(|place| place.rsplit_once('#')) {
        Some((of, _)) => there.contains(of),
        None => there.contains(line) || line.starts_with(WORDING),
    };
    readings.keep_if(is_there);
    readings.write_with(&web.data, HEAD_OF_READINGS)?;
    println!("{}: {} read by {lane}, and {left} are left as they were", web.name, count);
    Ok(())
}

#[cfg(test)]
mod tests {
    use units::marks::MARKED;

    use super::*;
    use crate::calls::Sort;

    /// spec 004 FR25, spec 006 FR15: the units with some names come with those of the names that they have, by themselves or as the heading that they are under, so that a name that no
    /// text has is known.
    #[test]
    fn names_that_nothing_has_are_known() {
        let own = Project::new("shown");
        let of =
            |names: &[&'static str]| own.with(PAGE, |outside, web| units_shown(outside, web, names)).unwrap();
        let (shown, found) = of(&["root", "nothing", "helper:TheSame"]);
        assert_eq!(found, ["root", "helper:TheSame"]);
        assert!(
            shown.contains("== root (") && shown.contains("== helper:TheSame") && !shown.contains("== top"),
            "{shown}"
        );
        let (all, found) = of(&[]);
        assert!(found.is_empty() && all.lines().count() > 4 && all.contains("top\talgorithm"), "{all}");
        std::fs::remove_dir_all(&own.0).unwrap();
    }

    const PAGE: &str = "<h2 id=nodes><span class=secno>1. </span>Nodes</h2><p>Nodes are explained here.<p>The <dfn id=root>root</dfn> of a node is the node itself.\
        <p>A user agent must keep every node.<p>How long it keeps one is not said.\
        <p>To <dfn id=top>find the top</dfn> of a <var>node</var>:<ol><li>Return <var>node</var>’s <a href=#root>root</a>.</ol>";

    const BOOK: &str = "[atom]\n@var($x)\n  _$x_\n[single]\nRootOf($x)\n  $x's root\n[step]\nreturn $x\n  return $x\n[line]\n$s\n  $s:Step.\n\
        [definitions]\nroot: operation RootOf(node)\n[sentences]\nreader\n  Nodes are explained here.\n";

    const ENTRIES: &str = "prose root: The root of a node is the node itself.\n\n  operation RootOf(node)\n    return TheSame(node)\n\n\
        helper root: the same again\n\n  operation TheSame(node)\n    return node\n\n\
        clause top: To find the top of a _node_:\n\n  operation FindTheTop(node)\n    return RootOf(node)\n";

    /// A text beside the one of `PAGE`, whose first algorithm nobody has written.
    const OTHER: &str = "<h2 id=boxes><span class=secno>1. </span>Boxes</h2>\
        <p>To <dfn id=open>open a box</dfn> given a <var>box</var>:<ol><li>Return <var>box</var>.</ol>\
        <p>To <dfn id=close>close a box</dfn> given a <var>box</var>:<ol><li>Return <var>box</var>.</ol>";

    /// A project with one text, in a directory of its own.
    struct Project(PathBuf);

    impl Project {
        fn new(name: &str) -> Project {
            let root = std::env::temp_dir().join(format!("notation-outside-{name}-{}", std::process::id()));
            let own = Project(root);
            own.write("lean/Web/Ops.lean", "namespace Web\n/-- It keeps them. -/\ndef keep := 1\nend Web\n");
            own.write(
                "docs/open-points.md",
                "# Points\n\n## A Standard\n\n| Section | |\n|---|---|\n| §1 | How long |\n",
            );
            own.write("docs/spec-issues/roots.md", "# Roots\n");
            own.write("a/entries.notation", ENTRIES);
            own
        }

        fn write(&self, path: &str, text: &str) {
            let path = self.0.join(path);
            std::fs::create_dir_all(path.parent().expect("it has one")).expect("it is made");
            std::fs::write(path, text).expect("it is written");
        }

        fn read(&self, path: &str) -> String {
            std::fs::read_to_string(self.0.join(path)).expect("it is there")
        }

        /// What somebody does with the units of the text.
        fn with<T>(&self, page: &str, act: impl Fn(&Outside, &Web) -> Result<T>) -> Result<T> {
            self.with_book(BOOK, page, act)
        }

        fn with_book<T>(
            &self,
            book: &str,
            page: &str,
            act: impl Fn(&Outside, &Web) -> Result<T>,
        ) -> Result<T> {
            self.with_all(book, Some(Standard::parse(page)?), act)
        }

        fn with_standard<T>(
            &self,
            standard: Standard,
            act: impl Fn(&Outside, &Web) -> Result<T>,
        ) -> Result<T> {
            self.with_all(BOOK, Some(standard), act)
        }

        /// Without its page a text has what is transcribed of it, as `web missing` reads it.
        fn with_all<T>(
            &self,
            book: &str,
            standard: Option<Standard>,
            act: impl Fn(&Outside, &Web) -> Result<T>,
        ) -> Result<T> {
            let inputs = Versions::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))?;
            let web = Web {
                name: "a".into(),
                title: "A Standard, 1".into(),
                version: "1".into(),
                standard,
                book: Phrasebook::parse(book)?,
                data: self.0.join("a"),
            };
            let mut words = Vocabulary::default();
            if let Some(page) = &web.standard {
                words.add("a", &page.definitions());
                words.titled("a", page.lists());
            }
            words.said("a", &web.book.definitions)?;
            // Beside it stands a second text where a test has written one, which says `OTHER`.
            let mut webs = vec![web];
            if self.0.join("b").is_dir() {
                let other = Standard::parse(OTHER)?;
                words.add("b", &other.definitions());
                words.titled("b", other.lists());
                webs.push(Web {
                    name: "b".into(),
                    title: "B Standard, 1".into(),
                    version: "1".into(),
                    standard: Some(other),
                    book: Phrasebook::parse("[atom]\n@var($x)\n  _$x_\n")?,
                    data: self.0.join("b"),
                });
            }
            let mut library = Library {
                inputs: &inputs,
                versions: inputs.set(versions::DEFAULT_SET)?,
                webs,
                called: BTreeSet::new(),
                vocabulary: OnceLock::from(Arc::new(words)),
                idl: OnceLock::new(),
                of_their_time: OnceLock::new(),
                language: OnceLock::from(Vec::new()),
                fields_of_the_language: OnceLock::from(BTreeSet::new()),
                later: OnceLock::from(Vec::new()),
                defined: OnceLock::from(Defined {
                    text: "ecma262".to_string(),
                    units: BTreeMap::from([
                        (
                            (Sort::Operation, "ToObject".to_string()),
                            BTreeSet::from(["sec-toobject".to_string()]),
                        ),
                        (
                            (Sort::Internal, "SetPrototypeOf".to_string()),
                            BTreeSet::from(["sec-its-setprototypeof".to_string()]),
                        ),
                    ]),
                    ids: BTreeMap::from([
                        (
                            "sec-object-type".to_string(),
                            BTreeSet::from(["sec-object-type/prose-1".to_string()]),
                        ),
                        ("sec-overview".to_string(), BTreeSet::new()),
                    ]),
                    ..Defined::default()
                }),
                headers: vec![],
            };
            library.called = library.calls();
            act(&Outside::new(&library, &self.0, BTreeMap::new())?, &library.webs[0])
        }

        /// The units, each with what it waits for, or why it is left out.
        fn units(&self) -> Vec<(String, String)> {
            let units = self.with(PAGE, |outside, web| outside.units(web)).expect("they read");
            let state = |read: Read| {
                let waits = read.unit.waits.into_iter().collect::<Vec<_>>().join("; ");
                (read.unit.unit, read.unit.excluded.map_or(waits, |why| format!("out: {why}")))
            };
            units.into_iter().map(state).collect()
        }

        fn state(&self, unit: &str) -> String {
            self.units()
                .into_iter()
                .find(|(name, _)| name == unit)
                .unwrap_or_else(|| panic!("no unit {unit}"))
                .1
        }
    }

    impl Drop for Project {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// spec 004 FR25, spec 020 FR1: every paragraph is a unit, and what it waits for says what is missing: somebody to look at it, or the
    /// second reader of its entry or of what the phrasebook says of the sentence.
    #[test]
    fn units_say_what_they_wait_for() {
        let project = Project::new("wait");
        let expected = [
            ("top", WORDINGS),
            ("nodes/prose-1", marks::SECOND_OF_NOTHING),
            ("root", "a second reader; a second reader of a helper"),
            ("nodes/requirement-1", SENTENCE),
            ("nodes/prose-2", PROSE),
        ];
        assert_eq!(project.units(), expected.map(|(unit, waits)| (unit.to_string(), waits.to_string())));
    }

    /// spec 004 FR25, spec 020 FR1: a definition whose words mean a field is written when something gives that field: an entry that says what it holds, a step that sets it, a Record that is made with it, or the
    /// host. And a member of an interface is written when it has its steps, whatever its words say; one that only stands in the IDL is a unit by its name.
    #[test]
    fn what_nothing_gives_is_not_written() {
        let page = "<h2 id=nodes><span class=secno>1. </span>Nodes</h2><p>A node has an associated <dfn id=age>age</dfn>.<p>To <dfn id=top>find the top</dfn> of a <var>node</var>:<ol><li>Return <var>node</var>.</ol>\
             <pre class=idl>interface Node { readonly attribute long <a href=#size>size</a>; readonly attribute long <dfn id=depth>depth</dfn>; };</pre><p>The <dfn class=idl-code data-dfn-type=attribute id=size><code>size</code></dfn> attribute is how large it is.";
        let project = Project::new("ungiven");
        let states = |steps: &str| {
            let own = format!(
                "clause top: To find the top of a _node_:\n\n  operation FindTheTop(node)\n    {steps}\n"
            );
            project.write("a/entries.notation", &own);
            let units = project.with(page, |outside, web| outside.units(web)).expect("they read");
            let all =
                units.into_iter().filter(|read| read.unit.kind != "structure" && read.unit.unit != "top");
            all.map(|read| (read.unit.unit, read.unit.waits.into_iter().collect::<Vec<_>>().join("; ")))
                .collect::<Vec<_>>()
        };
        let all = |age: &str, size: &str, depth: Option<&str>| {
            let one = |name: &str, waits: &str| (name.to_string(), waits.to_string());
            let mut out = vec![one("age", age), one("size", size)];
            out.extend(depth.map(|waits| one("operations:get Node.depth", waits)));
            out
        };
        let without = [SECOND, STEPS].join("; ");
        // Steps that only read a field don't give it.
        assert_eq!(states("return node.[[age]]"), all(UNGIVEN, &without, Some(UNDEFINED)));
        assert_eq!(states("set node.[[age]] = 1\n    return node"), all(SECOND, &without, Some(UNDEFINED)));
        assert_eq!(states("return Record { [[age]]: 1 }"), all(SECOND, &without, Some(UNDEFINED)));
        let steps = "return node\n\nclause depth: It is\n\n  operation get Node.depth(thisObject)\n    return 1\n\nclause size: It is\n\n  operation get Node.size(thisObject)\n    return 1";
        assert_eq!(states(steps), all(UNGIVEN, SECOND, None));
        // The host has one.
        project.write(
            "lean/Web/Ops.lean",
            "namespace Web\n/-- It keeps them. -/\ndef keep := n%\"age\"\nend Web\n",
        );
        assert_eq!(states("return node"), all(SECOND, &without, Some(UNDEFINED)));
    }

    /// spec 004 FR25: a mark for other words stops whoever reads the text, and not the counts: they are taken of an older commit too, whose marks were written for a reader that named the
    /// sentences otherwise. It marks nothing there.
    #[test]
    fn the_counts_go_on_at_a_mark_for_other_words() {
        let project = Project::new("others");
        project.write(
            "a/marks.txt",
            "nodes/prose-2 reader\n  Something else is said there.\nnodes/prose-9 reader\n  It is gone.\n",
        );
        let units = |is_counting: bool| {
            project.with(PAGE, |outside, web| {
                let own = Outside::new(outside.library, &project.0, BTreeMap::new())?;
                Outside { is_counting, ..own }.units(web)
            })
        };
        let said = format!("{:#}", units(false).err().expect("it stops"));
        assert!(said.contains("the words of nodes/prose-2 are others"), "{said}");
        let counted = units(true).expect("they are counted");
        let state = |unit: &str| {
            counted.iter().find(|read| read.unit.unit == unit).map(|read| read.unit.waits.clone())
        };
        assert_eq!(state("nodes/prose-2"), Some(BTreeSet::from([PROSE.to_string()])));
        assert_eq!(state("nodes/prose-9"), None);
        // So does one that names a unit which this reader calls something else.
        let words = counted.iter().find(|read| read.unit.unit == "nodes/prose-2").expect("it is there");
        let mark = format!("nodes/prose-2 steps nodes/prose-77\n  {}\n", beginning(&words.unit.says));
        project.write("a/marks.txt", &mark);
        assert!(units(false).is_err());
        let counted = units(true).expect("they are counted");
        let one = counted.iter().find(|read| read.unit.unit == "nodes/prose-2").expect("it is there");
        assert_eq!(one.unit.waits, BTreeSet::from([PROSE.to_string()]));
    }

    /// spec 004 FR25: what the reader takes by itself, a block of IDL, waits for nobody in a section that does not count. What somebody has written there is something of ours, and the
    /// counts say so.
    #[test]
    fn nobody_reads_what_does_not_count() {
        let project = Project::new("scope");
        let page =
            PAGE.replace("<p>To", "<h2 id=talk>Talk</h2><pre class=idl>interface Talk { };</pre><p>To");
        let state = |unit: &str| {
            let units = project.with(&page, |outside, web| outside.units(web)).expect("they read");
            let read = units.into_iter().find(|read| read.unit.unit == unit).expect("it is there");
            read.unit.waits.into_iter().collect::<Vec<_>>().join("; ")
        };
        assert_eq!(state("talk/structure-1"), SECOND);
        project.write("spec-data/scope.txt", "a without talk: people do it\n");
        assert_eq!(state("talk/structure-1"), NOT_COUNTED);
        let mark = "talk/structure-1 reader\n  interface Talk { };\n";
        project.write("a/marks.txt", mark);
        assert_ne!(state("talk/structure-1"), NOT_COUNTED);
    }

    /// spec 004 FR25, spec 020 FR1: a sentence without an id is quoted by its heading, and what calls the operation rests on the unit of that paragraph.
    #[test]
    fn a_paragraph_without_an_id_is_quoted_by_its_heading() {
        let project = Project::new("heading");
        let entry = "prose nodes: A user agent must keep every node.\n\n  operation Keep(node)\n    return TheSame(node)\n";
        let steps = ENTRIES.replace("    return RootOf(node)\n", "    return RootOf(Keep(node))\n");
        project.write("a/entries.notation", &format!("{steps}\n{entry}"));
        assert_eq!(project.state("nodes/requirement-1"), "a second reader; a second reader of a helper");
        assert_eq!(project.state("nodes/prose-2"), PROSE);
        let units = project.with(PAGE, |outside, web| outside.units(web)).expect("they read");
        let top = units.iter().find(|read| read.unit.unit == "top").expect("it is there");
        assert!(top.unit.uses.contains("a:nodes/requirement-1"), "{:?}", top.unit.uses);
        // The words have to be there.
        let wrong = entry.replace("must keep every", "keeps every");
        project.write("a/entries.notation", &format!("{steps}\n{wrong}"));
        assert_eq!(project.state("nodes/requirement-1"), SENTENCE);
    }

    /// spec 004 FR25: what an entry quotes is where its id says. A term whose word is somewhere in the entry (`me`), and the same sentence under another
    /// heading, have nobody's steps by that. The unit of an operation in a list of steps is that list, the second one under its id too.
    #[test]
    fn the_same_words_elsewhere_are_not_quoted() {
        let project = Project::new("elsewhere");
        let page = format!(
            "{PAGE}<p>These are nodes: <ul><li>It has a name.<li>It has a place.</ul><dl><dt><dfn id=me>me</dfn><dd>One of them.</dl>\
             <h2 id=trees>Trees</h2><p>A user agent must keep every node.<p>node<p>Some do it so:<p>Another, <var>x</var>:<ol><li>Return <var>x</var>.</ol>\
             <p>The steps to <dfn id=both>do both</dfn> of <var>x</var>:<ol><li>Return <var>x</var>.</ol><p>Then, of <var>x</var>:<ol><li>Return what it is.</ol>"
        );
        let entry = |id: &str, words: &str, op: &str| {
            format!("\nprose {id}: {words}\n\n  operation {op}(node)\n    return node\n")
        };
        let entries = [
            entry("nodes", "A user agent must keep every node.", "Keep"),
            entry("nodes", "These are nodes:", "Are"),
            entry("me", "me | One of them.", "Me"),
        ];
        project.write("a/entries.notation", &(ENTRIES.to_string() + &entries.concat()));
        let units = project.with(&page, |outside, web| outside.units(web)).expect("they read");
        let state = |unit: &str| {
            let read = units.iter().find(|read| read.unit.unit == unit);
            let waits = &read.unwrap_or_else(|| panic!("no unit {unit}")).unit.waits;
            waits.iter().cloned().collect::<Vec<_>>().join("; ")
        };
        assert_eq!(state("nodes/requirement-1"), SECOND);
        assert_eq!((state("trees/requirement-1"), state("trees/prose-1")), (SENTENCE.into(), PROSE.into()));
        assert_eq!((state("nodes/prose-3"), state("nodes/prose-4")), (SECOND.into(), PROSE.into()));
        assert_eq!((state("me"), state("nodes/prose-6")), (SECOND.into(), SECOND.into()));
        let of = |id: &str, words: &str| {
            let entry = parse(&entry(id, words, "Any")).expect("it reads").remove(0);
            unit_of(&Standard::parse(&page).expect("a page"), &entry)
        };
        assert_eq!(of("nodes", "A user agent must keep every node."), "nodes/requirement-1");
        assert_eq!(of("me", "me | One of them."), "me");
        assert_eq!(
            (of("both+2#1", "Return what it is."), of("both#1", "Return x.")),
            ("both+2".into(), "both".into())
        );
    }

    /// spec 004 FR25, spec 006 FR16: an operation that no steps call does nothing yet. The phrasebook says whose steps have to call it, and its unit waits for
    /// them, also when somebody has read it. `web loose` has those of which nobody says it, and a line that is not true any more is refused.
    #[test]
    fn what_nothing_calls_waits_for_its_caller() {
        let project = Project::new("callers");
        let ask = |book: &str| {
            let of = |outside: &Outside, web: &Web| {
                let uncalled = outside.names.uncalled(outside.library)?.remove("a").expect("the text");
                let wrong = names::wrong_callers(outside.library, web, &uncalled);
                let loose = uncalled.iter().filter(|one| one.is_loose).map(|one| one.name.clone()).collect();
                let units =
                    outside.units(web)?.into_iter().find(|read| read.unit.unit == "nodes/requirement-1");
                anyhow::Ok((units.expect("it is there").unit.waits, loose, wrong))
            };
            project.with_book(book, PAGE, of).expect("they read")
        };
        let waits = |all: &[&str]| all.iter().map(ToString::to_string).collect::<BTreeSet<_>>();
        let none: Vec<String> = Vec::new();
        // Nothing calls the operation of the sentence, and nobody can link to it. The top is there for others.
        let keep =
            "prose nodes: A user agent must keep every node.\n\n  operation Keep(node)\n    return node\n";
        project.write("a/entries.notation", &format!("{ENTRIES}\n{keep}"));
        assert_eq!(ask(BOOK), (waits(&[SECOND]), vec!["Keep".to_string()], none.clone()));
        let says = format!("{BOOK}[callers]\nKeep: a#top\n");
        assert_eq!(ask(&says), (waits(&[SECOND, "a caller: a#top"]), vec!["Keep".to_string()], none.clone()));
        let agreed = project.with_book(&says, PAGE, |outside, web| agree(outside, "somebody", web, &[]));
        agreed.expect("it is signed");
        assert_eq!(ask(&says).0, waits(&["a caller: a#top"]));
        // What calls itself is still called by nothing.
        let again = keep.replace("return node", "return Keep(node)");
        project.write("a/entries.notation", &format!("{ENTRIES}\n{again}"));
        assert_eq!(ask(BOOK).1, ["Keep"]);
        // Web IDL calls one that its header gives a name for the Record of an interface (spec 020 FR2).
        let by_web_idl =
            keep.replace("Keep(node)\n", "Keep(node)\n    where called(\"keeping steps of Node\")\n");
        project.write("a/entries.notation", &format!("{ENTRIES}\n{by_web_idl}"));
        assert_eq!(ask(BOOK).1, none);
        let names = project.with_book(BOOK, PAGE, |outside, web| declared::members_of(outside.library, web));
        let names: Vec<(String, String)> = names.expect("they read").into_iter().collect();
        assert_eq!(names, [("keeping steps of Node".to_string(), "Keep".to_string())]);
        // Something calls it now, so the line is wrong, and one without a definition or an operation is wrong as well.
        let called = ENTRIES.replace("    return RootOf(node)\n", "    return RootOf(Keep(node))\n");
        project.write("a/entries.notation", &format!("{called}\n{keep}"));
        let (_, loose, wrong) = ask(&says);
        assert_eq!((loose, wrong.len()), (none.clone(), 1), "{wrong:?}");
        assert!(wrong[0].contains("Keep, which something calls"), "{wrong:?}");
        project.write("a/entries.notation", &format!("{ENTRIES}\n{keep}"));
        let wrong = ask(&format!("{BOOK}[callers]\nKeep: a#nowhere\nNobody: a#top\n")).2;
        assert_eq!(wrong.len(), 2, "{wrong:?}");
        assert!(wrong[0].contains("which no text has") && wrong[1].contains("no entry defines"), "{wrong:?}");
        assert!(Phrasebook::parse("[callers]\nKeep: top\n").is_err(), "the definition has no text");
        assert!(Phrasebook::parse("[callers]\nKeep: a#top\nKeep: a#root\n").is_err(), "it is there twice");
    }

    /// spec 004 FR25, spec 020 FR1: an internal method that a text gives its objects, `set object.[[CancelSteps]] = algorithm "…"`, is defined by the algorithms that it can be: what calls it
    /// rests on all of them, and one that no text gives is missing.
    #[test]
    fn an_internal_method_of_a_text_is_its_algorithms() {
        let project = Project::new("methods");
        let of = |outside: &Outside, _: &Web| {
            let method = |name: &str| (crate::calls::Sort::Internal, name.to_string());
            let under = outside.names.under(&BTreeSet::from([method("CancelSteps")])).uses;
            anyhow::Ok((
                under,
                outside.names.is_defined(&method("CancelSteps")),
                outside.names.is_defined(&method("PullSteps")),
            ))
        };
        let own = "helper nodes: the steps of a node, by its kind\n\n  operation GiveItsSteps(node)\n    set node.[[CancelSteps]] = algorithm \"RootOf\"\n\n\
            helper nodes: and of another one\n\n  operation GiveItsOtherSteps(node)\n    if node is null then set node.[[CancelSteps]] = algorithm \"FindTheTop\"\n";
        let without = project.with(PAGE, of).expect("they read");
        assert!(!without.1 && !without.2);
        project.write("a/entries.notation", &format!("{ENTRIES}\n{own}"));
        let (under, is_there, is_another) = project.with(PAGE, of).expect("they read");
        assert!(is_there && !is_another);
        assert_eq!(under, BTreeSet::from(["a:root".to_string(), "a:top".to_string()]));
    }

    /// spec 004 FR25, spec 006 FR14: an internal method that a text takes from ECMA-262, `algorithm "immutable prototype exotic object.[[SetPrototypeOf]]"`, is defined there: what calls it
    /// rests on that unit too, and no unit of the text waits for an operation that nothing defines. One that ECMA-262 doesn't have is still missing.
    #[test]
    fn an_internal_method_can_be_of_the_language() {
        let project = Project::new("methods-of-the-language");
        let method = (crate::calls::Sort::Internal, "SetPrototypeOf".to_string());
        let of = |outside: &Outside, _: &Web| {
            let under = outside.names.under(&BTreeSet::from([method.clone()])).uses;
            anyhow::Ok((under, outside.names.is_defined(&method)))
        };
        let with = |algorithm: &str| {
            let own = format!(
                "helper nodes: the steps of a node\n\n  operation GiveItsSteps(node)\n    set node.[[SetPrototypeOf]] = algorithm \"RootOf\"\n\n\
                 helper nodes: and of another one\n\n  operation GiveItsOtherSteps(node)\n    set node.[[SetPrototypeOf]] = algorithm \"{algorithm}\"\n"
            );
            project.write("a/entries.notation", &format!("{ENTRIES}\n{own}"));
            project.with(PAGE, of).expect("they read")
        };
        let both = BTreeSet::from(["a:root".to_string(), "ecma262:sec-its-setprototypeof".to_string()]);
        assert_eq!(with("immutable prototype exotic object.[[SetPrototypeOf]]"), (both, true));
        assert!(!with("immutable prototype exotic object.[[Forget]]").1);
    }

    /// spec 004 FR25, spec 006 FR14: a block of IDL that the reader takes is written when its text has a transcription, and waits for that before; what has a
    /// mark waits for its second reader only.
    #[test]
    fn a_text_without_a_transcription_has_nothing_written() {
        let project = Project::new("unwritten");
        let page = format!("{PAGE}<pre class=idl>interface Tree {{ }};</pre>");
        let states = || -> Vec<String> {
            let units = project.with(&page, |outside, web| outside.units(web)).expect("they read");
            let is_asked = |read: &&Read| ["nodes/structure-1", "nodes/prose-1"].contains(&&*read.unit.unit);
            units
                .iter()
                .filter(is_asked)
                .map(|read| Vec::from_iter(read.unit.waits.clone()).join("; "))
                .collect()
        };
        assert_eq!(states(), [marks::SECOND_OF_NOTHING, SECOND]);
        std::fs::remove_file(project.0.join("a/entries.notation")).expect("it was there");
        assert_eq!(states(), [marks::SECOND_OF_NOTHING, UNWRITTEN]);
    }

    /// spec 004 FR25: the units of a page are its lists of steps, definitions, requirements, tables, blocks of IDL and of grammars, and every
    /// other paragraph. What is said to be for the reader is none, and a list in an informative section is one that is not to be done, unless an
    /// algorithm calls it.
    #[test]
    fn coverage_counts_units_from_the_text() {
        let page = "<h2 id=a>A <dfn id=title>title</dfn></h2>\
             <p>To <dfn id=run>run</dfn> it, run these steps:</p><ol><li><p>Return.<li><p><a href=#other>Do</a> it.</ol>\
             <p>A <dfn id=thing>thing</dfn> is a string.</p><p>It must be so.<p>It is so.\
             <dl><dt><dfn id=term>term</dfn><dd>What it is.</dl><div>It must be <b>loose</b>.<p>It is.</div>\
             <p class=note>It must not.<div class=example><p>It must not.</div><p class=advisement>It must be.\
             <table><tr><th><dfn id=cell>One</dfn><tr><td>1</table><table class=\"def propdef\"><tr><th>Name:<td>x</table>\
             <pre class=\"def idl\">interface A {};</pre><pre class=\"prod\">x = y</pre>\
             <pre><code class=css>p { }</code></pre><pre>p</pre><aside class=dfn-panel>It must not.</aside>\
             <h2 id=b>B</h2><p><em>This section is not normative.</em></p><p>It must be so.</p>\
             <p>To <dfn id=other>do</dfn> it:</p><ol><li><p>Return 1.</ol><p>To <dfn id=third>do more</dfn>:</p><ol><li><p>Return 2.</ol>\
             <h2 id=index>Index</h2><ul><li>It must not.</ul>\
             <h2 id=c>C</h2><p>The following terms are used:<ul><li><dfn id=there><a href=https://dom.spec.whatwg.org/#there>there</a></dfn>\
             <li>The <dfn id=both><code><a href=https://dom.spec.whatwg.org/#both>both</a></code></dfn> interface</ul>\
             <p>It is <dfn id=partly>a <a href=https://dom.spec.whatwg.org/#tree>tree</a></dfn>, and <dfn id=own><a href=#thing>one here</a></dfn>.</p>\
             <p>It must be <dfn id=asked><a href=https://dom.spec.whatwg.org/#asked>there</a></dfn>.</p>";
        let project = Project::new("units");
        project.write("a/entries.notation", "");
        let units = project.with(page, |outside, web| outside.units(web)).expect("they read");
        let shown: Vec<(&str, &str, bool)> = units
            .iter()
            .map(|read| (read.unit.unit.as_str(), read.unit.kind, read.unit.excluded.is_none()))
            .collect();
        assert_eq!(
            shown,
            [
                ("run", "algorithm", true),
                ("other", "algorithm", true),
                ("third", "algorithm", false),
                ("title", "definition", true),
                ("thing", "definition", true),
                ("a/requirement-1", "requirement", true),
                ("a/prose-1", "prose", true),
                ("term", "definition", true),
                ("a/prose-2", "prose", true),
                ("a/requirement-2", "requirement", true),
                ("a/prose-3", "prose", true),
                ("a/requirement-3", "requirement", true),
                ("a/table-1", "table", true),
                ("a/structure-1", "structure", true),
                ("a/structure-2", "structure", true),
                ("a/production-1", "production", true),
                ("a/data-1", "data", true),
                ("a/data-2", "data", true),
                ("b/requirement-1", "requirement", false),
                ("index/requirement-1", "requirement", false),
                ("c/prose-1", "prose", true),
                ("there", "definition", false),
                ("both", "definition", false),
                ("partly", "definition", true),
                ("own", "definition", true),
                ("asked", "definition", true),
            ]
        );
        let why =
            |name: &str| units.iter().find(|read| read.unit.unit == name).and_then(|read| read.unit.excluded);
        assert_eq!(why("b/requirement-1"), Some("the text says that its section is informative"));
        assert_eq!(why("index/requirement-1"), Some("its section is an index or a list of references"));
        assert_eq!(why("there"), Some(coverage::ELSEWHERE));
        assert!(units[0].unit.uses.contains("a:other"));
        assert!(units.iter().all(|read| !read.unit.waits.is_empty() || read.unit.excluded.is_some()));
        // Words that the reader takes for nothing are a unit too, which waits for a reader of them.
        let page = page.replace("<ol><li><p>Return.<li>", "<ol>Mind this.<li><p>Return.<li>");
        let units = project.with(&page, |outside, web| outside.units(web)).expect("they read");
        let lost: Vec<&Read> = units.iter().filter(|read| read.unit.unit.contains("/lost-")).collect();
        let [one] = lost.as_slice() else { panic!("one is lost, and not {}", lost.len()) };
        assert_eq!((one.unit.unit.as_str(), one.unit.says.as_str()), ("a/lost-1", "Mind this."));
        assert_eq!(one.unit.waits, BTreeSet::from([coverage::LOST.to_string()]));
    }

    /// spec 004 FR25, spec 020 FR1: a term in front of its description and the title of a section are left out as long as nobody asks for them. One that steps lead to counts, and so
    /// does one that somebody has marked.
    #[test]
    fn a_term_counts_when_something_asks_for_it() {
        // A selector has no meaning in the notation.
        let selector = "data-dfn-type=selector";
        let page = format!(
            "<h2 id=a>The <dfn {selector} id=box>box</dfn></h2><dl><dt><dfn {selector} id=thin>thin</dfn><dd>One side.<dt><dfn {selector} id=wide>wide</dfn><dd>Two sides.\
             <dt><dfn {selector} id=high>high</dfn><dd>Three sides.</dl><p>To <dfn id=run>run</dfn> it, run these steps:</p><ol><li><p>Return <a href=#wide>wide</a>.</ol>"
        );
        let project = Project::new("asked");
        project.write("a/marks.txt", "high reader\n  high");
        let why = |name: &str| {
            let units = project.with(&page, |outside, web| outside.units(web)).expect("they read");
            units.into_iter().find(|read| read.unit.unit == name).expect(name).unit.excluded
        };
        assert_eq!(why("box"), Some("it is the title of its section"));
        assert_eq!(why("thin"), Some("it is the term that the next paragraph describes"));
        assert_eq!(why("wide"), None);
        assert_eq!(why("high"), None);
        assert_eq!(why("a/prose-1"), None);
    }

    /// spec 010 FR12, spec 020 FR1: a mark stands in a file with the words that it is about. It names what there is, its unit has the words, and
    /// it counts when a second agent has read it.
    #[test]
    fn sentences_have_marks_in_a_file() {
        let project = Project::new("marks");
        let mark = |lines: &str| project.with(PAGE, |outside, web| mark(outside, web, lines));
        assert!(mark("nodes/requirement-1 Web.lose\n  A user agent\n").is_err(), "no Lean is called so");
        assert!(mark("nodes/requirement-1 Web.keep\n  A node\n").is_err(), "it has other words");
        assert!(mark("nodes/requirement-2 Web.keep\n  A user agent\n").is_err(), "there is no such unit");
        assert!(mark("top Web.keep\n  Return\n").is_err(), "it has an entry");
        mark("nodes/requirement-1 Web.keep\n  A user agent\nnodes/prose-2 choice\n  How long\n")
            .expect("they fit");
        assert!(project.read("a/marks.txt").ends_with(
            "nodes/requirement-1 Web.keep\n  A user agent must keep every node.\nnodes/prose-2 choice\n  How long it keeps one is not said.\n"
        ));
        // A mark by itself says no more than who wrote it does (spec 006 DEC-26); the number of the sentence beside its Lean holds the two together, and what is left open names no Lean.
        let (sentence, left) = ("nodes/requirement-1", "nodes/prose-2");
        assert_eq!((project.state(sentence), project.state(left)), (MARKED.into(), MARKED.into()));
        let keep = |comment: &str| {
            let lean = format!("namespace Web\n/-- {comment} -/\ndef keep := 1\nend Web\n");
            project.write("lean/Web/Ops.lean", &lean);
        };
        keep("It keeps them. [nodes/requirement-1]");
        assert_eq!((project.state(sentence), project.state(left)), (SECOND.into(), MARKED.into()));
        keep("It keeps them.");
        // The words of some texts may not be here, and then their number is.
        let number = number_in_their_place("A user agent must keep every node.");
        assert!(number.len() == 17 && mark("nodes/requirement-1 Web.keep\n  #0123456789abcdef\n").is_err());
        mark(&format!("nodes/requirement-1 Web.keep\n  {number}\n")).expect("it is the number of the words");
        let with_number = format!("nodes/requirement-1 Web.keep\n  {number}\nnodes/prose-2 choice\n");
        assert!(project.read("a/marks.txt").contains(&with_number));
        assert_eq!(project.state("nodes/requirement-1"), MARKED);
        // Such a text gets a number for the next one, too, whatever the file with the marks has.
        let other = number_in_their_place("How long it keeps one is not said.");
        mark("nodes/prose-2 choice\n  How long\n").expect("they are its words");
        assert!(project.read("a/marks.txt").ends_with(&format!("nodes/prose-2 choice\n  {other}\n")));
        let agree = |units: &[&str]| project.with(PAGE, |outside, web| agree(outside, "reader", web, units));
        agree(&["nodes"]).expect("they are read");
        assert_eq!(
            (project.state("nodes/requirement-1"), project.state("nodes/prose-1")),
            (String::new(), format!("out: {}", marks::nothing(&[marks::Mark::Reader]).expect("it says so")))
        );
        // The definition, its Lean or the words of the page change, and it is open again.
        project.write("lean/Web/Ops.lean", "namespace Web\n/-- It keeps them. -/\ndef keep := 2\nend Web\n");
        assert_eq!(
            (project.state("nodes/requirement-1"), project.state("nodes/prose-2")),
            (SECOND.into(), String::new())
        );
        let moved = PAGE.replace("must keep every", "must keep each");
        assert!(
            project.with(&moved, |outside, web| outside.units(web)).is_err(),
            "the mark is about other words"
        );
        // A list of steps that Lean does, in a text without entries, has the number of its words, too; other words are refused.
        let listed = Project::new("marks-of-a-list");
        listed.write("a/entries.notation", "");
        let mark = |lines: &str| listed.with(PAGE, |outside, web| super::mark(outside, web, lines));
        mark("= Web.keep\n  top\n").expect("nobody has written its steps");
        let steps = listed.read("a/marks.txt").lines().last().expect("it has words").trim().to_string();
        assert!(steps.starts_with('#') && listed.state("top") == MARKED, "{steps}: {}", listed.state("top"));
        listed.write("a/marks.txt", &format!("top Web.keep\n  {}\n", number_in_their_place("Others")));
        assert!(
            listed.with(PAGE, |outside, web| outside.units(web)).is_err(),
            "the mark is about other words"
        );
        // Units with one mark are in one list, those that stand behind each other as a range; a unit without words in the file gets its number.
        let many = Project::new("many-marks");
        let mark = |lines: &str| many.with(PAGE, |outside, web| super::mark(outside, web, lines));
        mark("= reader\n  nodes/requirement-1 nodes/prose-2..2\n").expect("they are there");
        assert!(many.read("a/marks.txt").ends_with(&format!(
            "nodes/requirement-1 reader\n  {number}\nnodes/prose-2 reader\n  {other}\n"
        )));
        for (wrong, why) in [
            ("= reader\n  nodes/prose-2\n", "it has one"),
            ("= reader\n  nodes/prose-2..9\n", "there is no such unit"),
            ("= reader\n  nodes/prose-2..1\n", "it is no range"),
            ("= Web.lose\n  root\n", "no Lean is called so"),
            ("= reader\n  top\n", "it has an entry"),
            ("== reader\n  root\n", "it has none yet"),
            ("== reader\n  nodes/prose-2 nodes/prose-2\n", "it is there twice"),
        ] {
            assert!(mark(wrong).is_err(), "{why}");
        }
        // Another mark in the place of one that a reader found wrong.
        mark("== head\n  nodes/prose-2\n").expect("it has one");
        assert!(many.read("a/marks.txt").ends_with(&format!("nodes/prose-2 head\n  {other}\n")));
        // A mark for the wrong section of the open points.
        project.write(
            "docs/open-points.md",
            "# Points\n\n## Another Standard\n\n| Section | |\n|---|---|\n| §1 | How long |\n",
        );
        assert!(project.with(PAGE, |outside, web| outside.units(web)).is_err());
    }

    /// spec 020 FR1: a helper is no unit. A unit whose steps call it, themselves or through another helper, is done when a second agent has read
    /// the helper, too, and is open again when that changes.
    #[test]
    fn helpers_are_read_too() {
        let project = Project::new("helpers");
        let agree = |units: &[&str]| {
            project.with(PAGE, |outside, web| agree(outside, "reader", web, units)).expect("read")
        };
        agree(&["top", "root"]);
        // What calls the unit has its own reader, and is closed when that one is.
        assert_eq!((project.state("top"), project.state("root")), (String::new(), HELPER.into()));
        agree(&["helper:TheSame"]);
        assert_eq!((project.state("top"), project.state("root")), (String::new(), String::new()));
        let through =
            "    return Itself(node)\n\nhelper root: itself\n\n  operation Itself(node)\n    return node\n";
        project.write("a/entries.notation", &ENTRIES.replacen("    return node\n", through, 1));
        assert_eq!(project.state("root"), HELPER);
        agree(&["helper:TheSame"]);
        assert_eq!(project.state("root"), HELPER);
        agree(&["helper:Itself"]);
        assert_eq!(project.state("root"), "");
    }

    /// spec 020 FR1, spec 004 FR25: a mark can name a helper, whose steps are what a formula or a block of code says. The unit is done when a second agent has read both.
    #[test]
    fn a_mark_can_name_a_helper() {
        let project = Project::new("named");
        let page = format!("{PAGE}<h2 id=sum>Sums</h2><p>The sum is:</p><pre>a + b</pre>");
        let state = || {
            let units = project.with(&page, |outside, web| outside.units(web))?;
            let read = units.into_iter().find(|read| read.unit.unit == "sum/data-1").expect("it is there");
            anyhow::Ok(read.unit.waits.into_iter().collect::<Vec<_>>().join("; "))
        };
        let agree = |units: &[&str]| {
            project.with(&page, |outside, web| agree(outside, "reader", web, units)).expect("read")
        };
        project.write("a/marks.txt", "sum/data-1 steps helper:TheSame\n  a + b\n");
        assert_eq!(state().expect("they read"), format!("{HELPER}; {MARKED}"));
        agree(&["sum/data-1"]);
        assert_eq!(state().expect("they read"), HELPER);
        agree(&["helper:TheSame"]);
        assert_eq!(state().expect("they read"), "");
        project.write("a/marks.txt", "sum/data-1 steps helper:Another\n  a + b\n");
        assert!(state().is_err());
    }

    /// spec 006 FR15: a second reader signs all that he has read but for what is wrong, and a name that is none of these signs nothing.
    #[test]
    fn all_units_but_some_are_read() {
        let project = Project::new("but");
        // The same sentence twice, which the phrasebook has a mark for: the two have one reading.
        let page = format!("{PAGE}<p>Nodes are explained here.");
        let waits = || -> Vec<String> {
            let units = project.with(&page, |outside, web| outside.units(web)).expect("they read");
            let open =
                units.into_iter().filter(|read| read.unit.waits.iter().any(|what| what.starts_with(SECOND)));
            open.map(|read| read.unit.unit).collect()
        };
        let agree = |units: &[&str]| project.with(&page, |outside, web| agree(outside, "reader", web, units));
        let all = waits();
        let same: Vec<String> = all.iter().filter(|unit| unit.contains("prose")).cloned().collect();
        assert!(same.len() == 2 && all.contains(&"top".to_string()), "{all:?}");
        assert!(agree(&["--but", "nobody"]).is_err() && agree(&["root", "--but", "top"]).is_err());
        assert_eq!(waits(), all);
        agree(&["--but", "top", &same[0]]).expect("all but two");
        assert_eq!(waits(), ["top", &same[0], &same[1]]);
        // A wording by itself is left by its own name, and what is behind the algorithm that has it stays open.
        let shown = std::fs::read_to_string(project.0.join("a/readings.txt")).expect("it is there");
        assert!(!shown.contains(WORDING), "{shown}");
        agree(&[]).expect("all");
        assert_eq!(waits(), [""; 0]);
    }

    /// spec 004 FR25: an algorithm whose steps are all printed back waits for no reader of its own: its wordings and its header do, each once, and so
    /// does the whole of one that has a correction or is not printed back.
    #[test]
    fn an_algorithm_waits_for_its_wordings() {
        let project = Project::new("wordings");
        let agree = |units: &[&str]| {
            project.with(PAGE, |outside, web| agree(outside, "reader", web, units)).expect("read")
        };
        assert_eq!(project.state("top"), WORDINGS);
        agree(&["wordings"]);
        assert_eq!(project.state("top"), "");
        let readings = project.read("a/readings.txt");
        assert_eq!(readings.lines().filter(|line| line.starts_with(WORDING)).count(), 2, "{readings}");
        // Another algorithm with the same words is read with them, and one with a new word is not.
        let more = |words: &str| {
            let page = PAGE.to_string()
                + "<p>To <dfn id=again>find it again</dfn> of a <var>x</var>:<ol><li>"
                + words
                + "</ol>";
            let steps = "\nclause again: To find it again of a _x_:\n\n  operation FindItAgain(x)\n    ";
            let step = if words.starts_with("Return") { "return RootOf(x)\n" } else { "return x\n" };
            project.write("a/entries.notation", &(ENTRIES.to_string() + steps + step));
            let units = project.with(&page, |outside, web| outside.units(web)).expect("they read");
            units.into_iter().find(|read| read.unit.unit == "again").expect("it is there").unit.waits
        };
        assert_eq!(more("Return <var>x</var>’s <a href=#root>root</a>."), BTreeSet::new());
        assert_eq!(more("Return <var>x</var>’s root."), BTreeSet::from([WORDINGS.to_string()]));
        // The header of the phrasebook is read too, and one that changes is read again.
        project.write("a/entries.notation", ENTRIES);
        let book = |header: &str| {
            BOOK.replace(
                "root: operation RootOf(node)\n",
                &format!("root: operation RootOf(node)\ntop: {header}\n"),
            )
        };
        let state = |header: &str| {
            let book = book(header);
            let of = |outside: &Outside, web: &Web| {
                Ok(outside
                    .units(web)?
                    .into_iter()
                    .find(|read| read.unit.unit == "top")
                    .expect("it is there")
                    .unit
                    .waits)
            };
            project.with_book(&book, PAGE, of).expect("they read")
        };
        assert_eq!(state("operation FindTheTop(node)"), BTreeSet::from([WORDINGS.to_string()]));
        // Words that mean something else in another text, or another place, are read where they are.
        project.write(
            "a/dictionary.txt",
            "[single]\nRootOf($a)\n  $a's ⟦root⟧(#root)\nOther($a)\n  $a's ⟦root⟧(#root)\n",
        );
        assert_eq!(project.state("top"), WORDINGS);
        agree(&["wordings"]);
        assert_eq!(project.state("top"), "");
        let readings = project.read("a/readings.txt");
        assert!(readings.contains("place:top#1"), "{readings}");
        // What is around it is part of what was read.
        project.write(
            "a/entries.notation",
            &ENTRIES.replace("FindTheTop(node)", "FindTheTop(node, optional other)"),
        );
        assert_eq!(project.state("top"), WORDINGS);
        // A step that the text does not have is in no wording, and so the algorithm is read whole.
        let more = ENTRIES.replace("    return RootOf(node)\n", "    return RootOf(node)\n    return node\n");
        project.write("a/entries.notation", &more);
        assert_eq!(project.state("top"), SECOND);
    }

    /// spec 006 FR15: two sentences of one step that are read in their place have a line each, so that who reads one does not take the reading of the other back.
    #[test]
    fn two_sentences_of_one_step_are_read() {
        let project = Project::new("one-step");
        let page = PAGE.to_string()
            + "<p>To <dfn id=again>find it again</dfn> of a <var>x</var>:<ol><li>Visit <var>x</var>’s <a href=#root>root</a>. \
               Return <var>x</var>’s <a href=#root>root</a>.</ol>";
        let steps = "\nclause again: To find it again of a _x_:\n\n  operation FindItAgain(x)\n    in one step\n      perform Visit(RootOf(x))\n      return RootOf(x)\n";
        project.write("a/entries.notation", &(ENTRIES.to_string() + steps));
        // The words of both mean something else elsewhere, so each is read where it is.
        project.write(
            "a/dictionary.txt",
            "[single]\nRootOf($a)\n  $a's ⟦root⟧(#root)\nOther($a)\n  $a's ⟦root⟧(#root)\n",
        );
        let book = BOOK.replace("[step]\n", "[step]\nperform Visit($x)\n  visit $x\n");
        let waits = || {
            let units =
                project.with_book(&book, &page, |outside, web| outside.units(web)).expect("they read");
            units.into_iter().find(|read| read.unit.unit == "again").expect("it is there").unit.waits
        };
        assert_eq!(waits(), BTreeSet::from([WORDINGS.to_string()]));
        let agree = |outside: &Outside, web: &Web| agree(outside, "reader", web, &["wordings"]);
        project.with_book(&book, &page, agree).expect("read");
        assert_eq!(waits(), BTreeSet::new());
        let readings = project.read("a/readings.txt");
        assert!(readings.contains("place:again#1 ") && readings.contains("place:again#1/2 "), "{readings}");
    }

    /// spec 004 FR25: a unit rests on what its steps call, by a link or by the name alone, and on nothing that a helper only has a name for.
    #[test]
    fn units_rest_on_what_they_call() {
        let project = Project::new("calls");
        let top = |steps: &str| {
            project.write("a/entries.notation", &ENTRIES.replace("return RootOf(node)", steps));
            let units = project.with(PAGE, |outside, web| outside.units(web)).expect("they read");
            units.into_iter().find(|read| read.unit.unit == "top").expect("it is there").unit
        };
        let uses = |steps: &str| top(steps).uses.into_iter().collect::<Vec<_>>();
        assert_eq!(uses("return RootOf(node)"), ["a:root"]);
        assert_eq!(uses("return RootOf(Missing(node))"), ["a:root", "operations:Missing"]);
        // What ECMA-262 defines is a unit there, and what the notation has a word for is called by its name.
        assert_eq!(uses("return ToObject(node)"), ["a:root", "ecma262:sec-toobject"]);
        assert_eq!(uses("return new thing { [[a]]: node }"), ["a:root", "operations:a new thing"]);
        assert_eq!(uses("return ? node.[[Get]](\"x\")"), ["a:root", "operations:[[Get]]"]);
        let missing = |outside: &Outside, web: &Web| {
            let found = outside.names.missing(&web.name);
            Ok(found
                .into_iter()
                .map(|(name, callers)| (name, callers.into_iter().map(str::to_string).collect()))
                .collect::<Vec<(String, Vec<String>)>>())
        };
        let found = project.with(PAGE, missing).expect("they read");
        assert_eq!(found, [("[[Get]]".to_string(), vec!["FindTheTop".to_string()])]);
    }

    /// spec 004 FR25: an operation that steps call and nothing defines is a unit, in the first text that calls it, so that a text is not done while its steps stop there, though each
    /// of its own units is read. One that another text defines waits for that text.
    #[test]
    fn what_steps_call_and_nothing_defines_is_a_unit() {
        let project = Project::new("operations");
        let states = |steps: &str| {
            project.write("a/entries.notation", &ENTRIES.replace("return RootOf(node)", steps));
            let units = project.units().into_iter();
            units.filter(|(unit, _)| unit.starts_with("operations:")).collect::<Vec<_>>()
        };
        let one = |name: &str, waits: &str| (format!("operations:{name}"), waits.to_string());
        assert_eq!(states("return RootOf(node)"), []);
        assert_eq!(
            states("return Missing(OpenABox(node))"),
            [one("Missing", UNDEFINED), one("OpenABox", UNDEFINED)]
        );
        // The words of a definition say its name. The algorithm of the one that is written there is no unit here.
        project.write(
            "b/entries.notation",
            "clause close: To close a box given a _box_:\n\n  operation CloseABox(box)\n    return Missing(box)\n",
        );
        assert_eq!(
            states("return Missing(OpenABox(CloseABox(node)))"),
            [one("Missing", UNDEFINED), one("OpenABox", &format!("{ELSEWHERE}b#open"))]
        );
        // `Missing` is that of the text which comes first; both call it.
        let of_second = |outside: &Outside, _: &Web| {
            let web = &outside.library.webs[1];
            let own =
                |outside: &Outside| outside.names.missing_here(&web.name).into_keys().collect::<Vec<_>>();
            Ok((outside.names.missing(&web.name).len(), own(outside)))
        };
        assert_eq!(project.with(PAGE, of_second).unwrap(), (1, vec![]));
        states("return RootOf(node)");
        assert_eq!(project.with(PAGE, of_second).unwrap(), (1, vec!["Missing".to_string()]));
        // One that a phrasebook declares for the host is a unit of its text, whoever calls it, until a module of the host has it; a test's list is none.
        let book = format!("{BOOK}[host]\ntop: host operation Missing(node)\n");
        let of_both = |outside: &Outside, _: &Web| {
            let of = |web: &Web| outside.names.missing_here(&web.name).into_iter();
            let all = outside.library.webs.iter().flat_map(|web| of(web).map(|one| (web.name.clone(), one)));
            Ok(all
                .map(|(text, (name, callers))| format!("{text}: {name} for {callers:?}"))
                .collect::<Vec<_>>())
        };
        let declared = ["a: Missing for {\"CloseABox\"}"];
        assert_eq!(project.with_book(&book, PAGE, of_both).unwrap(), declared);
        let module = "def own := [(n%\"Missing\", keep)]\n";
        project.write("lean/Web/BoxesTest.lean", module);
        assert_eq!(project.with_book(&book, PAGE, of_both).unwrap(), declared);
        project.write("lean/Web/Boxes.lean", module);
        assert_eq!(project.with_book(&book, PAGE, of_both).unwrap(), [""; 0]);
    }

    /// spec 004 FR25: a table that an entry has is defined, and one that no text has is a unit like an operation that nothing defines.
    #[test]
    fn tables_of_the_texts_are_defined() {
        let project = Project::new("tables");
        let steps = "if #isInTable(~nodes/table-1~, 1, node) then return true\n    if #isInTable(~kinds~, 1, node) then return true\n    return false";
        project.write("a/entries.notation", &ENTRIES.replace("return RootOf(node)", steps));
        let missing = |outside: &Outside, web: &Web| {
            Ok(outside.names.missing(&web.name).into_keys().collect::<Vec<String>>())
        };
        assert_eq!(project.with(PAGE, missing).unwrap(), ["table kinds", "table nodes/table-1"]);
        let table = |id: &str| {
            format!(
                "data {id}: the kinds of nodes\n\n  table {id} (\"Kind\")\n    \"leaf\"\n    \"branch\"\n"
            )
        };
        project.write("a/tables.notation", &[table("kinds"), table("nodes/table-1")].join("\n"));
        assert_eq!(project.with(PAGE, missing).unwrap(), [""; 0]);
    }

    /// spec 020 FR1, spec 004 FR25: whoever asks which operations are missing reads no page, and hears the same: what an entry defines is known by its name
    /// without the paragraph that it quotes.
    #[test]
    fn names_are_known_without_the_page() {
        let project = Project::new("names");
        let steps = ENTRIES.replace("return RootOf(node)", "return RootOf(Missing(Keep(node)))");
        let keep =
            "prose nodes: A user agent must keep every node.\n\n  operation Keep(node)\n    return node\n";
        project.write("a/entries.notation", &format!("{steps}\n{keep}"));
        let missing = |outside: &Outside, web: &Web| {
            Ok(outside.names.missing(&web.name).into_keys().collect::<Vec<String>>())
        };
        for page in [Some(Standard::parse(PAGE).expect("it reads")), None] {
            assert_eq!(project.with_all(BOOK, page, missing).expect("they read"), ["Missing"]);
        }
    }

    /// spec 004 FR25: a link into ECMA-262 leads to the units of what it is to, and one to what is not there leaves its unit open.
    #[test]
    fn links_lead_to_units_of_ecma262() {
        let project = Project::new("links");
        let to = |id: &str| format!("<a href=ecma262#{id}>it</a>");
        let page = PAGE.replace(
            "<li>Return",
            &format!(
                "<li>Use {} {} {}.<li>Return",
                to("sec-object-type"),
                to("sec-overview"),
                to("sec-nowhere")
            ),
        );
        let units = project.with(&page, |outside, web| outside.units(web)).expect("they read");
        let top = units.into_iter().find(|read| read.unit.unit == "top").expect("it is there").unit;
        let uses: Vec<String> = top.uses.into_iter().filter(|used| used.starts_with("ecma262")).collect();
        assert_eq!(uses, ["ecma262:sec-nowhere", "ecma262:sec-object-type/prose-1"]);
    }

    /// spec 020 FR1, spec 004 FR25, spec 010 FR7: a correction is read with the steps that it changes. When somebody writes one or changes it, the unit waits
    /// for a second reader again, and it calls what the corrected steps call.
    #[test]
    fn a_correction_is_read_too() {
        let project = Project::new("corrections");
        let agree = || project.with(PAGE, |outside, web| agree(outside, "reader", web, &[])).expect("read");
        agree();
        assert_eq!((project.state("top"), project.state("root")), (String::new(), String::new()));
        let write = |becomes: &str| {
            let text = format!(
                "correction roots\n  in top FindTheTop\n  step 1\n    return RootOf(node)\n  becomes\n    {becomes}\n"
            );
            project.write("a/corrections.txt", &text);
        };
        for becomes in ["return node", "return Missing(node)"] {
            write(becomes);
            assert_eq!(project.state("top"), SECOND);
            agree();
            assert_eq!(project.state("top"), "");
        }
        let units = project.with(PAGE, |outside, web| outside.units(web)).expect("they read");
        let top = units.iter().find(|read| read.unit.unit == "top").expect("it is there");
        assert!(top.unit.uses.contains("operations:Missing"));
        assert!(top.as_.contains("correction roots\n  in top FindTheTop"), "{}", top.as_);
        // One of a sentence's entry is the sentence's, and the steps without a correction are read by their wordings again.
        let text = "correction roots\n  in root RootOf\n  step 1\n    return TheSame(node)\n  becomes\n    return node\n";
        project.write("a/corrections.txt", text);
        assert_eq!((project.state("top"), project.state("root")), (String::new(), SECOND.into()));
        // What it would add is a helper beside the text.
        project.write(
            "a/corrections.txt",
            "correction roots\n  in root\n  adds\n    operation Other(node)\n      return node\n",
        );
        assert!(project.with(PAGE, |outside, web| outside.units(web)).is_err());
        // A helper is ours: what would be corrected there is written there.
        project.write(
            "a/corrections.txt",
            "correction same\n  in root TheSame\n  step 1\n    return node\n  becomes\n    return null\n",
        );
        let error = project.with(PAGE, |outside, web| outside.units(web)).err().expect("it is refused");
        assert!(format!("{error:#}").contains("a correction of TheSame, which is ours"), "{error:#}");
    }

    /// spec 004 FR25: what an entry leaves out, or a helper that is called, is not done.
    #[test]
    fn a_unit_with_a_step_that_is_left_out_waits() {
        let project = Project::new("left-out");
        let agree = || project.with(PAGE, |outside, web| agree(outside, "reader", web, &[])).expect("read");
        project.write(
            "a/entries.notation",
            &ENTRIES.replacen("    return node\n", "    untranscribed\n    return node\n", 1),
        );
        agree();
        assert_eq!(project.state("root"), LEFT_OUT_THERE);
        project.write(
            "a/entries.notation",
            &ENTRIES.replacen("    return TheSame(node)\n", "    untranscribed\n    return node\n", 1),
        );
        agree();
        assert_eq!(project.state("root"), format!("{SECOND}; {LEFT_OUT_THERE}"));
    }

    /// spec 004 FR25: of a text of several pages, each unit is from the page that it is in, one under a heading without an id too, whose
    /// name says nothing about the page.
    #[test]
    fn units_say_which_page_they_are_from() {
        let root = std::env::temp_dir().join(format!("lean-web-pages-of-units-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let pages = [
            ("spec.html", "<h1>Shapes</h1><nav><a href=\"b.html\">B</a> <a href=\"a.html\">A</a></nav>"),
            (
                "a.html",
                "<h1>Appendix A</h1><p>Do this:</p><ol>Stray<li>Return 1.</ol><p>It must be round.</p>",
            ),
            (
                "b.html",
                "<h1 id=b>B</h1><p>A <dfn id=shape>shape</dfn> is a string.</p><div><p>It must be so.</div>",
            ),
            ("c.html", "<h1>Changes</h1>"),
        ];
        let mut own = Vec::new();
        for (name, text) in pages {
            std::fs::write(root.join(name), text).unwrap();
            own.push(root.join(name));
        }
        let page = notation::library::tree(&own).map(Standard::of).unwrap();
        std::fs::remove_dir_all(&root).unwrap();
        let project = Project::new("pages");
        project.write("a/entries.notation", "");
        let units = project.with_standard(page, |outside, web| outside.units(web)).unwrap();
        let shown: Vec<(&str, &str)> = units
            .iter()
            .map(|Read { unit, .. }| {
                (&*unit.unit, unit.page.file_name().and_then(|name| name.to_str()).unwrap())
            })
            .collect();
        assert_eq!(
            shown,
            [
                ("appendix-a/1", "a.html"),
                ("shape", "b.html"),
                ("b/requirement-1", "b.html"),
                ("appendix-a/requirement-1", "a.html"),
                ("appendix-a/lost-1", "a.html"),
            ]
        );
    }
}
