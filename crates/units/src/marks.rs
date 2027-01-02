//! What makes a sentence true here that stands outside of the steps, tables and grammars (spec 010 FR12).
//!
//! In the layout such a sentence has a mark in front of its words, `<p>{{= Ecma.Terms.is_an_object}}Each instance of …`:
//!
//! | Mark | What it says |
//! |---|---|
//! | `Ecma.Terms.is_an_object, Ecma.Property` | These definitions and theorems of our Lean are what the sentence says. |
//! | `steps`, `steps sec-toobject` | The steps of its clause do it, or those of the clauses that are named. |
//! | `data`, `data table-x` | The data of its clause says it (facts, tables, grammar), or that of the ones that are named. |
//! | `words the ASCII word characters` | The phrasebook says what these words mean, and the steps that have them are read so. |
//! | `text ecma402#sup-date.prototype.tolocalestring` | Another text says it, which is one of the inputs: the section there. |
//! | `choice`, `choice sec-math.random` | It leaves something open, and `docs/open-points.md` says what is chosen there. |
//! | `issue descriptions-in-tables` | The text says something else elsewhere, and that page of `docs/spec-issues/` has it. |
//! | `reader` | It explains something to the person who reads: it asks for nothing and defines nothing that is used. |
//! | `head` | It introduces what stands under it, which has its own unit. |
//! | `out <reason>` | It is not to be done, for a reason that is one of `REASONS`. |
//!
//! What rests on several of these has them all, with `; ` between them: `Ecma.Machine.isRecordOf; data table-iterator-record-fields`.
//!
//! Sentences that mean the same wherever they stand have their mark in the phrasebook, under `[sentences]`.
//!
//! `gen --check` looks for everything that a mark names (`known.rs`). Whether it is the right mark is for a second agent to say, whose
//! reading `readings.txt` keeps with a number for the words, the mark and the Lean. When one of them changes, it has to be read again.
//!
//! Nothing here is about one text only: a sub-project's own document can have such marks, too.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::Path;
use std::sync::OnceLock;

use anyhow::{Context, Result, bail, ensure};

use crate::sentences::{self, Quotation};

/// What a second reader signs: the units that are named, but for those behind `--but`, in which something is wrong or that need another look. So
/// whoever has read three hundred names the few that are not right, and nobody has to name the others.
#[derive(Debug, PartialEq, Eq)]
pub struct Signed<'a> {
    pub names: Vec<&'a str>,
    but: Vec<&'a str>,
}

/// A unit that waits for a second reader, by its name, with its line in `readings.txt`: the name there and its number. Units that say the same can have
/// one line together.
pub type Waiting = (String, (String, u64));

impl<'a> Signed<'a> {
    pub fn of(words: &[&'a str]) -> Result<Signed<'a>> {
        let mut parts = words.split(|word| *word == "--but");
        let (names, but) = (parts.next().unwrap_or_default(), parts.next());
        ensure!(parts.next().is_none(), "`--but` stands once, before all that is not signed");
        ensure!(but.is_none_or(|but| !but.is_empty()), "`--but` needs the units that are not signed");
        let option = words.iter().find(|word| word.starts_with("--") && **word != "--but");
        ensure!(option.is_none(), "signing has no option {}", option.unwrap_or(&""));
        Ok(Signed { names: names.to_vec(), but: but.unwrap_or_default().to_vec() })
    }

    /// The readings to write down, of these units that wait and are named, and how many units are left. `is_named` says whether a name is for a unit. A name
    /// behind `--but` that is for none of them is refused, for a slip there would sign what is wrong. And a reading that one of those behind it has is
    /// signed by nobody else who has it too.
    pub fn of_waiting(
        &self,
        waiting: &[Waiting],
        is_named: impl Fn(&str, &str) -> bool,
    ) -> Result<(BTreeMap<String, u64>, usize)> {
        let is_there = |name: &&&str| waiting.iter().any(|(unit, _)| is_named(unit, name));
        if let Some(name) = self.but.iter().find(|name| !is_there(name)) {
            bail!("`--but {name}` is none of the units that would be signed");
        }
        let is_left = |unit: &str| self.but.iter().any(|name| is_named(unit, name));
        let left: BTreeSet<&str> = waiting
            .iter()
            .filter(|(unit, _)| is_left(unit))
            .map(|(_, (reading, _))| reading.as_str())
            .collect();
        let (open, signed): (Vec<_>, Vec<_>) =
            waiting.iter().partition(|(_, (reading, _))| left.contains(reading.as_str()));
        Ok((signed.into_iter().map(|(_, reading)| reading.clone()).collect(), open.len()))
    }
}

/// Why something that the text asks for is not to be done.
const REASONS: &[&str] = &[
    "how long something takes is not part of what a program does",
    "it is a condition of the license, and the documentation has what that asks for",
    "it says how standards are to be written",
    "it says what others may consider",
    "what a server does is a choice",
    "what an intermediary does is outside of the browser",
    "it is for whoever writes a file, and a reader takes any",
    "it asks something of authors, and nothing of who reads what they make",
    "it is about a user interface, which no program can see",
    "it asks something of tools that check or write documents, or of user agents that are no browser",
    "nothing that a browser or Node does reaches it",
];

/// What a unit waits for whose marks nobody else has read, and what one does whose mark says that it needs nothing: nobody has written anything for that, so that it
/// is no unit that is written.
pub const SECOND: &str = "a second reader";
pub const SECOND_OF_NOTHING: &str = "a second reader of what asks for nothing";

/// Why there is nothing to do, where a mark says so: such a mark stands alone.
pub fn nothing(marks: &[Mark]) -> Option<&'static str> {
    match marks {
        [Mark::Reader] => Some("it explains, and asks for nothing"),
        [Mark::Head] => Some("it only introduces what stands under it"),
        [Mark::Out(why)] => Some(why),
        _ => None,
    }
}

/// What a unit waits for whose mark is all that says that it is done here (spec 006 DEC-26): the Lean that it names was not made of the text by a program, and no comment there quotes the sentence or calls it by
/// its number. Nobody but the one who put the mark there has said so, and it is not written before somebody else has read it. (On Jan 2 2027 there were 35,088 of these among 135,078 units that counted as written: a program had
/// marked every sentence of a clause of C by a comment that only names the clause.)
pub const MARKED: &str = "somebody to hold the Lean against it";

/// What a unit with these marks waits for until a second agent has read them. `is_held` says whether something besides holds the Lean to this very sentence (`Declarations::hold`).
pub fn second(marks: &[Mark], is_held: bool) -> &'static str {
    match nothing(marks) {
        Some(_) => SECOND_OF_NOTHING,
        None if is_held => SECOND,
        None => MARKED,
    }
}

/// Whether it is one of these.
pub fn is_second(waits: &str) -> bool {
    [SECOND, SECOND_OF_NOTHING, MARKED].contains(&waits)
}

/// A sentence, as a comment can be about it and no other one; or a paragraph with its sentences; or a table, a figure, an example, which nobody can quote.
#[derive(Clone, Debug, Default)]
pub struct Sentence<'a> {
    words: &'a str,
    /// What comments call the section that it stands in, `6.5.7p9`, `expr.block.result`, `flow-content`, or itself where it is in none.
    section: String,
    /// Which part of that it is: `2`, `prose-47`.
    part: Option<String>,
    /// Whether the name of the section means it: there is no other sentence, or this is no prose.
    is_alone: bool,
    /// Whether its own name means all of it: it is one sentence, or no prose.
    is_whole: bool,
    /// The text that it is from, as comments cite that: a list of numbers can have several.
    text: Option<String>,
}

impl<'a> Sentence<'a> {
    /// A part of a section by its place there, `6.5.7p9/2`. The number of a paragraph stands behind that of its clause in comments, `6.5.7p9`, and in the names of units there is a point, `6.5.7.p9`.
    pub fn of_unit(words: &'a str, unit: &str, place: usize, is_alone: bool) -> Sentence<'a> {
        let section = match unit.rsplit_once(".p") {
            Some((clause, number)) if number.starts_with(|c: char| c.is_ascii_digit()) => {
                format!("{clause}p{number}")
            }
            _ => unit.to_string(),
        };
        Sentence { words, section, part: Some(place.to_string()), is_alone, is_whole: true, text: None }
    }

    /// The same, of a text that comments call so: `rfc9000`.
    pub fn of_text(self, cited: &str) -> Sentence<'a> {
        Sentence { text: Some(cited.to_string()), ..self }
    }

    /// A unit that is called so itself, `interval`, `flow-content/prose-47`. Where it is prose of several sentences, its name says nothing of each, and these have numbers of their own, `flow-content/prose-47/2`.
    pub fn of_itself(words: &'a str, unit: &str, is_prose: bool) -> Sentence<'a> {
        let (section, part) = match unit.rsplit_once('/') {
            Some((section, part)) => (section, Some(part.to_string())),
            None => (unit, None),
        };
        let is_whole = !is_prose || sentences::of_paragraph(words).len() <= 1;
        Sentence { words, section: section.to_string(), part, is_alone: false, is_whole, text: None }
    }

    /// Whether a comment in a file about this text names it, and which of its sentences by their numbers.
    fn named(&self, said: &str, of_file: Option<&str>) -> (bool, BTreeSet<usize>) {
        let (mut is_named, mut places) = (false, BTreeSet::new());
        // Of a word or a number that is in every text nobody can say that it is a name, unless a sign stands before it or a part behind it.
        let is_a_name = self.section.len() > 2
            && self.section.contains(|c: char| c.is_ascii_digit() || matches!(c, '.' | '/' | '#'));
        let lists = crate::numbers::lists(said);
        for (at, _) in said.match_indices(&self.section).filter(|_| !self.section.is_empty()) {
            let (before, rest) = (said[..at].chars().next_back(), &said[at + self.section.len()..]);
            if before.is_some_and(|c| c.is_alphanumeric() || matches!(c, '.' | '_' | '-' | '/')) {
                continue;
            }
            // In a list a short one is a name, too, and of the text that stands before it.
            let list = lists.iter().find(|list| list.contains(&at));
            let text =
                list.and_then(|list| crate::numbers::text_at(said, list, at).or(of_file.map(str::to_string)));
            if self.text.is_some() && text.is_some() && self.text != text {
                continue;
            }
            let is_a_name = is_a_name || matches!(before, Some('#' | '§')) || list.is_some();
            // The pages of OpenType have another sign in front of a place, `hhea#:1`.
            let parts = rest.strip_prefix(['/', ':']).map(|rest| parts_of(rest, &self.section));
            match (parts.filter(|parts| !parts.is_empty()), &self.part) {
                (Some(parts), Some(own)) if is_a_name || own.contains('-') => match parts.get(own) {
                    Some(some) if some.is_empty() => is_named = true,
                    some => places.extend(some.into_iter().flatten()),
                },
                (Some(parts), None) if is_a_name => {
                    places.extend(parts.keys().filter_map(|part| part.parse::<usize>().ok()));
                }
                (None, part) if is_a_name && !goes_on(rest) => is_named |= self.is_alone || part.is_none(),
                _ => {}
            }
        }
        (is_named, places)
    }
}

/// Whether a name is a longer one: `4.2` in front of `.1`, and not in front of a full stop.
fn goes_on(rest: &str) -> bool {
    let mut next = rest.chars();
    match next.next() {
        Some('.') => next.next().is_some_and(char::is_alphanumeric),
        Some(c) => c.is_alphanumeric() || matches!(c, '_' | '-' | '/'),
        None => false,
    }
}

/// How many parts a range can have: `2 to 1000000` is none.
const MOST_PARTS: usize = 500;

/// What a comment names behind a section and a `/`: `3`, `3, 5 and 7 to 9`, `33 to F.3p1/36`, `prose-3/2 and 4, item-5 to item-9`. Each part has those of its sentences that are named, where some are.
fn parts_of(text: &str, section: &str) -> BTreeMap<String, BTreeSet<usize>> {
    let mut found: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    // What was named last: the kind of part, `prose-` or none, with its number, and the number of a sentence in it.
    let (mut kind, mut number, mut place): (String, usize, Option<usize>) = (String::new(), 0, None);
    let (mut is_first, mut is_range, mut rest) = (true, false, text);
    // Whether the section stands before this part again, `to 6.5.7p9/5`: then it is one, whatever follows.
    let mut is_named = false;
    loop {
        let end = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '-').unwrap_or(rest.len());
        let digits = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
        // `3`, or `prose-3`, `cell-4-3`.
        let (own, start) = match digits {
            0 => (&rest[..end], rest[..end].trim_end_matches(|c: char| c.is_ascii_digit()).len()),
            _ => (&rest[..digits], 0),
        };
        let (of, behind) = (&own[..start], &rest[own.len()..]);
        let Ok(at) = own[start..].parse::<usize>() else {
            // `intro` has no number, and its sentences have theirs: `intro/2 and 3, item-1`, `intro, item-1`.
            if is_first && !own.is_empty() {
                let own = found.entry(own.to_string()).or_default();
                let inside = behind.strip_prefix('/');
                let others = inside.or_else(|| behind.strip_prefix(", ")).map(|rest| parts_of(rest, section));
                let (places, others): (Vec<_>, Vec<_>) = others
                    .unwrap_or_default()
                    .into_iter()
                    .partition(|(part, _)| part.parse::<usize>().is_ok());
                if inside.is_some() {
                    own.extend(places.iter().filter_map(|(place, _)| place.parse::<usize>().ok()));
                }
                found.extend(others);
            }
            return found;
        };
        // In a list, `3, 9.2` goes on with another section, and `3, 5 bytes` with no part.
        let is_end = || {
            behind.is_empty()
                || behind.starts_with([',', ';', ')', ']', ':', '`', '"', '-', '–', '/'])
                || behind.starts_with(" and ")
                || behind.starts_with(" to ")
                || behind.starts_with('.') && !behind[1..].starts_with(|c: char| c.is_ascii_digit())
        };
        if !of.is_empty() && !of.ends_with('-') || of.is_empty() && !is_first && !is_named && !is_end() {
            return found;
        }
        // All of a range are meant, of one kind.
        let all = |last: usize| {
            if is_range && last < at && at - last < MOST_PARTS { last + 1..=at } else { at..=at }
        };
        match place {
            Some(last) if of.is_empty() => {
                found.entry(format!("{kind}{number}")).or_default().extend(all(last));
                place = Some(at);
            }
            _ => {
                let own = if of.is_empty() || of == kind { all(number) } else { at..=at };
                if !of.is_empty() {
                    kind = of.to_string();
                }
                for at in own {
                    found.entry(format!("{kind}{at}")).or_default();
                }
                (number, place) = (at, None);
            }
        }
        // A sentence of it, or what comes next.
        is_first = place.is_none() && behind.starts_with('/');
        if is_first {
            (place, is_range, rest) = (Some(0), false, &behind[1..]);
            is_named = false;
            continue;
        }
        let next = [
            (" to ", true),
            ("–", true),
            ("-", true),
            (", and ", false),
            (", ", false),
            (",", false),
            (" and ", false),
        ];
        let Some((after, range)) =
            next.iter().find_map(|(sign, range)| Some((behind.strip_prefix(sign)?, *range)))
        else {
            return found;
        };
        is_range = range;
        let again = after.strip_prefix(section).and_then(|after| after.strip_prefix(['/', ':']));
        is_named = again.is_some();
        rest = again.unwrap_or(after);
    }
}
/// What a mark says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mark {
    Lean(Vec<String>),
    Steps(Vec<String>),
    Data(Vec<String>),
    Words(String),
    Text(String),
    Choice(Vec<String>),
    Issue(Vec<String>),
    Reader,
    Head,
    Out(&'static str),
}

/// The marks of a sentence.
pub fn marks(text: &str) -> Result<Vec<Mark>> {
    let marks: Vec<Mark> = text.split("; ").map(Mark::read).collect::<Result<_>>()?;
    let is_alone = |mark: &Mark| matches!(mark, Mark::Reader | Mark::Head | Mark::Out(_));
    ensure!(
        marks.len() == 1 || !marks.iter().any(is_alone),
        "`{text}` says that there is nothing to do, and what does it"
    );
    Ok(marks)
}

impl Mark {
    fn read(text: &str) -> Result<Mark> {
        let (word, rest) = text.split_once(' ').unwrap_or((text, ""));
        let names =
            || rest.split(", ").filter(|name| !name.is_empty()).map(str::to_string).collect::<Vec<_>>();
        Ok(match word {
            "steps" => Mark::Steps(names()),
            "data" => Mark::Data(names()),
            "words" if !rest.is_empty() => Mark::Words(rest.to_string()),
            "text" => Mark::Text(rest.to_string()),
            "choice" => Mark::Choice(names()),
            "issue" if !rest.is_empty() => Mark::Issue(names()),
            "reader" if rest.is_empty() => Mark::Reader,
            "head" if rest.is_empty() => Mark::Head,
            "out" => {
                let reason = REASONS.iter().find(|reason| **reason == rest);
                Mark::Out(reason.with_context(|| format!("no reason to leave something out: `{rest}`"))?)
            }
            _ => {
                let names: Vec<String> = text.split(", ").map(str::to_string).collect();
                // `«new Suspending»` is one name.
                let is_name = |name: &String| {
                    let outside =
                        name.split('«').map(|part| part.split_once('»').map_or(part, |part| part.1));
                    name.contains('.') && !outside.collect::<String>().contains(' ')
                };
                ensure!(names.iter().all(is_name), "not a mark: `{text}`");
                Mark::Lean(names)
            }
        })
    }

    /// The ids of the text that it names.
    pub fn ids(&self) -> &[String] {
        match self {
            Mark::Steps(ids) | Mark::Data(ids) | Mark::Choice(ids) => ids,
            _ => &[],
        }
    }
}

/// The definitions and theorems of the project's Lean by their whole names, each with its comment and what it states. The hypotheses that it
/// has from its sections stand in front.
#[derive(Default)]
pub struct Declarations {
    by_name: BTreeMap<String, Beside>,
}

/// What a declaration says, with the comments in front of it and in it.
struct Beside {
    /// Without the numbers of sentences there, which no signature is about (`numbers`).
    said: String,
    all: String,
    /// Whether a program has written it from the text.
    is_generated: bool,
    /// The one text that its file is about, by the first comment there: that of the numbers of sentences before which no other one stands.
    text: Option<String>,
    /// What it quotes, and all of it in one line. Only marks that nobody else has read ask for these.
    quotations: OnceLock<Vec<Quotation>>,
    line: OnceLock<String>,
}

impl Beside {
    fn of(said: String, is_generated: bool, text: Option<String>) -> Beside {
        let (all, said) = (said.clone(), crate::numbers::without_lists(&said));
        Beside { said, all, is_generated, text, quotations: OnceLock::new(), line: OnceLock::new() }
    }

    fn quotations(&self) -> &[Quotation] {
        self.quotations.get_or_init(|| sentences::quotations(&self.said, None))
    }

    fn line(&self) -> &str {
        self.line.get_or_init(|| self.all.split_whitespace().collect::<Vec<_>>().join(" "))
    }
}

/// The words that declare something. `idl_fragment` defines what a text declares in IDL (`lean/Web/Meta/Fragment.lean`).
const DECLARE: &[&str] =
    &["theorem", "def", "structure", "inductive", "abbrev", "instance", "class", "opaque", "idl_fragment"];

/// The words with which a declaration goes on at the start of a line, also behind an empty one.
const GOES_ON: &[&str] = &["where", "deriving", "termination_by", "decreasing_by", "with", "|"];

/// How the options start that only say how long Lean may look at a declaration, and what it warns of.
const LIMITS: &[&str] = &["max", "exponentiation", "linter", "explore"];

/// The words of other commands that can stand right behind a declaration, without an empty line. One that is missing here does no harm: its line
/// then belongs to the declaration in front of it, which only has more to read.
const BEGINS: &[&str] = &[
    "attribute",
    "axiom",
    "end",
    "example",
    "include",
    "local",
    "mutual",
    "namespace",
    "noncomputable",
    "omit",
    "open",
    "partial",
    "private",
    "protected",
    "scoped",
    "section",
    "set_option",
    "unsafe",
    "variable",
];

/// A piece of Lean with spaces in the place of what is no code: comments, and what is in strings and characters. A place in the one, in bytes, is the
/// same place in the other.
struct Code {
    text: String,
    /// Where the comments are, but for those in other ones and those of a line.
    comments: Vec<Range<usize>>,
    /// Those of a line, `-- …`.
    of_lines: Vec<Range<usize>>,
}

/// Where the comments of a piece of Lean are, in their order.
pub(crate) fn comments_of(lean: &str) -> Vec<Range<usize>> {
    let Code { mut comments, of_lines, .. } = Code::of(lean);
    comments.extend(of_lines);
    comments.sort_by_key(|own| own.start);
    comments
}

impl Code {
    fn of(lean: &str) -> Code {
        let mut code =
            Code { text: String::with_capacity(lean.len()), comments: Vec::new(), of_lines: Vec::new() };
        let mut at = 0;
        while let Some(c) = lean[at..].chars().next() {
            let rest = &lean[at..];
            let is_in_name = code.text.ends_with(is_of_name);
            let (len, mark) = if rest.starts_with("--") {
                let len = rest.find('\n').unwrap_or(rest.len());
                code.of_lines.push(at..at + len);
                (len, 0)
            } else if rest.starts_with("/-") {
                let len = end_of_comment(rest);
                code.comments.push(at..at + len);
                (len, 0)
            } else {
                // The marks around a string and a character stay.
                let quoted = match c {
                    '"' => end_of_string(rest),
                    'r' if !is_in_name => end_of_raw_string(rest),
                    '\'' if !is_in_name => end_of_character(rest),
                    _ => None,
                };
                (quoted.unwrap_or(0), 1)
            };
            if len == 0 {
                code.text.push(c);
                at += c.len_utf8();
                continue;
            }
            for (i, byte) in rest.bytes().enumerate().take(len) {
                let stays = byte == b'\n' || i < mark || i >= len - mark;
                code.text.push(if stays { char::from(byte) } else { ' ' });
            }
            at += len;
        }
        code
    }

    /// The comment that a place is in, or starts.
    fn comment_at(&self, at: usize) -> Option<&Range<usize>> {
        let i = self.comments.partition_point(|comment| comment.end <= at);
        self.comments.get(i).filter(|comment| comment.start <= at)
    }
}

/// Whether a character can be in a name.
fn is_of_name(c: char) -> bool {
    c.is_alphanumeric() || "_?!'".contains(c)
}

/// How long the comment is that a text starts with. It can have others in it.
fn end_of_comment(text: &str) -> usize {
    let (mut depth, mut at) = (0_usize, 0);
    while let Some(next) = text[at..].find("/-").into_iter().chain(text[at..].find("-/")).min() {
        depth = if text[at + next..].starts_with("/-") { depth + 1 } else { depth - 1 };
        at += next + 2;
        if depth == 0 {
            return at;
        }
    }
    text.len()
}

/// How long the string is that a text starts with, if it is one.
fn end_of_string(text: &str) -> Option<usize> {
    let mut escaped = false;
    for (i, c) in text.char_indices().skip(1) {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '"' => return Some(i + 1),
            _ => {}
        }
    }
    None
}

/// The same for `r"…"` and `r#"…"#`, in which nothing is escaped.
fn end_of_raw_string(text: &str) -> Option<usize> {
    let hashes = text[1..].chars().take_while(|c| *c == '#').count();
    let start = 1 + hashes;
    let inner = text[start..].strip_prefix('"')?;
    let end = format!("\"{}", "#".repeat(hashes));
    inner.find(&end).map(|at| start + 1 + at + end.len())
}

/// The same for a character: `'"'` or `'\n'`.
fn end_of_character(text: &str) -> Option<usize> {
    let mut chars = text.char_indices().skip(1);
    match (chars.next()?, chars.next()?) {
        ((_, '\\'), _) => chars.take(9).find(|(_, c)| *c == '\'').map(|(i, _)| i + 1),
        (_, (i, '\'')) => Some(i + 1),
        _ => None,
    }
}

/// The line behind the last one of a declaration whose first line is in front of `from`, in lines of code without comments. It goes on over what is
/// indented, also behind empty lines, with one of its own words at the start of a line, and with what nobody knows: a reading never says less than
/// the Lean does.
fn end_of(code: &[&str], from: usize) -> usize {
    let mut end = from;
    for (i, line) in code.iter().enumerate().skip(from) {
        if line.trim().is_empty() {
            continue;
        }
        let mut words = line.split_whitespace();
        let word = words.next().unwrap_or_default();
        let is_command = word == "deriving" && words.next() == Some("instance");
        let goes_on = GOES_ON.contains(&word) && !is_command;
        let is_unknown = i == end
            && !is_command
            && !line.starts_with(['@', '#'])
            && !DECLARE.contains(&word)
            && !BEGINS.contains(&word);
        if !(line.starts_with([' ', '\t']) || goes_on || is_unknown) {
            break;
        }
        end = i + 1;
    }
    end
}

impl Declarations {
    /// Read the Lean under a directory, without what is generated.
    pub fn of(root: &Path) -> Result<Declarations> {
        let mut out = Declarations::default();
        out.read(root)?;
        Ok(out)
    }

    /// Add those of the modules under a directory.
    pub fn read(&mut self, root: &Path) -> Result<()> {
        let mut open = vec![root.to_path_buf()];
        while let Some(directory) = open.pop() {
            // Whoever asks for a declaration says so (`said`), and all of them are read for that.
            for path in crate::tree::entries(&directory)? {
                if asked::known::is_dir(&path) && !path.ends_with("Gen") {
                    open.push(path);
                } else if path.extension().is_some_and(|end| end == "lean") {
                    self.add(&crate::tree::text(&path)?);
                }
            }
        }
        Ok(())
    }

    /// Add what programs have written of texts under a directory, in the folders `Gen`.
    pub fn read_generated(&mut self, root: &Path) -> Result<()> {
        let mut open = vec![(root.to_path_buf(), false)];
        while let Some((directory, is_generated)) = open.pop() {
            for path in crate::tree::entries(&directory)? {
                if asked::known::is_dir(&path) {
                    let is_generated = is_generated || path.ends_with("Gen");
                    open.push((path, is_generated));
                } else if is_generated && path.extension().is_some_and(|end| end == "lean") {
                    self.add_generated(&crate::tree::text(&path)?);
                }
            }
        }
        Ok(())
    }

    /// The declarations of a file that somebody has written.
    pub fn add(&mut self, text: &str) {
        self.add_as(text, false);
    }

    /// Those of a module that a program writes from the text.
    pub fn add_generated(&mut self, text: &str) {
        self.add_as(text, true);
    }

    fn add_as(&mut self, text: &str, is_generated: bool) {
        let of_file = comments_of(text).first().and_then(|first| {
            crate::citations::text_of_a_file(
                text.get(first.clone())?.trim_matches(['/', '-', '!', ' ', '\n']),
            )
        });
        let own = Declared::of(text).into_iter();
        self.by_name.extend(own.map(|own| (own.name, Beside::of(own.said, is_generated, of_file.clone()))));
    }

    /// What a declaration says.
    pub fn said(&self, name: &str) -> Option<&str> {
        asked::note(&format!("lean {name}"));
        self.by_name.get(name).map(|own| own.said.as_str())
    }

    /// Whether something besides a mark holds the Lean that it names to this very sentence: a program has made it of the text, or its comment quotes the sentence or calls it by its number. What only names the
    /// clause says where the Lean for it is, and not that somebody has held this one sentence to it. Where a paragraph is the unit, each of its sentences has to be quoted or called by its number beside one of the names.
    pub fn hold(&self, marks: &[Mark], sentence: &Sentence<'_>) -> bool {
        let names =
            marks.iter().filter_map(|mark| if let Mark::Lean(names) = mark { Some(names) } else { None });
        let own = names.flatten().filter_map(|name| {
            asked::note(&format!("lean {name}"));
            self.by_name.get(name)
        });
        let own: Vec<&Beside> = own.collect();
        let mut places = BTreeSet::new();
        for beside in &own {
            let (is_named, some) = sentence.named(beside.line(), beside.text.as_deref());
            if beside.is_generated || is_named && sentence.is_whole {
                return true;
            }
            places.extend(some);
        }
        sentences::account_for_each(own.iter().flat_map(|own| own.quotations()), &places, sentence.words)
    }
}

/// A declaration where it stands, or a constructor or a field of one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declared {
    pub name: String,
    /// The lines from its comment to its end, the first of the file being 0.
    pub lines: Range<usize>,
    /// What `Declarations` has of it: its comment and what it states, with what it has from its sections in front.
    pub said: String,
}

impl Declared {
    /// Those of a file, each behind its constructors and fields.
    pub fn of(text: &str) -> Vec<Declared> {
        let mut found = Vec::new();
        let lines: Vec<&str> = text.lines().collect();
        // Where each line starts.
        let places: Vec<usize> =
            std::iter::once(0).chain(text.match_indices('\n').map(|(at, _)| at + 1)).collect();
        let place = |line: usize| places.get(line).copied().unwrap_or(text.len()).min(text.len());
        let all = Code::of(text);
        // What stands behind a comment that starts with the line or in front of it is at the start of a line, too.
        let at_start =
            |(i, line)| if all.comment_at(place(i)).is_some() { str::trim_start(line) } else { line };
        let code: Vec<&str> = all.text.lines().enumerate().map(at_start).collect();
        // The namespaces and sections that are open; a section adds nothing to a name.
        let mut open: Vec<Scope> = vec![Scope::default()];
        // What `include … in` and `omit … in` say of the next declaration.
        let (mut included, mut omitted): (Vec<String>, Vec<String>) = (vec![], vec![]);
        // Where the next declaration starts: with its comment, its attributes, or what is open for it only.
        let mut first: Option<usize> = None;
        let mut i = 0;
        while i < code.len() {
            let start = i;
            let line = code[start];
            i += 1;
            let is_comment =
                all.comment_at(place(start)).is_some_and(|comment| comment.start == place(start));
            if is_comment && lines[start].starts_with("/--") {
                first.get_or_insert(start);
            }
            if line.trim().is_empty() {
                continue;
            }
            let words: Vec<&str> = line.split_whitespace().collect();
            let is_inner = line.starts_with([' ', '\t']);
            match (words[0], words.get(1).copied()) {
                _ if is_inner => {}
                ("namespace", name) => {
                    open.push(Scope { name: name.map(str::to_string), ..Scope::default() });
                    continue;
                }
                ("section" | "mutual", _) | ("noncomputable" | "public", Some("section")) => {
                    open.push(Scope::default());
                    continue;
                }
                ("end", _) => {
                    open.pop();
                    continue;
                }
                (word @ ("variable" | "include" | "omit"), _) => {
                    i += code[i..].iter().take_while(|line| line.starts_with(' ')).count();
                    let from = place(start) + word.len();
                    let (said, code) = (text[from..place(i)].trim_end(), all.text[from..place(i)].trim_end());
                    let scope = open.last_mut().expect("the file itself is one");
                    let names = |said: &str| said.split_whitespace().map(str::to_string).collect::<Vec<_>>();
                    match (word, code.strip_suffix(" in")) {
                        ("variable", None) => scope.variables.extend(binders(said, code)),
                        ("include", None) => scope.included.extend(names(code)),
                        ("omit", None) => scope.omitted.extend(names(code)),
                        ("include", Some(code)) => included.extend(names(code)),
                        ("omit", Some(code)) => omitted.extend(names(code)),
                        _ => {}
                    }
                    continue;
                }
                // What is open for a declaration says what its names mean. An option can change that, too.
                (word @ ("open" | "set_option"), Some(name)) if line.trim_end().ends_with(" in") => {
                    if word == "open" || !LIMITS.iter().any(|limit| name.starts_with(limit)) {
                        first.get_or_insert(start);
                    }
                    continue;
                }
                _ => {}
            }
            // Attributes and modifiers stand in front.
            let declares = words.iter().position(|word| DECLARE.contains(word)).filter(|_| !is_inner);
            let name = declares.map_or("", |at| name_behind(line, at + 1));
            let Some(at) = declares.filter(|_| !name.is_empty()) else {
                if line.starts_with('@') {
                    first.get_or_insert(start);
                    let mut depth = 0_isize;
                    i = (start..code.len())
                        .find(|&j| {
                            let count = |c: char| code[j].matches(c).count() as isize;
                            depth += count('[') - count(']');
                            depth <= 0
                        })
                        .map_or(code.len(), |j| j + 1);
                } else {
                    first = None;
                }
                continue;
            };
            let prefix: String =
                open.iter().filter_map(|scope| scope.name.as_ref()).map(|name| format!("{name}.")).collect();
            // `_root_.Ecma.f` is `Ecma.f`, whatever is open.
            let whole = name.strip_prefix("_root_.").map_or(format!("{prefix}{name}"), str::to_string);
            let end = end_of(&code, i);
            let first = first.take().unwrap_or(start);
            // A theorem is what it states, however it is proved.
            let mut stop = place(end);
            if words[at] == "theorem"
                && let Some(proof) = proof_of(&all.text[place(start)..stop])
            {
                stop = place(start) + proof;
            }
            // Where that word stands in the line, behind the attributes and modifiers, which can have it as a part of one.
            let of_line = &all.text[place(start)..stop];
            let mut keyword = 0;
            for (i, word) in words[..=at].iter().enumerate() {
                keyword += of_line[keyword..].find(word).unwrap_or(0);
                keyword += if i < at { word.len() } else { 0 };
            }
            let of_all = place(first)..stop;
            let said =
                as_it_says(&text[of_all.clone()], &all.text[of_all], place(start) - place(first) + keyword);
            let said = said.trim_end();
            // `include` is about theorems only: a definition has the variables that it names.
            if words[at] == "theorem" {
                included.extend(open.iter().flat_map(|scope| scope.included.iter().cloned()));
                omitted.extend(open.iter().flat_map(|scope| scope.omitted.iter().cloned()));
                included.retain(|name| !omitted.contains(name));
            } else {
                included.clear();
            }
            let variables: Vec<&Variable> = open.iter().flat_map(|scope| scope.variables.iter()).collect();
            let front = front(&variables, &included, &all.text[place(start)..stop]);
            (included, omitted) = (vec![], vec![]);
            // Constructors and fields have names of their own, each with the head of what they are in. What stands at the start of a line behind
            // them is about all of them.
            if matches!(words[at], "structure" | "inductive" | "class") {
                let is_of_head =
                    |(line, code): &(&&str, &&str)| code.starts_with("    ") && line.starts_with("    ");
                let inner = i + lines[i..end].iter().zip(&code[i..end]).take_while(is_of_head).count();
                let is_inner = |line: &&&str| line.is_empty() || line.starts_with([' ', '\t']);
                let last = inner + code[inner..end].iter().take_while(is_inner).count();
                let head = lines[start..inner].join("\n");
                for (name, place) in members(&lines[inner..last], &code[inner..last]) {
                    let place = inner + place.start..inner + place.end;
                    let said = lines[place.clone()].join("\n");
                    let said = format!("{front}{head}\n{}", said.trim_end());
                    found.push(Declared { name: format!("{whole}.{name}"), lines: place, said });
                }
            }
            found.push(Declared { name: whole, lines: first..end, said: format!("{front}{said}") });
        }
        found
    }
}

/// The attributes that only say how a definition is compiled: it says the same with them and without, and whoever has read one has read the other.
const HOW_COMPILED: [&str; 5] = ["inline", "always_inline", "noinline", "macro_inline", "specialize"];

/// A declaration without these attributes, in front of its word at `keyword`. `code` has no comments and strings, and all else at the same place.
fn as_it_says(said: &str, code: &str, keyword: usize) -> String {
    let (mut out, mut done, mut from) = (String::new(), 0, 0);
    while let Some(start) = code[from..keyword].find("@[").map(|at| from + at) {
        // The attributes between the brackets: `inherit_doc a`, `simp`.
        let (mut depth, mut parts, mut begin, mut end) = (0_usize, Vec::new(), start + 2, keyword);
        for (i, c) in code[..keyword].char_indices().skip_while(|(i, _)| *i <= start) {
            match c {
                '[' | '(' => depth += 1,
                ',' if depth == 1 => {
                    parts.push(said[begin..i].trim());
                    begin = i + 1;
                }
                ']' | ')' => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                parts.push(said[begin..i].trim());
                end = i + 1;
                break;
            }
        }
        let says =
            |part: &&&str| !part.split_whitespace().next().is_some_and(|word| HOW_COMPILED.contains(&word));
        let kept: Vec<&str> = parts.iter().filter(says).copied().collect();
        if kept.len() < parts.len() {
            out += &said[done..start];
            done = end;
            if kept.is_empty() {
                // With the space or the end of the line behind it.
                done +=
                    code[end..keyword].chars().next().filter(|c| c.is_whitespace()).map_or(0, char::len_utf8);
            } else {
                out += &format!("@[{}]", kept.join(", "));
            }
        }
        from = end;
    }
    out + &said[done..]
}

/// A namespace or a section that is open, with what it adds to the declarations in it.
#[derive(Default)]
struct Scope {
    name: Option<String>,
    variables: Vec<Variable>,
    included: Vec<String>,
    omitted: Vec<String>,
}

/// One of the brackets after `variable`: `{α β : Type}`, `(h : 0 < n)`, `[DecidableEq α]`.
struct Variable {
    names: Vec<String>,
    text: String,
}

/// The names in a piece of Lean.
fn words_of(text: &str) -> BTreeSet<&str> {
    text.split(|c: char| !is_of_name(c)).filter(|word| !word.is_empty()).collect()
}

/// The brackets of a line `variable …`, found in its code. One without a type only says how a variable that is there is given.
fn binders(said: &str, code: &str) -> Vec<Variable> {
    let (mut out, mut depth, mut start) = (Vec::new(), 0_usize, 0);
    for (i, c) in code.char_indices() {
        if "({[⦃".contains(c) {
            if depth == 0 {
                start = i;
            }
            depth += 1;
        } else if ")}]⦄".contains(c) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                let text = &said[start..i + c.len_utf8()];
                let names = text.split_once(" : ").map(|(names, _)| words_of(names)).unwrap_or_default();
                if text.starts_with('[') || !names.is_empty() {
                    let names = names.into_iter().map(str::to_string).collect();
                    out.push(Variable { names, text: text.to_string() });
                }
            }
        }
    }
    out
}

/// What a declaration has from its sections and does not say itself, in a line of its own: what is included, the instances for what it
/// names, and what the types of these name. Another variable is in its statement by its name.
fn front(all: &[&Variable], included: &[String], statement: &str) -> String {
    // A variable hides those of its name before it.
    let is_hidden = |i: usize, name: &String| all[i + 1..].iter().any(|later| later.names.contains(name));
    let is_there = |i: usize| all[i].names.is_empty() || all[i].names.iter().any(|name| !is_hidden(i, name));
    let there: Vec<&Variable> = (0..all.len()).filter(|&i| is_there(i)).map(|i| all[i]).collect();
    let of_types = |variable: &Variable| -> Vec<String> {
        let words = words_of(&variable.text);
        there
            .iter()
            .flat_map(|other| &other.names)
            .filter(|name| words.contains(name.as_str()))
            .cloned()
            .collect()
    };
    // The names in the statement, and those that are asked for.
    let mut known: BTreeSet<String> = words_of(statement).into_iter().map(str::to_string).collect();
    let mut asked: BTreeSet<String> = included.iter().cloned().collect();
    let mut has = vec![false; there.len()];
    loop {
        let before = asked.len() + has.iter().filter(|has| **has).count();
        known.extend(asked.iter().cloned());
        for (has, variable) in has.iter_mut().zip(&there) {
            let is_instance =
                variable.text.starts_with('[') && of_types(variable).iter().all(|name| known.contains(name));
            if is_instance || variable.names.iter().any(|name| asked.contains(name)) {
                *has = true;
                asked.extend(of_types(variable));
            }
        }
        if asked.len() + has.iter().filter(|has| **has).count() == before {
            break;
        }
    }
    let texts: Vec<&str> =
        there.iter().zip(&has).filter(|(_, has)| **has).map(|(v, _)| v.text.as_str()).collect();
    if texts.is_empty() { String::new() } else { format!("variable {}\n", texts.join(" ")) }
}

/// Where the proof of a theorem starts, in code without comments and strings: at the first `:=` that is in no brackets, unlike that of `(M := M)`, and that no
/// `let` or `have` of the statement has: `let x := 1; x = 1`. Or at its first case, on a line that starts with `  | `; those of a `match` in the
/// statement stand deeper.
fn proof_of(statement: &str) -> Option<usize> {
    let mut depth = 0_usize;
    let mut open = 0_usize;
    let mut word = 0;
    for (i, c) in statement.char_indices() {
        if depth == 0 && statement[i..].starts_with("\n  | ") {
            return Some(i);
        }
        if !is_of_name(c) && c != '.' {
            if depth == 0 && ["let", "have", "letI", "haveI"].contains(&&statement[word..i]) {
                open += 1;
            }
            word = i + c.len_utf8();
        }
        match c {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth = depth.saturating_sub(1),
            ':' if depth == 0 && statement[i..].starts_with(":=") => match open {
                0 => return Some(i),
                _ => open -= 1,
            },
            _ => {}
        }
    }
    None
}

/// The name behind the first `n` words of a line. In `«…»` it can have any signs, also spaces.
fn name_behind(line: &str, n: usize) -> &str {
    let mut rest = line.trim_start();
    for _ in 0..n {
        rest = rest.find(char::is_whitespace).map_or("", |at| rest[at..].trim_start());
    }
    let mut is_quoted = false;
    let end = rest.find(|c: char| {
        is_quoted = c == '«' || is_quoted && c != '»';
        !is_quoted && (c.is_whitespace() || "({[:".contains(c))
    });
    &rest[..end.unwrap_or(rest.len())]
}

/// The fields or constructors among the lines of a declaration, each with where it is, from its comment on.
fn members(lines: &[&str], code: &[&str]) -> Vec<(String, Range<usize>)> {
    let mut starts: Vec<(usize, &str)> = Vec::new();
    let mut comment = None;
    for (i, (line, code)) in lines.iter().zip(code).enumerate() {
        if line.starts_with("  /-") {
            comment.get_or_insert(i);
        }
        let is_first = |inner: &&str| !inner.starts_with(' ') || line.starts_with("  /-");
        let Some(inner) = code.strip_prefix("  ").filter(is_first) else { continue };
        let inner = inner.trim_start().trim_start_matches("| ");
        let name = &inner[..inner.find(|c: char| !is_of_name(c)).unwrap_or(inner.len())];
        if !name.is_empty() {
            starts.push((comment.take().unwrap_or(i), name));
        }
    }
    let ends = starts.iter().skip(1).map(|(start, _)| *start).chain([lines.len()]);
    starts.iter().zip(ends).map(|((start, name), end)| (name.to_string(), *start..end)).collect()
}

/// A number for a text, which is another one when the text is (FNV-1a). A reading keeps that of what was read.
pub fn number_of(text: &str) -> u64 {
    text.bytes()
        .fold(0xCBF2_9CE4_8422_2325, |hash, byte| (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01B3))
}

/// How many lines a declaration has at least for which it is worth saying that it is above.
const LONG: usize = 4;

/// The Lean that marks name, for who reads units on a screen. Many of them name the same declarations, so each stands there in full once, and
/// with the line that names it from then on. Two namespaces can have one with the same line, `inductive Term where`: from the second on these have a number.
#[derive(Default)]
pub struct Once {
    /// The numbers of the texts that were in full, in their order, by the line that names each.
    above: BTreeMap<String, Vec<u64>>,
}

impl Once {
    /// This Lean, without what was in full above.
    pub fn show(&mut self, lean: &str) -> String {
        let mut out: Vec<String> = Vec::new();
        for declaration in declarations(lean) {
            let name = *declaration.iter().find(|line| declares(line)).unwrap_or(&declaration[0]);
            let above = self.above.entry(name.to_string()).or_default();
            let number = number_of(&declaration.join("\n"));
            let known = above.iter().position(|own| *own == number);
            match known {
                Some(place) if declaration.len() >= LONG => out.push(match above.len() {
                    1 => format!("(as above) {name}"),
                    _ => format!("(as above, no. {}) {name}", place + 1),
                }),
                _ => {
                    if known.is_none() {
                        above.push(number);
                        if above.len() > 1 && declaration.len() >= LONG {
                            out.push(format!("(no. {} with this line)", above.len()));
                        }
                    }
                    out.extend(declaration.iter().map(ToString::to_string));
                }
            }
        }
        out.join("\n")
    }
}

/// Whether a line begins a declaration.
fn declares(line: &str) -> bool {
    const WORDS: &[&str] = &[
        "abbrev",
        "axiom",
        "class",
        "def",
        "example",
        "inductive",
        "instance",
        "opaque",
        "structure",
        "theorem",
    ];
    let before = ["private ", "protected ", "noncomputable ", "partial ", "unsafe "];
    let line = before.iter().fold(line, |line, word| line.strip_prefix(word).unwrap_or(line));
    line.split(' ').next().is_some_and(|word| WORDS.contains(&word))
}

/// The lines of some Lean by its declarations, each with the comment and the attributes above it.
fn declarations(lean: &str) -> Vec<Vec<&str>> {
    let mut all: Vec<Vec<&str>> = Vec::new();
    let mut has_name = true;
    let mut is_comment = false;
    for line in lean.lines() {
        let begins = !is_comment && (declares(line) || line.starts_with("/--") || line.starts_with("@["));
        match all.last_mut() {
            Some(last) if !(begins && has_name) => last.push(line),
            _ => {
                all.push(vec![line]);
                has_name = false;
            }
        }
        has_name |= !is_comment && declares(line);
        is_comment = (is_comment || line.starts_with("/--")) && !line.contains("-/");
    }
    all
}

/// The text of a file.
fn read(path: &Path) -> Result<String> {
    asked::read(path).with_context(|| format!("reading {}", path.display()))
}

/// Write a file.
fn write(path: &Path, text: &str) -> Result<()> {
    std::fs::write(path, text).with_context(|| format!("writing {}", path.display()))
}

/// Who has read which sentence: `sec-object-type/definition-1 0123456789abcdef machine`. A line has three words, so a name has `_` for a space
/// there: that of a sentence of the phrasebook, which is its words, and that of a helper such as `initial DOMRectList`. Whoever asks can
/// write the name with its spaces.
#[derive(Clone, Debug, Default)]
pub struct Readings(BTreeMap<String, (u64, String)>);

/// The words at the top of `readings.txt`.
const HEAD: &str = "\
# The sentences outside of lists whose mark a second agent has read: the unit, the number of the words, the mark and the Lean that it
# named then, and the lane of the reader. `notation read --by <lane> <unit> …` writes it. When the number of a sentence changes, it has
# to be read again. A sentence of the phrasebook has its words as its name.
";

impl Readings {
    /// The readings in the directory of a text.
    pub fn at(data: &Path) -> Result<Readings> {
        let path = data.join("readings.txt");
        if !asked::is_file(&path) {
            return Ok(Readings::default());
        }
        let mut out = BTreeMap::new();
        for line in read(&path)?.lines().filter(|line| !line.starts_with('#')) {
            let parts: Vec<&str> = line.split(' ').collect();
            let [unit, number, lane] = parts.as_slice() else { bail!("not a reading: {line}") };
            let number = u64::from_str_radix(number, 16).with_context(|| format!("not a number: {line}"))?;
            out.insert(unit.to_string(), (number, lane.to_string()));
        }
        Ok(Readings(out))
    }

    /// Say that a lane has read these, `Signed::of_waiting`.
    pub fn sign(&mut self, readings: BTreeMap<String, u64>, lane: &str) {
        readings.into_iter().for_each(|(name, number)| self.add(&name, number, lane));
    }

    /// Write them into the directory of a text.
    pub fn write(&self, data: &Path) -> Result<()> {
        self.write_with(data, HEAD)
    }

    /// The same, with other words at the top.
    pub fn write_with(&self, data: &Path, head: &str) -> Result<()> {
        write(&data.join("readings.txt"), &self.show(head))
    }

    /// The file, with these words at the top.
    pub fn show(&self, head: &str) -> String {
        let mut text = head.to_string();
        for (unit, (number, lane)) in &self.0 {
            text += &format!("{unit} {number:016x} {lane}\n");
        }
        text
    }

    /// The lane that has read the unit as it is.
    pub fn by(&self, unit: &str, number: u64) -> Option<&str> {
        self.0.get(&in_one_word(unit)).filter(|(read, _)| *read == number).map(|(_, lane)| lane.as_str())
    }

    /// The names of all that somebody has read.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.0.keys().map(String::as_str)
    }

    /// The number of the unit when somebody read it.
    pub fn number(&self, unit: &str) -> Option<u64> {
        self.0.get(&in_one_word(unit)).map(|(number, _)| *number)
    }

    /// Whether somebody has read the unit as it is.
    pub fn has(&self, unit: &str, number: u64) -> bool {
        self.0.get(&in_one_word(unit)).is_some_and(|(read, _)| *read == number)
    }

    /// Whether somebody has read the unit when it said or meant something else.
    pub fn had(&self, unit: &str, number: u64) -> bool {
        self.0.get(&in_one_word(unit)).is_some_and(|(read, _)| *read != number)
    }

    /// Say that a lane has read the unit as it is.
    pub fn add(&mut self, unit: &str, number: u64, lane: &str) {
        self.0.insert(in_one_word(unit), (number, lane.to_string()));
    }

    /// Take out what is not there any more.
    pub fn keep(&mut self, there: &BTreeSet<String>) {
        let there = in_words(there);
        self.keep_if(|unit| there.contains(unit));
    }

    /// The same, with a question about each name, which has `_` for a space.
    pub fn keep_if(&mut self, is_there: impl Fn(&str) -> bool) {
        self.0.retain(|unit, _| is_there(unit));
    }

    /// The numbers of the lines whose names begin so.
    pub fn numbers<'a>(&'a self, start: &'a str) -> impl Iterator<Item = u64> + 'a {
        self.0.iter().filter(move |(unit, _)| unit.starts_with(start)).map(|(_, (number, _))| *number)
    }

    /// What it has a reading of that is not there any more.
    pub fn gone(&self, there: &BTreeSet<String>) -> Vec<&str> {
        let there = in_words(there);
        self.0.keys().filter(|unit| !there.contains(*unit)).map(String::as_str).collect()
    }
}

/// A name as `readings.txt` has it.
pub fn in_one_word(name: &str) -> String {
    name.replace(' ', "_")
}

fn in_words(names: &BTreeSet<String>) -> BTreeSet<String> {
    names.iter().map(|name| in_one_word(name)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25, spec 006 FR14, DEC-26: a mark is worth something by itself where the Lean that it names is held to its very sentence: a comment there quotes the sentence, or calls it by its number; or a program has made it of
    /// the text. A comment that names the clause says where the Lean for it is, and nothing of each of its sentences.
    #[test]
    fn marks_rest_on_their_own_sentence() {
        let mut lean = Declarations::default();
        let add = |lean: &mut Declarations, name: &str, comment: &str| {
            lean.add(&format!("/-- {comment} -/\ndef {name} := 1\n"))
        };
        for (name, comment) in [
            ("A.clause", "How lids are put on boxes (4.2, 5)."),
            ("A.paragraph", "C23 4.2p1, and 4.3p1."),
            ("A.place", "C23 4.2p1/2 and 7; X.1, 9.1/3 to 5, or §9/8 and 1/2 of it."),
            ("A.range", "C23 4.2p1/2 to 4.2p1/4, F.3p1/33 to F.3p1/36."),
            ("A.last", "C23 9.3p1/1, 9.3p1/3 to 9.3p1/5"),
            ("A.named", "The lid is put on last (boxes.lid.order)."),
            ("A.quoted", "\"a lid is put on the box when all of it is full\" (4.2)."),
            ("A.short", "Every lid has \"a color\" (4.2)."),
            ("A.both", "\"Each box has one lid\", and \"no lid has two boxes\" (4.2)."),
            ("A.first", "\"Each box has one lid.\" (4.2)"),
            ("A.second", "\"No lid has two boxes.\" (4.2)"),
            ("A.link", "The box of a lid (#lid)."),
            ("A.page", "What a color line is (`colr#color-lines:3,4`, and `svg#colors`)."),
        ] {
            add(&mut lean, name, comment);
        }
        // What a program has made in a sub-project stands in a folder `Gen` there, by itself or below another one.
        let folder = std::env::temp_dir().join(format!("lean-web-marks-{}", std::process::id()));
        std::fs::create_dir_all(folder.join("A/Gen/B")).unwrap();
        std::fs::write(folder.join("A/Gen/B/Made.lean"), "def A.made := 1\n").unwrap();
        std::fs::write(folder.join("A/Other.lean"), "def A.other := 1\n").unwrap();
        lean.read_generated(&folder).unwrap();
        std::fs::remove_dir_all(&folder).unwrap();
        assert!(lean.said("A.other").is_none());
        let of = |name: &str, sentence: &Sentence<'_>| lean.hold(&marks(name).unwrap(), sentence);
        let second = |words: &'static str| Sentence::of_unit(words, "4.2.p1", 2, false);
        let long = "A lid is put on the box when all of it is full, unless the box is open.";
        let names: Vec<&str> =
            lean.by_name.keys().map(String::as_str).filter(|name| of(name, &second(long))).collect();
        assert_eq!(names, ["A.made", "A.place", "A.quoted", "A.range"]);
        // The only sentence of its paragraph is meant by that, and no part of a longer name is one.
        let alone = |unit: &'static str| Sentence::of_unit("", unit, 1, true);
        assert!(
            of("A.paragraph", &alone("4.2.p1"))
                && !of("A.paragraph", &alone("4.2"))
                && !of("A.paragraph", &alone("4.2.p11"))
        );
        assert!(
            of("A.clause", &alone("4.2")) && !of("A.clause", &alone("4")) && !of("A.place", &alone("4.2.p1"))
        );
        assert!(
            of("A.named", &alone("boxes.lid.order"))
                && !of("A.named", &alone("lid.order"))
                && !of("A.named", &alone("boxes.lid"))
        );
        let at = |unit: &'static str, place| Sentence::of_unit("", unit, place, false);
        let held = |name: &str, unit: &'static str| {
            (1..40).filter(|place| of(name, &at(unit, *place))).collect::<Vec<_>>()
        };
        assert_eq!((held("A.place", "4.2.p1"), held("A.place", "9.1")), (vec![2, 7], vec![3, 4, 5]));
        assert_eq!((held("A.place", "9"), held("A.place", "1")), (vec![8], vec![]));
        assert_eq!(
            (held("A.range", "4.2.p1"), held("A.range", "F.3.p1")),
            (vec![2, 3, 4], vec![33, 34, 35, 36])
        );
        // Nothing but the end of the comment stands behind it.
        assert_eq!(held("A.last", "9.3.p1"), vec![1, 3, 4, 5]);
        // Few words are in every text; and of two sentences, both have to be there.
        assert!(!of("A.short", &second("Every lid has a color of its own, and no two have the same one.")));
        let two = "Each box has one lid. No lid has two boxes.";
        assert!(
            of("A.both", &second(two))
                && !of("A.both", &second("Each box has one lid. A lid can be lost at any time."))
        );
        // Two names can have a sentence each.
        assert!(of("A.first, A.second", &second(two)) && !of("A.first", &second(two)));
        // Names of paragraphs, and sentences of one by their numbers; what goes on behind a name without its section is of the same one.
        let lists = "[lids/prose-3/2 and 1, item-4, item-6 to item-8; boxes/prose-1]";
        lean.add(&format!("/-- Lids.\n{lists} -/\ndef A.list := 1\n"));
        let of = |unit: &str, words: &str| {
            lean.hold(&marks("A.list").unwrap(), &Sentence::of_itself(words, unit, true))
        };
        let parts = ["prose-3", "item-4", "item-5", "item-6", "item-7", "item-8", "item-9", "prose-1"];
        assert_eq!(
            parts.map(|part| of(&format!("lids/{part}"), "It is so.")),
            [true, true, false, true, true, true, false, false]
        );
        assert!(of("lids/prose-3", two) && !of("lids/prose-3", &format!("{two} And a third one is here.")));
        assert!(
            !of("lids/item-4", two)
                && of("boxes/prose-1", "It is so.")
                && !of("big-lids/item-4", "It is so.")
        );
        assert_eq!(lean.said("A.list"), Some("/-- Lids. -/\ndef A.list := 1"));
        // What stands in front of the first part of a list has a word for its number.
        lean.add("/-- [lids/1/intro/2, item-1; boxes/1/intro, item-3] -/\ndef A.introduced := 1\n");
        let of = |unit: &str, words: &str| {
            lean.hold(&marks("A.introduced").unwrap(), &Sentence::of_itself(words, unit, true))
        };
        assert!(
            of("lids/1/item-1", "It is so.")
                && of("boxes/1/intro", "It is so.")
                && of("boxes/1/item-3", "It is so.")
        );
        assert!(!of("lids/1/intro", two) && !of("lids/1/item-2", "It is so.") && !of("boxes/1/intro", two));
        lean.add("/-- [lids/1/intro/1 and 2, item-1] -/\ndef A.introduced := 1\n");
        let of = |unit: &str, words: &str| {
            lean.hold(&marks("A.introduced").unwrap(), &Sentence::of_itself(words, unit, true))
        };
        assert!(of("lids/1/intro", two) && of("lids/1/item-1", "It is so."));
        // Of a list with two texts each has its own.
        lean.add("/-- [RFC 9000: 3/4, 7; 10/2; RFC 9001: 3/5; 12/1] -/\ndef A.both_texts := 1\n");
        let of = |text: &str, unit: &'static str, place| {
            lean.hold(
                &marks("A.both_texts").unwrap(),
                &Sentence::of_unit("", unit, place, false).of_text(text),
            )
        };
        assert!(of("rfc9000", "3", 4) && of("rfc9000", "3", 7) && of("rfc9000", "10", 2));
        assert!(
            !of("rfc9000", "3", 5)
                && !of("rfc9001", "3", 4)
                && !of("rfc9000", "1", 2)
                && !of("rfc9000", "12", 1)
        );
        assert!(of("rfc9001", "3", 5) && of("rfc9001", "12", 1) && !of("rfc9001", "10", 2));
        // One that names no text is of the one that its file is about.
        lean.add(
            "/-! # Keys\n\nThe keys of RFC 9001. -/\n\n/-- [3.1/4; RFC 9000: 10/2] -/\ndef A.of_a_file := 1\n",
        );
        let of = |text: &str, unit: &'static str, place| {
            lean.hold(
                &marks("A.of_a_file").unwrap(),
                &Sentence::of_unit("", unit, place, false).of_text(text),
            )
        };
        assert!(of("rfc9001", "3.1", 4) && !of("rfc9000", "3.1", 4));
        assert!(of("rfc9000", "10", 2) && !of("rfc9001", "10", 2));
        let of = |name: &str, sentence: &Sentence<'_>| lean.hold(&marks(name).unwrap(), sentence);
        // One of several is enough, and what names no Lean is held by nothing here.
        assert!(
            of("A.clause, A.quoted", &second(long))
                && !of("steps a", &second(long))
                && !of("choice", &second(long))
        );
        // The pages of OpenType.
        let of = |name: &str, unit: &'static str, place| {
            lean.hold(&marks(name).unwrap(), &Sentence::of_unit("", unit, place, false))
        };
        assert_eq!(
            [2, 3, 4, 5].map(|place| of("A.page", "colr#color-lines", place)),
            [false, true, true, false]
        );
        assert!(!of("A.page", "svg#colors", 1) && !of("A.page", "colors", 1));
        // A word that every comment can have is no name of a unit without its link.
        let of =
            |name: &str, unit: &str| lean.hold(&marks(name).unwrap(), &Sentence::of_itself("", unit, true));
        assert!(of("A.link", "lid") && !of("A.link", "box") && !of("A.clause", "lids"));
        // The name of a paragraph is about its only sentence, and about a whole table.
        let of = |words: &str, is_prose| {
            lean.hold(&marks("A.link").unwrap(), &Sentence::of_itself(words, "lid", is_prose))
        };
        assert!(
            of("It is blue.", true)
                && !of("It is blue. It is round.", true)
                && of("It is blue. It is round.", false)
        );
    }

    /// spec 006 FR13, spec 004 FR25: a mark that says that there is nothing to do writes nothing, so its unit waits for another reader than one with something in it.
    #[test]
    fn what_asks_for_nothing_is_not_written() {
        let of = |mark: &str| {
            let own = marks(mark).unwrap();
            (second(&own, true), nothing(&own).is_some())
        };
        // That somebody says so is no Lean for it either.
        assert_eq!(
            [second(&marks("reader").unwrap(), false), second(&marks("Box.lid").unwrap(), false)],
            [SECOND_OF_NOTHING, MARKED]
        );
        for mark in ["reader", "head", "out what a server does is a choice"] {
            assert_eq!(of(mark), (SECOND_OF_NOTHING, true), "{mark}");
        }
        for mark in [
            "Box.lid",
            "steps",
            "data table-x",
            "text ecma402#sec-x",
            "choice",
            "issue keys",
            "Box.lid; choice",
        ] {
            assert_eq!(of(mark), (SECOND, false), "{mark}");
        }
        assert!(
            is_second(SECOND) && is_second(SECOND_OF_NOTHING) && !is_second("a second reader of a helper")
        );
    }

    /// spec 006 FR15: who signs with an option that nobody knows signs nothing: `--butt <unit>` would sign what is wrong, and `--help` everything.
    #[test]
    fn unknown_options_sign_nothing() {
        assert!(Signed::of(&["a", "--but", "b"]).is_ok() && Signed::of(&[]).is_ok());
        for words in [&["--help"][..], &["a", "--butt", "b"], &["a", "--but", "b", "--all"]] {
            assert!(Signed::of(words).is_err(), "{words:?}");
        }
    }

    /// spec 006 FR15: a name with a space comes back from the file as it was signed, for whoever asks with the space, and stays when what is not
    /// there any more is taken out.
    #[test]
    fn names_with_spaces_are_read_back() {
        let directory = std::env::temp_dir().join(format!("units-readings-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let name = "helper:initial DOMRectList";
        let mut readings = Readings::default();
        readings.sign(BTreeMap::from([(name.to_string(), 7), ("one".to_string(), 8)]), "crypto");
        readings.write(&directory).unwrap();
        let mut back = Readings::at(&directory).unwrap();
        std::fs::remove_dir_all(&directory).unwrap();
        assert!(
            back.has(name, 7)
                && back.by(name, 7) == Some("crypto")
                && back.had(name, 9)
                && !back.has(name, 9)
        );
        let there = BTreeSet::from([name.to_string()]);
        assert_eq!(back.gone(&there), ["one"]);
        back.keep(&there);
        assert!(back.has(name, 7) && !back.has("one", 8) && back.gone(&there).is_empty());
    }

    /// spec 006 FR15: who reads a lot of units sees each declaration in full once, and its name from then on; what is short stands there again.
    #[test]
    fn lean_is_shown_once() {
        let long = "/-- §1: “A.\n    def of the text.” -/\ndef a : Nat :=\n  let b := 1\n  b";
        let short = "@[simp]\ntheorem c : a = 1 := rfl";
        let mut once = Once::default();
        assert_eq!(once.show(&format!("{long}\n{short}")), format!("{long}\n{short}"));
        assert_eq!(
            once.show(&format!("A.c, A.a\n{short}\n{long}")),
            format!("A.c, A.a\n{short}\n(as above) def a : Nat :=")
        );
        // Another one with the same line: from now on it is said which of them is meant.
        let other = long.replace("b := 1", "b := 2");
        assert_eq!(once.show(&other), format!("(no. 2 with this line)\n{other}"));
        assert_eq!(once.show(&other), "(as above, no. 2) def a : Nat :=");
        assert_eq!(once.show(long), "(as above, no. 1) def a : Nat :=");
        assert_eq!(once.show(""), "");
        assert!(!declares("define x") && declares("private theorem x"));
    }

    /// spec 010 FR12, spec 006 FR15: a second reader signs all units that are named but for some, and names none for nothing.
    #[test]
    fn all_but_some_are_signed() {
        let of = |line: &'static str| {
            Signed::of(&line.split(' ').filter(|word| !word.is_empty()).collect::<Vec<_>>())
        };
        let signed = of("a b --but a/2 c").expect("it is one");
        assert_eq!(signed.names, ["a", "b"]);
        let waiting = |units: &[(&str, &str)]| -> Vec<Waiting> {
            units.iter().map(|(unit, reading)| (unit.to_string(), (reading.to_string(), 7))).collect()
        };
        let is_named = |unit: &str, name: &str| unit == name;
        let sign = |units: &[(&str, &str)]| signed.of_waiting(&waiting(units), is_named);
        let (readings, left) = sign(&[("a/1", "a/1"), ("a/2", "a/2"), ("c", "c")]).expect("both are there");
        assert_eq!((readings.into_keys().collect::<Vec<_>>(), left), (vec!["a/1".to_string()], 2));
        // `c` is no unit here.
        assert!(sign(&[("a/1", "a/1"), ("a/2", "a/2")]).is_err());
        // Units that say the same have one reading: when one of them is left, so are the others.
        let (readings, left) =
            sign(&[("a/1", "words"), ("a/2", "words"), ("a/3", "a/3"), ("c", "c")]).expect("both are there");
        assert_eq!((readings.into_keys().collect::<Vec<_>>(), left), (vec!["a/3".to_string()], 3));
        let (readings, left) =
            of("").expect("all").of_waiting(&waiting(&[("a", "a")]), is_named).expect("all");
        assert_eq!((readings, left), (BTreeMap::from([("a".to_string(), 7)]), 0));
        assert!(of("--but a").expect("all but one").names.is_empty());
        for wrong in ["a --but", "a --but b --but c", "a --bot b"] {
            assert!(of(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 010 FR12: a mark says what a sentence is tied to, and anything else is refused.
    #[test]
    fn marks_are_read() {
        let lean = |names: &[&str]| Mark::Lean(names.iter().map(|name| name.to_string()).collect());
        assert_eq!(Mark::read("Ecma.a, Ecma.B.c").expect("it is one"), lean(&["Ecma.a", "Ecma.B.c"]));
        assert_eq!(Mark::read("steps").expect("it is one"), Mark::Steps(vec![]));
        assert_eq!(Mark::read("data table-a").expect("it is one"), Mark::Data(vec!["table-a".to_string()]));
        assert_eq!(
            Mark::read("words the $x, or $y").expect("it is one"),
            Mark::Words("the $x, or $y".to_string())
        );
        assert_eq!(
            Mark::read("issue a, b").expect("it is one"),
            Mark::Issue(vec!["a".to_string(), "b".to_string()])
        );
        assert_eq!(Mark::read("reader").expect("it is one"), Mark::Reader);
        assert_eq!(marks("Ecma.a; data table-a").expect("they are two").len(), 2);
        for text in
            ["nothing", "reader of it", "out because", "Ecma.a and Ecma.b", "", "steps; reader", "issue"]
        {
            assert!(marks(text).is_err(), "{text}");
        }
    }

    /// spec 010 FR12: a mark can name a theorem, a definition, a constructor and a field by its whole name, and what a theorem says is
    /// its statement with its comment, not its proof.
    #[test]
    fn declarations_have_their_whole_names() {
        let mut lean = Declarations::default();
        lean.add(
            "/-!\n# A file\n-/\nnamespace A.B\n\n/-- One. -/\ninductive C where\n  /-- D. -/\n  | d (n : Nat)\n  | e\n\nsection\n\n\
             /-- It is\nso. -/\n@[simp]\ntheorem f (n : Nat) :\n    n = n := by\n  rfl\n\nend\n\n/-- `x` -/\nstructure G where\n  h : Nat\n\n\
             \x20 /-- It is\n  no field. -/\n  k : Nat\n\nend A.B\n\ndef top : Nat := 1\n",
        );
        for name in ["A.B.C", "A.B.C.d", "A.B.C.e", "A.B.f", "A.B.G", "A.B.G.h", "A.B.G.k", "top"] {
            assert!(lean.said(name).is_some(), "{name}");
        }
        assert_eq!(lean.said("A.B.f"), Some("/-- It is\nso. -/\n@[simp]\ntheorem f (n : Nat) :\n    n = n"));
        assert_eq!(lean.said("top"), Some("def top : Nat := 1"));
        // An argument by its name is no proof: the statement goes on after it.
        lean.add("theorem g (h : F (M := M) = ⟨1, by simp (config := {})⟩) :\n    F (M := M) = 2 := by\n  simp (config := {})\n");
        assert_eq!(
            lean.said("g"),
            Some("theorem g (h : F (M := M) = ⟨1, by simp (config := {})⟩) :\n    F (M := M) = 2")
        );
        // A field is itself with its comment, whatever stands beside it.
        assert_eq!(lean.said("A.B.G.h"), Some("structure G where\n  h : Nat"));
        assert_eq!(lean.said("A.B.G.k"), Some("structure G where\n  /-- It is\n  no field. -/\n  k : Nat"));
        assert_eq!(lean.said("A.B.G.no"), None);
        assert_eq!(lean.said("A.B.top"), None);
        // A name in `«…»` can have spaces, and a mark can name it; and what a text declares in IDL has a name, too.
        lean.add("namespace A\n\n/-- It is made. -/\ndef «new Made: it» : Nat := 1\n\nidl_fragment declarations :=\n  \"a\"\n\nend A\n");
        assert_eq!(lean.said("A.«new Made: it»"), Some("/-- It is made. -/\ndef «new Made: it» : Nat := 1"));
        assert_eq!(lean.said("A.declarations"), Some("idl_fragment declarations :=\n  \"a\""));
        assert!(
            matches!(marks("A.«new Made: it», A.f").unwrap()[..], [Mark::Lean(ref names)] if names.len() == 2)
        );
        assert!(marks("A.new Made").is_err());
        // A name from the root is that name in every namespace.
        lean.add("namespace A\n\ndef _root_.Z.f : Nat := 1\n\nend A\n");
        assert_eq!(lean.said("Z.f"), Some("def _root_.Z.f : Nat := 1"));
        assert_eq!(lean.said("A._root_.Z.f"), None);
    }

    /// spec 010 FR12, spec 004 FR25: an attribute that only says how a definition is compiled is no part of what it says, alone or among others, on a line of its own or in front of the word; so whoever has read
    /// the definition has read it with one and without. Any other attribute is, and what a comment, a string or the body has stays as it is.
    #[test]
    fn how_something_is_compiled_is_not_what_it_says() {
        let said = |front: &str| {
            let mut lean = Declarations::default();
            lean.add(&format!("namespace A\n\n{front}def f (n : Nat) : Nat := n\n\nend A\n"));
            lean.said("A.f").expect("it is there").to_string()
        };
        let plain = "def f (n : Nat) : Nat := n";
        for front in [
            "@[inline] ",
            "@[always_inline, inline] ",
            "@[noinline]\n",
            "@[specialize n]\n",
            "@[macro_inline] @[specialize] ",
            "@[ inline ] ",
            "@[inline,\n  specialize]\n",
        ] {
            assert_eq!(said(front), plain, "{front}");
        }
        let comment = "/-- `@[inline]` says how. -/\n";
        assert_eq!(said(&format!("{comment}@[inline] private ")), format!("{comment}private {plain}"));
        assert_eq!(said("@[inline, simp] protected "), format!("@[simp] protected {plain}"));
        assert_eq!(said("@[simp, inline, inherit_doc g]\n"), format!("@[simp, inherit_doc g]\n{plain}"));
        for front in [
            "@[simp] ",
            "@[csimp] ",
            "@[implemented_by g] ",
            "@[extern \"inline, a\"] ",
            "@[reducible] ",
            "@[irreducible] ",
            "@[inline_if_reduce] ",
        ] {
            assert_eq!(said(front), format!("{front}{plain}"));
        }
        // What stands behind the word is the definition's own.
        let mut lean = Declarations::default();
        lean.add("@[inline] def g : String := \"@[inline] \" ++ f where\n  @[inline] f := \"\"\n\n@[simp, specialize] theorem h : g = g := rfl\n");
        assert_eq!(
            lean.said("g"),
            Some("def g : String := \"@[inline] \" ++ f where\n  @[inline] f := \"\"")
        );
        assert_eq!(lean.said("h"), Some("@[simp] theorem h : g = g"));
    }

    /// spec 010 FR12: what a section adds to a declaration is in what it says, so that a hypothesis that changes has it read again: what is
    /// included, the instances for what it names, and what the types of these name.
    #[test]
    fn hypotheses_of_a_section_are_said() {
        let mut lean = Declarations::default();
        lean.add(
            "namespace A\n\nvariable {α β : Type} [Inhabited α] {n : Nat}\n\nsection\nvariable (h : 0 < n)\n  (h' : n < 9)\ninclude h\n\n\
             /-- Of `α`. -/\ntheorem f : True := trivial\n\nomit h in\ntheorem g : n = n := rfl\n\ntheorem k (a : α) : a = a := rfl\n\n\
             def d : Nat := n\n\nend\n\ntheorem l : True := trivial\n\nstructure S where\n  a : α\n\nend A\n",
        );
        let said = |name: &str| lean.said(name).expect("it is there").to_string();
        assert_eq!(said("A.f"), "variable {n : Nat} (h : 0 < n)\n/-- Of `α`. -/\ntheorem f : True");
        assert_eq!(said("A.g"), "theorem g : n = n");
        assert_eq!(
            said("A.k"),
            "variable {α β : Type} [Inhabited α] {n : Nat} (h : 0 < n)\ntheorem k (a : α) : a = a"
        );
        assert_eq!(said("A.d"), "def d : Nat := n");
        assert_eq!(said("A.l"), "theorem l : True");
        assert_eq!(said("A.S.a"), "variable {α β : Type} [Inhabited α]\nstructure S where\n  a : α");
    }

    /// The number of what a declaration says, in a text where something stands in the place of `§`.
    fn number_with(text: &str, name: &str, something: &str) -> u64 {
        let mut lean = Declarations::default();
        lean.add(&text.replace('§', something));
        number_of(lean.said(name).expect("it is there"))
    }

    /// spec 010 FR12: a declaration goes on at the start of a line with `where`, `deriving`, `termination_by`, `decreasing_by`, `with` and `|`, also behind an
    /// empty line or a comment, and with what is no command that we know. A reading of it falls when one of these lines changes.
    #[test]
    fn a_declaration_goes_on_at_the_start_of_a_line() {
        let cases = [
            ("def f (n : Nat) : Nat := g n\nwhere\n  g (n : Nat) : Nat := §\n", "f"),
            ("def f (n : Nat) : Nat := g n\n\nwhere\n  /-- It is so. -/\n  g (n : Nat) : Nat := §\n", "f"),
            ("def f (n : Nat) : Nat := g n\nwhere g (n : Nat) : Nat := §\n", "f"),
            ("structure S where\n  a : Nat\nderiving Repr, §\n", "S"),
            ("def f : Nat → Nat\n| 0 => 1\n| n + 1 => §\n", "f"),
            ("def f : Nat → Nat\n| 0 => 1\n/- The other\none. -/\n-- It is.\n| n + 1 => §\n", "f"),
            ("def f (n : Nat) : Nat := match n\nwith\n| 0 => 1\n| n + 1 => §\n", "f"),
            ("def f (n : Nat) : Nat := f (n - 1)\ntermination_by §\ndecreasing_by omega\n", "f"),
            ("def f (n : Nat) : Nat := f (n - 1)\ntermination_by n\ndecreasing_by §\n", "f"),
            ("def f : Nat :=\n§\n", "f"),
        ];
        for (text, name) in cases {
            assert_ne!(number_with(text, name, "one"), number_with(text, name, "two"), "{text}");
        }
        // A comment in a comment does not end the outer one.
        let nested =
            "/-!\n```\n/-- One. -/\ndef f : Nat := 1\n```\nIt has no def of its own.\n-/\ndef f : Nat := §\n";
        assert_ne!(number_with(nested, "f", "one"), number_with(nested, "f", "two"));
        let mut lean = Declarations::default();
        lean.add(&nested.replace("def f : Nat := §", ""));
        assert_eq!(lean.said("f"), None);
        // Another command ends it, right behind it or after an empty line.
        let others = [
            "def g : Nat := §",
            "@[simp] theorem g : § = § := rfl",
            "end §",
            "open §",
            "-- §",
            "/-- § -/",
            "#eval §",
            "deriving instance § for S",
            "\ncompile_lexer § := g",
        ];
        for next in others {
            let text = format!("structure S where\n  a : Nat\n{next}\n");
            assert_eq!(number_with(&text, "S", "one"), number_with(&text, "S", "two"), "{text}");
        }
    }

    /// spec 010 FR12: comments, strings and characters are no Lean: what stands in them begins no declaration and ends none.
    #[test]
    fn comments_and_strings_are_no_code() {
        let changes = [
            // A comment at the start of a line, inside of a body and in front of a field.
            "def f (n : Nat) : Nat :=\n  let a := 1\n-- why\n  a + §\n",
            "def f (n : Nat) : Nat :=\n  let a := 1\n/- why\nis it -/\n  a + §\n",
            "def f (n : Nat) : Nat :=\n  let a := 1\n\n-- def g\n\n  a + §\n",
            // A comment that names a declaration does not take its place.
            "def f : Nat := §\n\n-- def f : Nat := 1\n",
            "def f : Nat := §\n\n/- /- -/ def f : Nat := 1 -/\n",
            // A `:=`, a bracket and a quotation mark in them.
            "theorem f (h : \")\" = s) /- := -/ : -- := (\n    '\"' = '\\'' → x = § := by\n  rfl\n",
            "theorem f : r\"\\\" = r#\"\"\"# → a' = '(' → x = § := by\n  rfl\n",
            "theorem f :\n    letI := 1; haveI : Nat := 1\n    x = § := rfl\n",
        ];
        for text in changes {
            assert_ne!(number_with(text, "f", "one"), number_with(text, "f", "two"), "{text}");
        }
        let field =
            "structure S where\n  a : Nat\n-- the other\n  /-- It is\n  so. -/\n  b : §\nderiving Repr\n";
        assert_ne!(number_with(field, "S", "one"), number_with(field, "S", "two"));
        assert_ne!(number_with(field, "S.b", "one"), number_with(field, "S.b", "two"));
        let mut lean = Declarations::default();
        lean.add("-- the def of it\ndef g : Nat := 1\n\n/-- A.\n```\ndef h : Nat := 1\n``` -/\ntheorem k : 1 = 1 := by\n  rfl\n");
        assert_eq!((lean.said("of"), lean.said("h")), (None, None));
        assert_eq!(lean.said("k"), Some("/-- A.\n```\ndef h : Nat := 1\n``` -/\ntheorem k : 1 = 1"));
    }

    /// spec 010 FR12: what stands in front of a declaration is said with it: an attribute in lines of its own, and what is open for it only. An
    /// option for how long Lean may look at it is not.
    #[test]
    fn what_stands_in_front_is_said() {
        for front in [
            "@[implemented_by §]",
            "@[simp,\n  implemented_by §]",
            "open § in",
            "set_option § true in",
            "/-- § -/",
            "/-- It. -/\n@[§]",
        ] {
            for between in ["", "/-- It is. -/\n", "@[simp]\n", "set_option maxRecDepth 1000 in\n"] {
                let text = format!("def e : Nat := 1\n\n{front}\n{between}def f : Nat := 1\n");
                assert_ne!(number_with(&text, "f", "one"), number_with(&text, "f", "two"), "{text}");
                assert_eq!(number_with(&text, "e", "one"), number_with(&text, "e", "two"), "{text}");
            }
        }
        for front in [
            "set_option maxRecDepth § in",
            "set_option linter.unused § in",
            "open §",
            "#eval §",
            "variable (§ : Nat)",
        ] {
            let text = format!("{front}\ndef f : Nat := 1\n");
            assert_eq!(number_with(&text, "f", "one"), number_with(&text, "f", "two"), "{text}");
        }
    }

    /// spec 010 FR12: a `:=` in a theorem's statement does not end it, and a field has the whole head of its structure, but not what is said behind
    /// the last one.
    #[test]
    fn statements_and_heads_are_whole() {
        let theorem =
            "theorem f :\n    let x := 1; let y : Nat := x\n    x = § := by\n  have h := 1\n  rfl\n";
        assert_ne!(number_with(theorem, "f", "one"), number_with(theorem, "f", "two"));
        let proof = "theorem f :\n    let x := 1\n    x = 1 := by\n  have h := §\n  rfl\n";
        assert_eq!(number_with(proof, "f", "one"), number_with(proof, "f", "two"));
        let cases = "theorem f : ∀ n : Nat, match n with\n    | 0 => §\n    | _ => True\n  | 0 => rfl\n  | n + 1 => by\n    have h := 1\n    simp\n";
        assert_ne!(number_with(cases, "f", "one"), number_with(cases, "f", "two"));
        let proof =
            "theorem f : ∀ n : Nat, n = n\n  | 0 => by\n    have h := 1\n    simp [§]\n  | n + 1 => rfl\n";
        assert_eq!(number_with(proof, "f", "one"), number_with(proof, "f", "two"));
        let string = "theorem f (h : \")\" = s (n := 1)) :\n    x = § := by\n  rfl\n";
        assert_ne!(number_with(string, "f", "one"), number_with(string, "f", "two"));
        let field = "structure S (n : Nat)\n    (h : n = §) : Prop where\n  a : Nat\nderiving Repr\n";
        assert_ne!(number_with(field, "S.a", "1"), number_with(field, "S.a", "2"));
        let mut lean = Declarations::default();
        lean.add("structure S where\n  a : Nat\nderiving Repr\n");
        assert_eq!(lean.said("S"), Some("structure S where\n  a : Nat\nderiving Repr"));
        assert_eq!(lean.said("S.a"), Some("structure S where\n  a : Nat"));
        // A comment of a field, a heading among the fields and a comment in the head are not each other's.
        lean.add(
            "structure T (n : Nat) -- so many\n    (m : Nat) : Prop where\n  -- ## The first\n  /-- One\n    of them. -/\n  a : Nat\n  /-- Two. -/ b : Nat\n\n\
             -- ## The others\n  c : Nat\n",
        );
        let head = "structure T (n : Nat) -- so many\n    (m : Nat) : Prop where";
        let field = |name: &str| lean.said(name).and_then(|said| said.strip_prefix(head)).map(str::to_string);
        assert_eq!(field("T.a").as_deref(), Some("\n  /-- One\n    of them. -/\n  a : Nat"));
        assert_eq!(field("T.b").as_deref(), Some("\n  /-- Two. -/ b : Nat\n\n-- ## The others"));
        assert_eq!(field("T.c").as_deref(), Some("\n  c : Nat"));
    }

    /// spec 010 FR12: a reading is of the words, the mark and the Lean as they were, and is kept until they change.
    #[test]
    fn readings_are_of_what_was_read() {
        let data = std::env::temp_dir().join(format!("notation-readings-{}", std::process::id()));
        std::fs::create_dir_all(&data).expect("a directory for a text");
        assert!(!Readings::at(&data).expect("there are none").has("a/prose-1", 1));
        let mut readings = Readings::default();
        let number = number_of("It is so.");
        readings.add("a/prose-1", number, "machine");
        readings.add("b/prose-1", 2, "parser");
        readings.write(&data).expect("they are written");
        let mut back = Readings::at(&data).expect("they are read");
        assert!(back.has("a/prose-1", number) && !back.had("a/prose-1", number));
        let other = number_of("It is not so.");
        assert!(
            !back.has("a/prose-1", other) && back.had("a/prose-1", other) && !back.had("c/prose-1", other)
        );
        let there = BTreeSet::from(["a/prose-1".to_string()]);
        assert_eq!(back.gone(&there), ["b/prose-1"]);
        back.keep(&there);
        assert!(back.gone(&there).is_empty() && back.has("a/prose-1", number));
        std::fs::remove_dir_all(&data).expect("it is there");
    }
}
