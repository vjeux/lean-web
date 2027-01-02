//! The sections of an RFC. Its table of contents says which there are, and where it does not go deep enough, or where there is
//! none, their numbers do: each follows from the one before.

use std::cmp::Ordering;
use std::fmt;

use crate::pages::{Paragraph, gaps, indentation, lines, paragraphs};

/// The number of a section: `5.1.7`, or `A.2` in an appendix.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Number {
    is_appendix: bool,
    /// For an appendix the first is that of its letter, from 1.
    path: Vec<u32>,
}

impl Number {
    /// The number at the start of a text, and how long it is.
    fn read(text: &str) -> Option<(Number, usize)> {
        let bytes = text.as_bytes();
        let is_appendix = bytes.first()?.is_ascii_uppercase();
        let digits = |from: usize| bytes[from..].iter().take_while(|b| b.is_ascii_digit()).count();
        let mut len = if is_appendix { 1 } else { digits(0) };
        if len == 0 || len > 3 {
            return None;
        }
        let first = if is_appendix { u32::from(bytes[0] - b'A') + 1 } else { text[..len].parse().ok()? };
        let mut path = vec![first];
        while bytes.get(len) == Some(&b'.') && digits(len + 1) > 0 {
            let more = digits(len + 1);
            path.push(text[len + 1..len + 1 + more].parse().ok()?);
            len += 1 + more;
        }
        let ends = bytes.get(len).is_none_or(|b| !b.is_ascii_alphanumeric() && *b != b'-' && *b != b'/');
        ends.then_some((Number { is_appendix, path }, len))
    }

    pub fn parse(text: &str) -> Option<Number> {
        Number::read(text).filter(|(_, len)| *len == text.len()).map(|(number, _)| number)
    }

    fn depth(&self) -> usize {
        self.path.len()
    }

    /// Whether `next` can be the section after this one.
    pub fn is_followed_by(&self, next: &Number) -> bool {
        if !self.is_appendix && next.is_appendix {
            return next.path == [1];
        }
        let shared = next.depth() - 1;
        if self.is_appendix != next.is_appendix || self.path.get(..shared) != Some(&next.path[..shared]) {
            return false;
        }
        // The first one below it, or the next one after it or after one that it is below. RFC 2308 has a 9.2 and no 9.1.
        self.path.get(shared).map_or(next.path[shared] <= 2, |last| next.path[shared] == last + 1)
    }

    /// Whether `next` can be the first section below the one after this, which then has no title of its own: RFC 3211 has a 2.3.1 behind its 2.2.1, and no 2.3.
    fn is_followed_below(&self, next: &Number) -> bool {
        let parent = next.path.len().checked_sub(1).filter(|depth| *depth > 1);
        let parent =
            parent.map(|depth| Number { is_appendix: next.is_appendix, path: next.path[..depth].to_vec() });
        next.path.last() == Some(&1)
            && parent.is_some_and(|parent| self.depth() >= parent.depth() && self.is_followed_by(&parent))
    }

    /// The number that a wrong one stands for, between two others: X.509 has 3.3.23 between 3.5.22 and 3.5.24.
    pub fn meant(&self, before: &Number, after: &Number) -> Option<Number> {
        let below = before.path.iter().copied().chain([1]).collect::<Vec<_>>();
        let next = |depth: usize| {
            let mut path = before.path[..depth].to_vec();
            path[depth - 1] += 1;
            path
        };
        let all = [below].into_iter().chain((1..=before.depth()).rev().map(next));
        let mut all = all.map(|path| Number { is_appendix: before.is_appendix, path });
        all.find(|number| number.depth() == self.depth() && number.is_followed_by(after))
    }

    /// Whether this is an appendix itself, and no part of one.
    pub fn is_whole_appendix(&self) -> bool {
        self.is_appendix && self.depth() == 1
    }

    /// The part of an appendix whose own sections count from 1: `A.4.1` for its 4.1. None for a number with a letter.
    pub fn within(&self, appendix: &Number) -> Option<Number> {
        let path = appendix.path.iter().chain(&self.path).copied().collect();
        (!self.is_appendix && appendix.is_appendix).then_some(Number { is_appendix: true, path })
    }

    pub fn is_below(&self, other: &Number) -> bool {
        self.is_appendix == other.is_appendix
            && self.depth() > other.depth()
            && self.path.starts_with(&other.path)
    }
}

impl PartialOrd for Number {
    fn partial_cmp(&self, other: &Number) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Number {
    fn cmp(&self, other: &Number) -> Ordering {
        self.is_appendix.cmp(&other.is_appendix).then_with(|| self.path.cmp(&other.path))
    }
}

impl fmt::Display for Number {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut path = self.path.iter();
        if self.is_appendix {
            let letter = path.next().and_then(|n| char::from_u32(u32::from(b'A') + n - 1)).unwrap_or('?');
            write!(f, "{letter}{}", if self.depth() > 1 { "." } else { "" })?;
        }
        let rest: Vec<String> = path.map(u32::to_string).collect();
        write!(f, "{}", rest.join("."))
    }
}

/// A line that can be a heading.
#[derive(Clone, Debug)]
struct Heading {
    number: Number,
    title: String,
    /// The number of its line.
    at: usize,
    /// Whether the line before it is empty.
    is_apart: bool,
}

/// The number and the title of a line like `5.1.7.  Verify`, `Appendix A.  Example Data`, `2.1 - Name Error`.
pub fn numbered(line: &str) -> Option<(Number, String)> {
    let line = line.trim();
    let word = line.split(' ').next().unwrap_or_default();
    let is_named = matches!(word.to_lowercase().as_str(), "appendix" | "annex");
    let rest = if is_named { line[word.len()..].trim_start() } else { line };
    let (number, len) = Number::read(rest)?;
    let after = &rest[len..];
    let title = after.trim_start_matches(['.', ':', ')']);
    let has_sign = title.len() < after.len()
        || title.trim_start().starts_with("- ")
        || title.trim_start().starts_with("-- ");
    // `A` is a word as well.
    if number.is_appendix && number.depth() == 1 && !is_named && !has_sign {
        return None;
    }
    // `Appendix A—KMAC in Terms of KECCAK[c]`, as NIST has it.
    let title = if is_named { title.trim_start_matches(['—', '–']) } else { title };
    if !title.is_empty() && !title.starts_with(' ') && !(is_named && after.starts_with(['—', '–'])) {
        // `A.4.4.Handshake finalization message`, but `A.ISI.EDU` is a name.
        if !has_sign || number.depth() == 1 || !title.starts_with(char::is_uppercase) {
            return None;
        }
    }
    let title = title.trim_start().trim_start_matches('-').trim_start();
    (!title.is_empty() || is_named).then(|| (number, title.to_string()))
}

/// The words of a title, for comparing it with another.
pub fn words(title: &str) -> Vec<String> {
    let title = title.to_lowercase();
    title.split(|c: char| !c.is_alphanumeric()).filter(|word| !word.is_empty()).map(str::to_string).collect()
}

/// An entry of the table of contents.
#[derive(Clone, Debug)]
pub struct Entry {
    pub number: Option<Number>,
    pub title: String,
}

/// The table of contents, and the lines that it takes; none where there is none.
fn contents(lines: &[String]) -> Option<(Vec<Entry>, std::ops::Range<usize>)> {
    let is_title = |line: &String| {
        let words = words(line);
        words == ["table", "of", "contents"] || words == ["contents"]
    };
    let start = lines.iter().position(is_title)?;
    let mut entries: Vec<Entry> = Vec::new();
    let mut end = start + 1;
    for (i, line) in lines.iter().enumerate().skip(start + 1) {
        if line.is_empty() {
            continue;
        }
        let (text, has_page) = without_page(line);
        let at_margin = indentation(line) == 0;
        match numbered(&text) {
            // The first heading of the body has no page, and nothing of the list is behind it.
            Some(_) if at_margin && !has_page && !entries.is_empty() => break,
            Some((number, title)) => entries.push(Entry { number: Some(number), title }),
            None if at_margin && !has_page => break,
            // The rest of a title that is longer than its line.
            None if indentation(line) > 5
                && entries.last().is_some_and(|last| last.number.is_some())
                && !is_back(&text) =>
            {
                if let Some(last) = entries.last_mut() {
                    last.title = format!("{} {}", last.title, text.trim());
                }
            }
            None => entries.push(Entry { number: None, title: text.trim().to_string() }),
        }
        end = i + 1;
    }
    Some((entries, start..end))
}

/// A line of the table of contents without the number of its page and the dots before it.
fn without_page(line: &str) -> (String, bool) {
    let text = line.trim_end();
    let digits = text.bytes().rev().take_while(u8::is_ascii_digit).count();
    let before = &text[..text.len() - digits];
    let title = before.trim_end_matches(['.', ' ']);
    let gap = &before[title.len()..];
    let has_page = digits > 0 && digits < 4 && (gap.contains('.') && !gap.is_empty() || gap.len() > 1);
    if has_page { (title.to_string(), true) } else { (text.trim_end_matches(['.', ' ']).to_string(), false) }
}

/// Titles of what comes after the last section, or before the first, and has no number.
const BACK: [&str; 17] = [
    "status of this memo",
    "abstract",
    "copyright notice",
    "acknowledgements",
    "acknowledgments",
    "acknowledgement",
    "acknowlegements",
    "contributors",
    "author s address",
    "authors addresses",
    "editors addresses",
    "full copyright statement",
    "intellectual property",
    "index",
    "references",
    "normative references",
    "informative references",
];

fn is_back(title: &str) -> bool {
    BACK.contains(&words(title).join(" ").as_str())
}

/// One section with what it says itself, up to the next heading.
#[derive(Clone, Debug)]
pub struct Section {
    /// Its number, or for one that has none, its title.
    pub name: String,
    pub number: Option<Number>,
    pub title: String,
    /// The number of its first line in the text without pages, from 0.
    pub line: usize,
    pub paragraphs: Vec<Paragraph>,
    pub has_sections: bool,
}

/// An RFC taken apart.
#[derive(Clone, Debug)]
pub struct Rfc {
    pub sections: Vec<Section>,
    /// What the table of contents has and the text has not.
    pub missing: Vec<Entry>,
    /// The sections whose title is quite another one in the table of contents.
    pub renamed: Vec<(String, String)>,
    /// What stands before the first heading: the title, and in some also how words like MUST are to be read.
    pub front: Vec<Paragraph>,
}

impl Rfc {
    pub fn read(text: &str) -> Rfc {
        let lines = lines(text);
        let (entries, list) = contents(&lines).unwrap_or_default();
        let mut headings: Vec<Heading> = Vec::new();
        for (i, line) in lines.iter().enumerate().filter(|(i, _)| !list.contains(i)) {
            if indentation(line) > 12 {
                continue;
            }
            if let Some((number, title)) = numbered(line) {
                let is_apart = i == 0 || lines[i - 1].is_empty();
                headings.push(Heading { number, title, at: i, is_apart });
            }
        }
        let (mut found, mut missing) = if entries.is_empty() {
            let found = by_numbers(&lines, &headings);
            (if found.is_empty() { by_titles(&lines, &headings) } else { found }, vec![])
        } else {
            by_contents(&entries, &headings, &lines, list.end)
        };
        let renamed = renamed(&entries, &found);
        // What has no number, and so ends the section before it.
        let titles: Vec<Vec<String>> =
            entries.iter().filter(|entry| entry.number.is_none()).map(|entry| words(&entry.title)).collect();
        for (i, line) in lines.iter().enumerate().skip(list.end) {
            let is_apart = i > 0 && lines[i - 1].is_empty() && lines.get(i + 1).is_none_or(String::is_empty);
            let is_taken = found.iter().any(|heading| heading.at == i);
            if line.is_empty() || indentation(line) > 3 || !is_apart || is_taken {
                continue;
            }
            let of_line = words(line);
            let is_appendix =
                indentation(line) == 0 && of_line.first().is_some_and(|word| word == "appendix");
            if is_back(line) || titles.contains(&of_line) || is_appendix {
                found.push(Place { at: i, number: None, title: line.trim().to_string() });
            }
        }
        found.sort_by_key(|place| place.at);
        missing.retain(|entry| {
            // One number for several entries: the text has the title without it (RFC 2631's 2.4).
            let of_entry = words(&entry.title);
            !found.iter().any(|place| place.number.is_none() && words(&place.title) == of_entry)
        });
        let front = found.first().map_or(lines.len(), |place| place.at).min(list.start.max(1));
        let front = paragraphs(&lines[..front]);
        // A heading that goes on as a sentence is a part of what the section says: `1. MUST   This word, or …`.
        let starts = |place: &Place| {
            let goes_on = lines.get(place.at + 1).is_some_and(|line| !line.is_empty());
            let is_sentence = goes_on && gaps(place.title.as_str()) > 0;
            if is_sentence { place.at } else { place.at + 1 }
        };
        let ends = found.iter().skip(1).map(|place| place.at).chain([lines.len()]);
        let numbers: Vec<Option<Number>> = found.iter().map(|place| place.number.clone()).collect();
        let sections = found.iter().zip(ends).enumerate().map(|(i, (place, end))| Section {
            name: place.number.as_ref().map_or_else(|| place.title.clone(), Number::to_string),
            number: place.number.clone(),
            title: place.title.clone(),
            line: place.at,
            paragraphs: paragraphs(&lines[starts(place)..end]),
            has_sections: numbers
                .get(i + 1)
                .cloned()
                .flatten()
                .zip(place.number.clone())
                .is_some_and(|(next, own)| next.is_below(&own)),
        });
        Rfc { sections: sections.collect(), missing, renamed, front }
    }

    pub fn section(&self, name: &str) -> Option<&Section> {
        self.sections.iter().find(|section| section.name == name)
    }
}

/// Where a section starts.
#[derive(Clone, Debug)]
struct Place {
    at: usize,
    number: Option<Number>,
    title: String,
}

impl Place {
    fn of(heading: &Heading) -> Place {
        Place { at: heading.at, number: Some(heading.number.clone()), title: heading.title.clone() }
    }
}

/// How well a heading fits an entry with its number.
fn likeness(entry: &[String], heading: &[String]) -> u32 {
    if entry.is_empty() || heading.starts_with(entry) || entry.starts_with(heading) && !heading.is_empty() {
        return 100;
    }
    let shared = entry.iter().filter(|word| heading.contains(word)).count();
    u32::try_from(shared * 90 / entry.len()).unwrap_or(0)
}

/// The headings for the entries of the table of contents, in their order, so that all of them together fit best; and those
/// below them that it does not go deep enough for.
fn by_contents(
    entries: &[Entry],
    headings: &[Heading],
    lines: &[String],
    after: usize,
) -> (Vec<Place>, Vec<Entry>) {
    struct State {
        entry: usize,
        heading: usize,
        score: u32,
        before: Option<usize>,
    }
    let mut states: Vec<State> = Vec::new();
    for (e, entry) in entries.iter().enumerate() {
        let Some(number) = &entry.number else { continue };
        let title = words(&entry.title);
        let mut new = Vec::new();
        for (h, heading) in headings.iter().enumerate().filter(|(_, heading)| heading.number == *number) {
            // A title can go on in the lines below it.
            let whole = lines[heading.at..].iter().take(3).take_while(|line| !line.is_empty());
            let whole = whole.map(String::as_str).collect::<Vec<_>>().join(" ");
            let of_heading = words(&numbered(&whole).map_or(heading.title.clone(), |(_, title)| title));
            let fit = likeness(&title, &of_heading);
            if fit < 100 && !heading.is_apart || fit == 0 && heading.at < after {
                continue;
            }
            let previous =
                states.iter().enumerate().filter(|(_, state)| headings[state.heading].at < heading.at);
            let best = previous.max_by_key(|(_, state)| state.score);
            let score = 10
                + fit
                + u32::from(heading.is_apart) * 5
                + best.as_ref().map_or(0, |(_, state)| state.score);
            new.push(State { entry: e, heading: h, score, before: best.map(|(i, _)| i) });
        }
        states.extend(new);
    }
    let mut chosen: Vec<(usize, usize)> = Vec::new();
    let mut last = states.iter().enumerate().max_by_key(|(_, state)| state.score).map(|(i, _)| i);
    while let Some(i) = last {
        chosen.push((states[i].entry, states[i].heading));
        last = states[i].before;
    }
    chosen.reverse();
    let is_found = |e: usize| chosen.iter().any(|(entry, _)| *entry == e);
    let is_missing = |(e, entry): &(usize, &Entry)| entry.number.is_some() && !is_found(*e);
    let missing = entries.iter().enumerate().filter(is_missing).map(|(_, entry)| entry.clone()).collect();
    let mut found: Vec<Place> = Vec::new();
    for (n, (_, h)) in chosen.iter().enumerate() {
        found.push(Place::of(&headings[*h]));
        let next = chosen.get(n + 1).map(|(_, h)| &headings[*h]);
        let mut current = &headings[*h].number;
        for heading in &headings[h + 1..] {
            if next.is_some_and(|next| heading.at >= next.at) {
                break;
            }
            let is_before_next = next.is_none_or(|next| heading.number < next.number);
            // The items of a list have numbers too, and stand further to the right.
            let is_at_left = indentation(&lines[heading.at]) <= indentation(&lines[headings[*h].at]) + 3;
            let can_follow = is_before_next && current.is_followed_by(&heading.number);
            if heading.is_apart && is_at_left && can_follow && heading.has_title(lines) {
                // Behind the last entry, a list with numbers is no section.
                if next.is_some() || heading.number.depth() > 1 {
                    found.push(Place::of(heading));
                    current = &heading.number;
                }
            }
        }
    }
    (found, missing)
}

impl Heading {
    /// Whether its words can be a title and are no sentence: `2.6.2.  numericString Insignificant Character Handling`.
    fn has_title(&self, lines: &[String]) -> bool {
        let is_capital = |c: char| c.is_uppercase() || c.is_ascii_digit() || c == '"' || c == '\'';
        let is_alone = lines.get(self.at + 1).is_none_or(String::is_empty);
        let has_dots = self.number.depth() > 1 && is_alone && !self.title.ends_with(['.', ',', ';', ':']);
        self.title.starts_with(is_capital) || !self.title.contains(' ') || has_dots
    }
}

/// The headings of a text without a table of contents: at the margin, each with the number after the one before.
fn by_numbers(lines: &[String], headings: &[Heading]) -> Vec<Place> {
    let mut found: Vec<Place> = Vec::new();
    let mut current: Option<&Number> = None;
    for heading in headings.iter().filter(|heading| heading.is_apart && indentation(&lines[heading.at]) == 0)
    {
        let is_next = match current {
            // The informative references are a section with any number: 7.2 after 6.1 in RFC 5915.
            Some(number) => {
                number.is_followed_by(&heading.number)
                    || number.is_followed_below(&heading.number)
                    || heading.number.depth() == number.depth()
                        && words(&heading.title) == ["informative", "references"]
            }
            None => heading.number.path == [1] && !heading.number.is_appendix,
        };
        if is_next && heading.has_title(lines) {
            found.push(Place::of(heading));
            current = Some(&heading.number);
        }
    }
    found
}

/// The headings of a text in which none has a number, RFC 2782 for one: each line that stands alone at the margin, from the first one that every such text has on. What stands before that is the title of
/// the text and who wrote it. A text that has a number at the margin is none of these, for then its headings were not found.
fn by_titles(lines: &[String], headings: &[Heading]) -> Vec<Place> {
    if headings.iter().any(|heading| heading.is_apart && indentation(&lines[heading.at]) == 0) {
        return vec![];
    }
    let is_empty = |i: usize| lines.get(i).is_none_or(String::is_empty);
    let is_heading = |i: &usize| {
        !is_empty(*i) && *i > 0 && is_empty(i - 1) && is_empty(i + 1) && indentation(&lines[*i]) == 0
    };
    let all = (0..lines.len()).filter(is_heading).skip_while(|i| !is_back(&lines[*i]));
    all.map(|at| Place { at, number: None, title: lines[at].trim().trim_end_matches(':').to_string() })
        .collect()
}

/// The headings that have another title than the table of contents gives them.
fn renamed(entries: &[Entry], found: &[Place]) -> Vec<(String, String)> {
    let mut all = Vec::new();
    for entry in entries {
        let Some(number) = &entry.number else { continue };
        let of_text = found.iter().find(|place| place.number.as_ref() == Some(number));
        if let Some(place) = of_text
            && likeness(&words(&entry.title), &words(&place.title)) < 100
        {
            all.push((format!("{number} {}", entry.title), place.title.clone()));
        }
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(text: &str) -> Vec<(String, String)> {
        let sections = Rfc::read(text).sections.into_iter();
        sections.map(|section| (section.name, section.title)).collect()
    }

    fn names(text: &str) -> String {
        read(text).into_iter().map(|(name, _)| name).collect::<Vec<_>>().join(", ")
    }

    /// spec 004 FR25: a section of an appendix that counts from 1 is called by both, and one that has a letter stays as it is.
    #[test]
    fn numbers_within_an_appendix() {
        let number = |text: &str| Number::parse(text).unwrap();
        let within =
            |text: &str, appendix: &str| number(text).within(&number(appendix)).map(|all| all.to_string());
        assert_eq!(within("4.1", "A").as_deref(), Some("A.4.1"));
        assert_eq!(within("4", "B.2").as_deref(), Some("B.2.4"));
        assert_eq!((within("B.1", "A"), within("1", "2")), (None, None));
        let is_whole = ["A", "A.1", "1"].map(|text| number(text).is_whole_appendix());
        assert_eq!(is_whole, [true, false, false]);
    }

    /// spec 004 FR25: numbers of sections, and which one can follow which.
    #[test]
    fn numbers_of_sections() {
        let number = |text: &str| Number::parse(text).unwrap();
        for text in ["1", "5.1.7", "A", "B.2.10", "10.11"] {
            assert_eq!(number(text).to_string(), text);
        }
        for text in ["", "5.", "a", "AB", "1a", "5.1-7", "2017"] {
            assert_eq!(Number::parse(text), None, "{text}");
        }
        for (one, next) in [
            ("1", "2"),
            ("1", "1.1"),
            ("1.1", "1.1.1"),
            ("1.2.3", "1.3"),
            ("1.2.3", "2"),
            ("9", "A"),
            ("A.1", "B"),
        ] {
            assert!(number(one).is_followed_by(&number(next)), "{one} {next}");
        }
        for (one, next) in [
            ("1", "3"),
            ("1", "1.3"),
            ("1.2", "1.2.3"),
            ("2", "1"),
            ("A", "1"),
            ("9", "B"),
            ("1", "1.1.1"),
            ("1", "1"),
        ] {
            assert!(!number(one).is_followed_by(&number(next)), "{one} {next}");
        }
        // A section without a title, whose first one below it has one.
        for (one, next, is_right) in [
            ("2.2.1", "2.3.1", true),
            ("2.2", "2.3.1", true),
            ("2.2.1", "2.3.2", false),
            ("2.2.1", "2.4.1", false),
            ("2", "2.1.1", false),
            ("2.2", "3.1", false),
            ("2.2.1", "3.1.1", false),
        ] {
            assert_eq!(number(one).is_followed_below(&number(next)), is_right, "{one} {next}");
        }
        // What a wrong one between two others stands for: as deep as it is, and one that the third can follow.
        for (before, wrong, after, meant) in [
            ("3.5.22", "3.3.23", "3.5.24", Some("3.5.23")),
            ("A.2.1.4.1", "A.2.4.1.2", "A.2.1.4.3", Some("A.2.1.4.2")),
            ("2", "3.1", "2.2", Some("2.1")),
            ("2.1.3", "4", "3.1", Some("3")),
            ("2.1.3", "4.1", "2.3", Some("2.2")),
            ("3.5.22", "3.3", "3.5.24", None),
            ("3.5.22", "3.3.23", "3.5.25", None),
        ] {
            let found = number(wrong).meant(&number(before), &number(after)).map(|number| number.to_string());
            assert_eq!(found.as_deref(), meant, "{before} {wrong} {after}");
        }
    }

    /// spec 004 FR25: the table of contents says which sections there are. Numbers of steps and of lists are none, a section below
    /// the last level that the table has is one, and what the text hasn't is missing.
    #[test]
    fn sections_are_those_of_the_contents() {
        let text = "\
A Text

Table of Contents

   1.  Introduction ....................................................2
     1.1.  Conventions and a Title That Is Longer than Its Line and
           Goes On .....................................................2
   2. Keys  . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 3
   APPENDIX A - Data                                                   7
   Acknowledgements ....................................................8

1.  Introduction

   Two things:

   1.  This.

   2.  That.

1.1.  Conventions and a Title That Is Longer than Its Line and
      Goes On

   Words.

2.  Keys

   The key.

2.1.  Below the Contents

   More.

Appendix A.  Data

   0 1 2

Acknowledgements

   Thanks.
";
        assert_eq!(names(text), "1, 1.1, 2, 2.1, A, Acknowledgements");
        let rfc = Rfc::read(text);
        assert_eq!((rfc.missing.len(), rfc.renamed.len()), (0, 0));
        let sections = ["1", "2", "2.1"].map(|name| rfc.section(name).unwrap());
        assert_eq!(
            sections.map(|section| (section.has_sections, section.paragraphs.len())),
            [(true, 3), (true, 1), (false, 1)]
        );
        let rfc = Rfc::read(&text.replace("2.  Keys\n", "\n"));
        assert_eq!(rfc.missing.iter().map(|entry| entry.title.as_str()).collect::<Vec<_>>(), ["Keys"]);
    }

    /// spec 004 FR25: without a table of contents, headings are the lines at the margin whose numbers follow each other.
    #[test]
    fn sections_are_found_by_their_numbers() {
        let text = "\
1. Introduction

   One.

   1. No heading.

1.1 Background

A.ISI.EDU is a name.

3. Not the next one

2 - Terms

2.1.  numericString Handling

Appendix A.  Vectors

Appendix -- Sample Code

   int main;
";
        assert_eq!(names(text), "1, 1.1, 2, 2.1, A, Appendix -- Sample Code");
        assert_eq!(read(text)[2].1, "Terms");
        // A heading that goes on as a sentence is one of its section too.
        let rfc = Rfc::read("1. MUST   This word means that\n   it is required.\n\n2. MAY   This one not.\n");
        assert_eq!(
            rfc.sections[0].paragraphs[0].text(),
            "1. MUST   This word means that\n   it is required."
        );
    }

    /// spec 004 FR25: where no heading has a number, each is a line alone at the margin, and its title is its name. The first lines of the text are none, and where a heading has a number that does not fit, nothing is
    /// taken for one.
    #[test]
    fn sections_are_found_by_their_titles() {
        let text = "\
Network Working Group                          A. Author

Request for Comments: 1

       A Text

Status of this Memo

   It is one.

The format of it

   Words, and

   1. a list.

and a line that goes on
   in the next one.

Notes:

   - One.

   An example

References

   None.
";
        assert_eq!(names(text), "Status of this Memo, The format of it, Notes, References");
        let rfc = Rfc::read(text);
        assert_eq!(rfc.section("The format of it").unwrap().paragraphs.len(), 3);
        assert_eq!(names(&text.replace("Notes:", "2. Notes")), "Status of this Memo, References");
    }
}
