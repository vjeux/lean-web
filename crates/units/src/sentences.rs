//! What a passage of a text says that binds: what must, should or may be. And which of it is quoted somewhere.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

use crate::citations::{Citation, citations};
use crate::unit::Kind;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Binding {
    Must,
    Should,
    /// Only in capitals: `may` is an ordinary word.
    May,
}

impl Binding {
    /// What a unit waits for while such a sentence of it is neither quoted nor an open point.
    pub fn waits(self) -> &'static str {
        match self {
            Binding::Must => "a sentence that says what must be",
            Binding::Should => "a sentence that says what should be",
            Binding::May => "a sentence that says what may be",
        }
    }
}

/// What a paragraph is made of. It says which words bind in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    Prose,
    /// A table, a figure, or a notation with its comments: `-- the version must be v2`. `OPTIONAL` is one of ASN.1's words.
    Notation,
    /// Code that shows how to do something, with its comments. Only capitals bind.
    Code,
}

/// What a text says of words that bind.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Convention {
    /// They do so in small letters and in capitals.
    #[default]
    Rfc2119,
    /// Only in capitals.
    Rfc8174,
    /// Nothing. Then capitals are those of a notation, where they are in one: `OPTIONAL` and `MUST CONTAIN` are of ASN.1.
    None,
}

/// A passage: paragraphs, and what is no prose between them.
#[derive(Clone, Debug, Default)]
pub struct Passage {
    /// Everything, in one line for each paragraph.
    text: String,
    /// What each paragraph is made of, and how far to the right it begins, in points.
    paragraphs: Vec<(Form, f64)>,
    /// What those of a construct are, by their numbers, and what they wait for: a table, a step.
    constructs: BTreeMap<usize, (Kind, &'static str)>,
    words: Vec<Word>,
    /// The words that bind, by their numbers.
    bindings: Vec<(usize, Binding)>,
    convention: Convention,
}

#[derive(Clone, Debug)]
struct Word {
    /// Letters and digits, in small letters.
    text: String,
    place: Range<usize>,
}

/// The words of a text, without what is between them, so that a hyphen at the end of a line or another kind of quotation
/// mark makes no difference.
fn words(text: &str, start: usize) -> Vec<Word> {
    let mut words: Vec<Word> = Vec::new();
    let mut open: Option<usize> = None;
    for (i, c) in text.char_indices().chain([(text.len(), ' ')]) {
        match (c.is_alphanumeric(), open) {
            (true, None) => open = Some(i),
            (false, Some(from)) => {
                words.push(Word { text: text[from..i].to_lowercase(), place: start + from..start + i });
                open = None;
            }
            _ => {}
        }
    }
    words
}

/// Marks around a word that is mentioned and not used: `"MUST"`.
const QUOTES: [char; 6] = ['"', '“', '”', '\'', '’', '‘'];

impl Passage {
    /// A passage of a text that says that words bind "when, and only when, they appear in all capitals".
    pub fn of_capitals() -> Passage {
        Passage { convention: Convention::Rfc8174, ..Passage::default() }
    }

    /// A passage of a text that does not say what words in capitals mean.
    pub fn without_convention() -> Passage {
        Passage { convention: Convention::None, ..Passage::default() }
    }

    pub fn push(&mut self, paragraph: &str, form: Form) {
        self.push_at(paragraph, form, 0.0);
    }

    /// Add a paragraph that begins so many points to the right, which says in which list it stands.
    pub fn push_at(&mut self, paragraph: &str, form: Form, left: f64) {
        self.paragraphs.push((form, left));
        let start = self.text.len();
        let line = paragraph.split_whitespace().collect::<Vec<_>>().join(" ");
        self.text += &line;
        self.text.push('\n');
        let first = self.words.len();
        self.words.extend(words(&line, start));
        for i in first..self.words.len() {
            if let Some(binding) = self.binding(first, i, form)
                && !self.is_mentioned(i)
            {
                self.bindings.push((i, binding));
            }
        }
    }

    /// Say that the last paragraph is of a construct: what kind of unit it is by itself, and what it waits for.
    pub fn is_of(&mut self, kind: Kind, waits: &'static str) {
        if let Some(last) = self.paragraphs.len().checked_sub(1) {
            self.constructs.insert(last, (kind, waits));
        }
    }

    /// Of which construct a paragraph is.
    pub fn construct(&self, paragraph: usize) -> Option<(Kind, &'static str)> {
        self.constructs.get(&paragraph).copied()
    }

    pub fn is_empty(&self) -> bool {
        self.words.is_empty()
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    fn written(&self, i: usize) -> &str {
        &self.text[self.words[i].place.clone()]
    }

    /// What the word number `i` says, in the paragraph that begins with the word `first`.
    fn binding(&self, first: usize, i: usize, form: Form) -> Option<Binding> {
        let word = self.written(i);
        let word_before = |n: usize| (i >= first + n).then(|| self.written(i - n));
        let is_said = || {
            // `is required`, `are not required`, `be always required`. ASN.1 has `ARE required`.
            const BE: [&str; 7] = ["is", "are", "be", "was", "were", "been", "being"];
            [1, 2].iter().any(|n| word_before(*n).is_some_and(|word| BE.contains(&word)))
        };
        let has_convention = self.convention != Convention::None;
        let has_capitals = has_convention || form == Form::Prose;
        match word {
            "MUST" | "SHALL" | "REQUIRED" if has_capitals => Some(Binding::Must),
            "SHOULD" | "RECOMMENDED" | "OUGHT" if has_capitals => Some(Binding::Should),
            "MAY" if has_capitals => Some(Binding::May),
            "OPTIONAL" if has_convention && form == Form::Prose => Some(Binding::May),
            _ if form == Form::Code || self.convention == Convention::Rfc8174 => None,
            "must" | "Must" | "shall" | "Shall" | "forbidden" | "prohibited" | "disallowed" => {
                Some(Binding::Must)
            }
            "allowed" | "permitted" if word_before(1) == Some("not") => Some(Binding::Must),
            "allowed" | "permitted" if word_before(1) == Some("be") && word_before(2) == Some("not") => {
                Some(Binding::Must)
            }
            "required" if is_said() => Some(Binding::Must),
            "should" | "Should" | "ought" => Some(Binding::Should),
            // `We recommend that …`, and not `it is not for this document to recommend one`.
            "recommend" | "recommends" if word_before(1) != Some("to") => Some(Binding::Should),
            "recommended" | "encouraged" | "discouraged" | "advised" if is_said() => Some(Binding::Should),
            _ => None,
        }
    }

    /// Whether a word is mentioned and not used: in quotation marks, or in the sentence that says how such words are to be
    /// read, "The key words "MUST", …".
    fn is_mentioned(&self, i: usize) -> bool {
        let place = &self.words[i].place;
        let before = self.text[..place.start].chars().next_back();
        let after = self.text[place.end..].chars().next();
        if [before, after].iter().any(|c| c.is_some_and(|c| QUOTES.contains(&c))) {
            return true;
        }
        let sentence = self.sentence(i).to_lowercase();
        sentence.contains("key word") && sentence.contains("interpreted")
    }

    /// The sentence with the word number `i`.
    fn sentence(&self, i: usize) -> &str {
        &self.text[self.sentence_at(self.words[i].place.start)]
    }

    /// Where the sentence is that has this place.
    pub fn sentence_at(&self, at: usize) -> Range<usize> {
        let from = self.text[..at].rfind('\n').map_or(0, |n| n + 1);
        let to = self.text[at..].find('\n').map_or(self.text.len(), |n| at + n);
        let line = &self.text[from..to];
        let ends = sentence_ends(line);
        let start = ends.iter().copied().filter(|end| from + end <= at).max().unwrap_or(0);
        let end = ends.iter().copied().find(|end| from + end > at).unwrap_or(line.len());
        let own = &line[start..end];
        let start = from + start + (own.len() - own.trim_start().len());
        start..start + own.trim().len()
    }

    /// Everything that the passage says, in its order: each sentence of its prose, and each paragraph that is no prose as a whole.
    pub fn parts(&self) -> Vec<(Form, &str)> {
        let own = self.places_of_parts().into_iter();
        own.map(|(paragraph, place)| (self.paragraphs[paragraph].0, &self.text[place])).collect()
    }

    /// Where these parts are, each with the number of its paragraph.
    pub fn places_of_parts(&self) -> Vec<(usize, Range<usize>)> {
        let mut found = Vec::new();
        let mut from = 0;
        for (i, (line, (form, _))) in self.text.lines().zip(&self.paragraphs).enumerate() {
            let mut start = 0;
            let ends = if *form == Form::Prose { sentence_ends(line) } else { vec![] };
            for end in ends.into_iter().chain([line.len()]) {
                let own = &line[start..end];
                let at = from + start + (own.len() - own.trim_start().len());
                if !own.trim().is_empty() {
                    found.push((i, at..at + own.trim().len()));
                }
                start = end;
            }
            from += line.len() + 1;
        }
        found
    }

    /// The rules of the passage: its sentences that bind, in their order. An item of a list stands with the sentence that announces it, as
    /// `If the encoding is primitive, then:`, and one that announces a list stands with those of its items that are no rules by themselves:
    /// `A sender shall:` says nothing without them. When all of them are rules, it stands with each and is none itself.
    pub fn rules(&self) -> Vec<Rule> {
        self.rules_and_places().0
    }

    /// Whether the passage says something that is part of no rule.
    pub fn says_more(&self) -> bool {
        self.rules_and_places().1.iter().any(|(_, rules)| rules.is_empty())
    }

    /// Where each sentence is, with the rules that say it, by their numbers from 1. One that only announces rules is said with each of them, and one
    /// that belongs to none has none.
    pub fn places_of_rules(&self) -> Vec<Placed> {
        self.rules_and_places().1
    }

    fn rules_and_places(&self) -> (Vec<Rule>, Vec<Placed>) {
        let mut found: Vec<Rule> = Vec::new();
        let mut places: Vec<(Range<usize>, Option<usize>)> = Vec::new();
        let mut lists = Lists::default();
        let mut at = 0;
        for (line, &(form, left)) in self.text.lines().zip(&self.paragraphs) {
            let from = at;
            at += line.len() + 1;
            let marks = marks_of_an_item(line);
            // What stands between paragraphs and is about them, or no prose: a note, an example, a formula.
            let is_note = line.starts_with("NOTE") || line.starts_with("EXAMPLE");
            let is_beside = marks.is_empty() && (is_note || form != Form::Prose);
            if !is_beside {
                lists.place(&marks, left);
            }
            let around: Vec<Announced> = if is_beside { vec![] } else { lists.announced() };
            let mut last = None;
            let mut start = 0;
            for end in sentence_ends(line).into_iter().chain([line.len()]) {
                let own = line[start..end].trim();
                // The space in front of a sentence belongs to the one before it.
                let space = line[start..end].len() - line[start..end].trim_start().len();
                let place = from + start + space..from + end;
                let bindings = self.bindings_at(place.clone());
                start = end;
                if own.is_empty() {
                    continue;
                }
                let mut rule = None;
                if !bindings.is_empty() {
                    around.iter().filter_map(|own| own.rule).for_each(|rule| found[rule].has_rules = true);
                    let before = around.iter().map(|own| format!("{}\n", own.text)).collect();
                    rule = Some(found.len());
                    let items = String::new();
                    found.push(Rule { own: own.to_string(), before, items, bindings, has_rules: false });
                    lists.now.iter_mut().filter(|_| !is_beside).for_each(|list| list.is_said = true);
                } else if let Some(of) = lists.now.last().filter(|list| !is_beside && !list.is_said)
                    && let Some(Announced { rule: Some(of), .. }) = of.announced
                {
                    rule = Some(of);
                    found[of].items += &format!("\n{own}");
                }
                places.push((place, rule));
                last = announces(own, form).then(|| Announced { text: own.to_string(), rule });
            }
            // A note between a sentence and its list changes nothing.
            if !is_beside || last.is_some() {
                lists.before = Some(Before { announced: last, left, depth: lists.now.len() });
            }
        }
        let is_one: Vec<bool> = found.iter().map(|rule| !rule.has_rules || !rule.items.is_empty()).collect();
        let number = |rule: usize| is_one[..=rule].iter().filter(|is_one| **is_one).count();
        let numbers = |rule: usize| -> Vec<usize> {
            let before = format!("{}\n", found[rule].own);
            let is_with = |other: &usize| is_one[*other] && found[*other].before.contains(&before);
            match is_one[rule] {
                true => vec![number(rule)],
                false => (0..found.len()).filter(is_with).map(number).collect(),
            }
        };
        let places = places.into_iter().map(|(place, rule)| (place, rule.map_or(vec![], numbers))).collect();
        let mut is_one = is_one.iter();
        found.retain(|_| is_one.next() == Some(&true));
        (found, places)
    }

    /// What the words in a part of the text bind to.
    fn bindings_at(&self, place: Range<usize>) -> BTreeSet<Binding> {
        let is_there = |(i, _): &&(usize, Binding)| place.contains(&self.words[*i].place.start);
        self.bindings.iter().filter(is_there).map(|(_, binding)| *binding).collect()
    }

    /// Where the sentences are that bind, once for each word that does, and where that word is quoted: nowhere, or at each of these places.
    pub fn places_that_bind<'a>(
        &self,
        quotations: &'a [Quotation],
    ) -> Vec<(Range<usize>, Binding, BTreeSet<&'a str>)> {
        let quoted = if self.bindings.is_empty() { vec![] } else { self.words_quoted(quotations) };
        let of = |(i, binding): &(usize, Binding)| {
            let by = quoted.iter().filter(|(words, _)| words.contains(i)).map(|(_, own)| own.at());
            (self.sentence_at(self.words[*i].place.start), *binding, by.collect())
        };
        self.bindings.iter().map(of).collect()
    }

    /// Every sentence that binds, with all that it says.
    pub fn sentences(&self) -> Vec<(Binding, &str)> {
        self.open(&vec![false; self.words.len()])
    }

    /// The sentences of which a word that binds is in none of the quotations.
    pub fn not_quoted(&self, quotations: &[Quotation]) -> Vec<(Binding, &str)> {
        if self.bindings.is_empty() {
            return Vec::new();
        }
        self.open(&self.quoted(quotations))
    }

    /// The sentences of which something is in none of the quotations and in none of these parts of the text: everything that nobody accounts
    /// for, whether it binds or not. A quotation has every sign as the text has it: `>=` is not `>`.
    pub fn not_said(&self, quotations: &[&Quotation], said: &[Range<usize>]) -> Vec<&str> {
        let places = self.places_not_said(quotations, said);
        let mut found: Vec<&str> = places.into_iter().map(|place| &self.text[place]).collect();
        found.dedup();
        found
    }

    /// Where these sentences are, also of those with the same words.
    pub fn places_not_said(&self, quotations: &[&Quotation], said: &[Range<usize>]) -> Vec<Range<usize>> {
        let mut found: Vec<Range<usize>> = Vec::new();
        for (token, is_quoted) in self.tokens_quoted(quotations) {
            if !is_quoted && token.says_something(&self.text) && !said.iter().any(|part| token.is_in(part)) {
                let place = self.sentence_at(token.place.start);
                if found.last() != Some(&place) {
                    found.push(place);
                }
            }
        }
        found
    }

    /// Where the words and signs are that say something and are in none of these parts of the text, but in quotations, each with where these stand: what nothing but them accounts for.
    pub fn said_only_by<'a>(
        &self,
        quotations: &[&'a Quotation],
        said: &[Range<usize>],
    ) -> Vec<(Range<usize>, BTreeSet<&'a str>)> {
        if quotations.is_empty() {
            return Vec::new();
        }
        let is_one =
            |token: &Token| token.says_something(&self.text) && !said.iter().any(|part| token.is_in(part));
        let own = self.tokens_with(quotations).into_iter();
        let own = own.filter(|(token, by)| !by.is_empty() && is_one(token));
        own.map(|(token, by)| (token.place, by)).collect()
    }

    /// Where the words and signs are that are in the quotations.
    pub fn places_quoted(&self, quotations: &[&Quotation]) -> Vec<Range<usize>> {
        let all = self.tokens_quoted(quotations).into_iter().filter(|(_, is_quoted)| *is_quoted);
        all.map(|(token, _)| token.place).collect()
    }

    /// Whether a part of the text is in the quotations and in these other parts of it, all of it.
    pub fn is_said(&self, quotations: &[&Quotation], said: &[Range<usize>], part: &Range<usize>) -> bool {
        let own = self.tokens_quoted(quotations).into_iter().filter(|(token, _)| token.is_in(part));
        let mut own = own.filter(|(token, _)| token.says_something(&self.text));
        own.all(|(token, is_quoted)| is_quoted || said.iter().any(|of| token.is_in(of)))
    }

    /// Whether the text has a quotation, word for word and sign for sign, but for what `…` leaves out and for words with brackets, `[a]s`,
    /// which are not the text's. What is around these stands in the text in the same order, one part behind the other.
    pub fn has(&self, quotation: &str) -> bool {
        is_in(&line_of(&self.text), quotation, LEAST)
    }

    /// The words and signs, each with where it is quoted.
    fn tokens_with<'a>(&self, quotations: &[&'a Quotation]) -> Vec<(Token, BTreeSet<&'a str>)> {
        let tokens = tokens(&self.text);
        let line = line_of(&self.text);
        let mut starts = Vec::new();
        let mut at = 0;
        for token in &tokens {
            starts.push(at);
            at += token.place.len() + 1;
        }
        let mut found = vec![BTreeSet::new(); tokens.len()];
        for quotation in quotations {
            for piece in &quotation.exact {
                let places: Vec<usize> = line.match_indices(piece.as_str()).map(|(at, _)| at).collect();
                if count_words(piece) < LONG && places.len() > 1 {
                    continue;
                }
                for at in places {
                    let first = starts.partition_point(|start| *start < at);
                    let end = starts.partition_point(|start| *start < at + piece.len() - 1);
                    for own in &mut found[first..end] {
                        own.insert(quotation.at());
                    }
                }
            }
        }
        tokens.into_iter().zip(found).collect()
    }

    /// The words and signs, and whether they are in one of the quotations.
    fn tokens_quoted(&self, quotations: &[&Quotation]) -> Vec<(Token, bool)> {
        self.tokens_with(quotations).into_iter().map(|(token, by)| (token, !by.is_empty())).collect()
    }

    /// Of each part that is quoted as a whole, where each of its words and signs is; of any other nothing.
    pub fn parts_said<'a>(&self, quotations: &[&'a Quotation]) -> Vec<Vec<BTreeSet<&'a str>>> {
        let tokens = if quotations.is_empty() { vec![] } else { self.tokens_with(quotations) };
        let said = |place: &Range<usize>| -> Vec<BTreeSet<&'a str>> {
            let own = tokens.iter().filter(|(token, _)| token.is_in(place));
            let own = own.filter(|(token, _)| token.says_something(&self.text));
            let all: Vec<BTreeSet<&'a str>> = own.map(|(_, by)| by.clone()).collect();
            if all.iter().any(BTreeSet::is_empty) { Vec::new() } else { all }
        };
        self.places_of_parts().iter().map(|(_, place)| said(place)).collect()
    }

    /// Which words are in one of the quotations.
    fn quoted(&self, quotations: &[Quotation]) -> Vec<bool> {
        let mut is_quoted = vec![false; self.words.len()];
        let quoted = self.words_quoted(quotations);
        quoted.into_iter().for_each(|(own, _)| is_quoted[own].fill(true));
        is_quoted
    }

    /// The words that quotations have: those from the first of a range up to the one before its end.
    fn words_quoted<'a>(&self, quotations: &'a [Quotation]) -> Vec<(Range<usize>, &'a Quotation)> {
        let mut found = Vec::new();
        let line: String = self.words.iter().map(|word| format!(" {}", word.text)).collect::<String>() + " ";
        // Where each word starts in that line.
        let starts: Vec<usize> = self
            .words
            .iter()
            .scan(0, |at, word| {
                let start = *at;
                *at += word.text.len() + 1;
                Some(start)
            })
            .collect();
        for quotation in quotations {
            for piece in &quotation.pieces {
                let places: Vec<usize> = line.match_indices(piece.as_str()).map(|(at, _)| at).collect();
                // Few words say which sentence they are from only where they are nowhere else.
                if piece.split_whitespace().count() < LONG && places.len() > 1 {
                    continue;
                }
                for at in places {
                    let first = starts.partition_point(|start| *start < at);
                    let end = starts.partition_point(|start| *start < at + piece.len() - 1);
                    found.push((first..end, quotation));
                }
            }
        }
        found
    }

    fn open(&self, is_quoted: &[bool]) -> Vec<(Binding, &str)> {
        let mut found: Vec<(Binding, &str)> = Vec::new();
        for (i, binding) in self.bindings.iter().filter(|(i, _)| !is_quoted[*i]) {
            let sentence = self.sentence(*i);
            if !found.contains(&(*binding, sentence)) {
                found.push((*binding, sentence));
            }
        }
        found
    }
}

/// Where a sentence is, with the rules that say it.
pub type Placed = (Range<usize>, Vec<usize>);

/// A sentence that says what must, should or may be.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub own: String,
    /// The sentences that announce the lists that it is in, each with a line break.
    before: String,
    /// The items that it announces and that are no rules, each behind a line break.
    pub items: String,
    pub bindings: BTreeSet<Binding>,
    /// Whether it announces some that are.
    has_rules: bool,
}

impl Rule {
    /// All that it says, with what stands around it in its lists.
    pub fn text(&self) -> String {
        format!("{}{}{}", self.before, self.own, self.items)
    }
}

/// The sentence that announces a list.
#[derive(Clone, Debug)]
struct Announced {
    text: String,
    /// The rule that it is or belongs to.
    rule: Option<usize>,
}

/// Whether a sentence announces a list that stands behind it: with a colon, or in the middle of it, as in `represented by either`.
fn announces(sentence: &str, form: Form) -> bool {
    const OPEN: [&str; 16] = [
        "and", "are", "as", "be", "by", "either", "for", "if", "is", "of", "or", "that", "then", "to",
        "when", "where",
    ];
    let last = sentence.rsplit(' ').next().unwrap_or_default();
    sentence.ends_with(':') || form == Form::Prose && OPEN.contains(&last)
}

/// A list of items.
struct List {
    /// Nothing where no sentence announces it.
    announced: Option<Announced>,
    /// How far to the right its items begin.
    left: f64,
    /// What the last item begins with.
    last: Vec<Mark>,
    /// Whether the last item has said a rule. What follows there belongs to that, and not to the sentence that announces the list.
    is_said: bool,
}

/// The paragraph before, how far to the right it begins, and in how many lists it is.
struct Before {
    announced: Option<Announced>,
    left: f64,
    depth: usize,
}

/// The lists that a paragraph is in, the innermost last. A page shows them by how far to the right their items begin.
#[derive(Default)]
struct Lists {
    now: Vec<List>,
    before: Option<Before>,
}

/// What begins no further apart than this, in points, is meant to begin at the same place: `10.` begins one digit before `9.`.
const NEAR: f64 = 8.0;

impl Lists {
    /// Go on to the next paragraph, which begins with these marks if it is an item.
    fn place(&mut self, marks: &[Mark], left: f64) {
        if marks.is_empty() {
            // Behind the items' marks it is a part of the last one, and else behind the list.
            self.now.retain(|list| list.left < left - NEAR);
            return;
        }
        let is_here = |list: &List| (list.left - left).abs() <= NEAR;
        if let Some(at) = self.now.iter().rposition(|list| is_here(list) && !list.next(marks).is_empty()) {
            self.now.truncate(at + 1);
            let list = &mut self.now[at];
            list.last = list.next(marks);
            list.is_said = false;
            return;
        }
        // A list begins. Where the item before announces it with a colon, it can begin where that one does and is still in it.
        let before = self.before.take().filter(|own| own.left <= left + NEAR && own.announced.is_some());
        let depth = before.as_ref().map_or(0, |own| own.depth);
        let mut at = 0;
        self.now.retain(|list| {
            at += 1;
            list.left < left - NEAR || at <= depth && is_here(list)
        });
        let announced = before.and_then(|own| own.announced);
        self.now.push(List { announced, left, last: marks.to_vec(), is_said: false });
    }

    /// The sentences that announce these lists.
    fn announced(&self) -> Vec<Announced> {
        self.now.iter().filter_map(|list| list.announced.clone()).collect()
    }
}

impl List {
    /// The marks of an item that go on from the last one; none where they do not.
    fn next(&self, marks: &[Mark]) -> Vec<Mark> {
        let is_next = |own: &&Mark| {
            self.last.iter().any(|last| match (last, own) {
                (Mark::Letter(last), Mark::Letter(own))
                | (Mark::Digit(last), Mark::Digit(own))
                | (Mark::Roman(last), Mark::Roman(own)) => last + 1 == *own,
                (last, own) => (last, *own) == (&Mark::Sign, &Mark::Sign),
            })
        };
        marks.iter().filter(is_next).copied().collect()
    }
}

/// What an item begins with: `a)` and `(b)`, `1.`, `iv)`, or a sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mark {
    Letter(usize),
    Digit(usize),
    Roman(usize),
    Sign,
}

/// What a paragraph begins with that is an item of a list, in every way to read it, for `i)` is a letter and a number; and nothing for others.
fn marks_of_an_item(line: &str) -> Vec<Mark> {
    const ROMAN: [&str; 12] = ["i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii"];
    let mark = line.split(' ').next().unwrap_or_default();
    if matches!(mark, "–" | "—" | "-" | "•" | "*" | "o") {
        return vec![Mark::Sign];
    }
    let Some(inside) = mark.strip_suffix([')', '.']) else { return vec![] };
    let inside = inside.strip_prefix('(').unwrap_or(inside);
    let roman = ROMAN.iter().position(|own| *own == inside).map(|n| Mark::Roman(n + 1));
    let letter = match inside.as_bytes() {
        [letter @ b'a'..=b'z'] => Some(Mark::Letter(usize::from(letter - b'a') + 1)),
        _ => None,
    };
    let digit = inside.parse().ok().filter(|_| inside.len() < 3).map(Mark::Digit);
    [roman, letter, digit].into_iter().flatten().collect()
}

/// So many words of a quotation are from every place where they stand.
const LONG: usize = 8;

/// How many words a quotation has at least, for one or two are in every text.
const LEAST: usize = 3;

/// The fewest words that say anything of a sentence: of a quotation, and of a comment for each rule that it names.
pub const SHORT: usize = 4;

/// What stands between quotation marks: its pieces, for `…` leaves something out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quotation {
    /// The words of each, as `Passage::not_quoted` looks for them.
    pieces: Vec<String>,
    /// The words and signs of each, as `Passage::not_said` looks for them.
    exact: Vec<String>,
    /// The places that are named right behind it, `"…" (§2.1)`, or behind several in a row.
    places: Vec<Citation>,
    /// Where it stands, `<path>:<line>` of the comment.
    at: Arc<str>,
}

impl Quotation {
    /// The same, which stands there.
    pub fn standing_at(self, at: &Arc<str>) -> Quotation {
        Quotation { at: Arc::clone(at), ..self }
    }

    /// Where it stands.
    pub fn at(&self) -> &str {
        &self.at
    }

    /// Whether it can be from a section of a text, by the places that it names. One that names none can be from everywhere.
    pub fn is_from(&self, text: &str, section: &str) -> bool {
        let is_it = |place: &Citation| {
            place.text == text && place.section.as_deref().is_none_or(|own| own == section)
        };
        self.places.is_empty() || self.places.iter().any(is_it)
    }
}

/// The words and signs of some paragraphs, made once for whoever holds many quotations to them.
pub struct Line(String);

impl Line {
    /// Of these paragraphs, which can have bars before their lines where a text shows what it changes in another one.
    pub fn of(text: &str) -> Line {
        let lines = text.lines().map(|line| line.trim_start().strip_prefix("| ").unwrap_or(line));
        Line(line_of(&lines.collect::<Vec<_>>().join("\n")))
    }

    /// Whether a quotation is there, word for word and sign for sign, also one of a word or two: but for what `…` leaves out, for words with brackets, and for a letter in
    /// brackets, `[a]s`, which is a small or a capital one there.
    pub fn has(&self, quotation: &str) -> bool {
        let mut ways = vec![String::new()];
        let mut rest = quotation;
        while let Some(at) = rest.find('[') {
            let inside = rest[at + 1..].split(']').next().unwrap_or_default();
            let mut letters = inside.chars();
            let letter = letters.next().filter(|c| c.is_alphabetic() && letters.next().is_none());
            let end = at + 1 + inside.len();
            let Some(letter) = letter.filter(|_| rest[end..].starts_with(']')) else {
                ways.iter_mut().for_each(|way| way.push_str(&rest[..=at]));
                rest = &rest[at + 1..];
                continue;
            };
            let both = [letter.to_lowercase().to_string(), letter.to_uppercase().to_string()];
            ways = ways
                .iter()
                .flat_map(|way| both.iter().map(move |own| format!("{way}{}{own}", &rest[..at])))
                .collect();
            rest = &rest[end + 1..];
        }
        // `R[i]` is the text's own.
        is_in(&self.0, quotation, 0) || ways.iter().any(|way| is_in(&self.0, &format!("{way}{rest}"), 0))
    }
}

/// A word, or a sign.
struct Token {
    place: Range<usize>,
}

impl Token {
    fn is_in(&self, part: &Range<usize>) -> bool {
        part.start <= self.place.start && self.place.end <= part.end
    }

    /// Whether it is a word or a sign of a formula, and not one that only ends or divides a sentence.
    fn says_something(&self, text: &str) -> bool {
        let is_apart = || text[..self.place.start].ends_with(' ') && text[self.place.end..].starts_with(' ');
        match &text[self.place.clone()] {
            "=" | "<" | ">" | "+" | "*" | "/" | "&" | "|" | "^" | "%" | "~" => true,
            "-" => is_apart(),
            own => own.starts_with(char::is_alphanumeric),
        }
    }
}

/// The words and signs of a text, whatever is between them. The mark of an item, a star behind `:`, `;` or `.`, is none.
fn tokens(text: &str) -> Vec<Token> {
    let mut found: Vec<Token> = Vec::new();
    let mut is_word = false;
    for (at, c) in text.char_indices() {
        if c.is_alphanumeric()
            && is_word
            && let Some(last) = found.last_mut()
        {
            last.place.end = at + c.len_utf8();
        } else if !c.is_whitespace() {
            let is_behind = found.last().is_none_or(|last| {
                text[last.place.end..at].contains('\n')
                    || matches!(&text[last.place.clone()], ":" | ";" | ".")
            });
            if c != '*' || !is_behind {
                found.push(Token { place: at..at + c.len_utf8() });
            }
        }
        is_word = c.is_alphanumeric();
    }
    found
}

/// The words and signs of a text with one space around each.
fn line_of(text: &str) -> String {
    let all = tokens(text).into_iter().map(|token| format!(" {}", &text[token.place]));
    all.collect::<String>() + " "
}

/// The parts of a quotation around its words with brackets.
fn without_brackets(part: &str) -> Vec<String> {
    let mut pieces = vec![String::new()];
    let mut is_inside = false;
    for word in part.split_whitespace() {
        if word.contains('[') || is_inside {
            is_inside = !word.contains(']');
            pieces.push(String::new());
        } else if let Some(piece) = pieces.last_mut() {
            *piece += &format!("{word} ");
        }
    }
    pieces
}

/// Whether a line of words and signs has a quotation, in one of the ways to read it, and with so many words at the least.
fn is_in(line: &str, quotation: &str, least: usize) -> bool {
    // `[…]` is another way to write `…`.
    let whole = quotation.replace("[…]", "…").replace("[...]", "…");
    // The ways to read it, by what can also be the text's own: brackets and three points.
    let with_points: Vec<&str> = whole.split('…').collect();
    let with_brackets: Vec<&str> = with_points.iter().flat_map(|part| part.split("...")).collect();
    let without: Vec<String> = with_brackets.iter().flat_map(|part| without_brackets(part)).collect();
    let brackets_only: Vec<String> = with_points.iter().flat_map(|part| without_brackets(part)).collect();
    let of = |parts: &[&str]| parts.iter().map(|part| part.to_string()).collect::<Vec<_>>();
    [vec![quotation.to_string()], of(&with_points), of(&with_brackets), brackets_only, without]
        .iter()
        .any(|parts| has_in_order(line, parts, least))
}

/// Whether a line of words and signs has these parts one behind the other, and whether they say enough to be from there.
fn has_in_order(line: &str, parts: &[String], least: usize) -> bool {
    let mut from = 0;
    let mut words = 0;
    for part in parts.iter().map(|part| line_of(part)).filter(|part| !part.trim().is_empty()) {
        // The space behind a part is also the one before the next.
        let Some(at) = line[from..].find(&part) else { return false };
        from += at + part.len() - 1;
        words += count_words(&part);
    }
    words >= least
}

fn count_words(piece: &str) -> usize {
    piece.split_whitespace().filter(|token| token.starts_with(char::is_alphanumeric)).count()
}

/// Where the quotation marks of a comment are.
fn marks(comment: &str) -> Vec<usize> {
    comment.char_indices().filter(|(_, c)| matches!(c, '"' | '“' | '”')).map(|(i, _)| i).collect()
}

/// The quotations of a comment, each from its first mark to its last one, with the places in the parenthesis right behind it: `"…" (§2.1)`.
/// Several in a row can have one for all of them, `"…", "…" and "…" (§2.1)`. `of` is the text of a section that comes without one.
fn with_places(comment: &str, of: Option<&str>) -> Vec<(Range<usize>, Places)> {
    // A mark opens a quotation at the beginning of a word, also inside of another one.
    let mut found: Vec<Range<usize>> = Vec::new();
    let (mut depth, mut start) = (0, 0);
    for at in marks(comment) {
        let before = comment[..at].chars().next_back();
        if before.is_none_or(|c| c.is_whitespace() || matches!(c, '(' | '[')) {
            start = if depth == 0 { at } else { start };
            depth += 1;
        } else if depth > 0 {
            depth -= 1;
            if depth == 0 {
                found.push(start..at + comment[at..].chars().next().map_or(0, char::len_utf8));
            }
        }
    }
    let mut all: Vec<(Range<usize>, Places)> = Vec::new();
    for (n, own) in found.iter().enumerate().rev() {
        let rest = comment[own.end..].trim_start_matches(|c: char| c.is_whitespace() || ",;:".contains(c));
        let rest = ["and", "or"].iter().find_map(|word| rest.strip_prefix(word)).unwrap_or(rest).trim_start();
        let at = comment.len() - rest.len();
        let places = match rest.strip_prefix('(').and_then(|inside| inside.find(')')) {
            Some(length) => {
                let before = citations(&comment[..at], of);
                let mut all = citations(&comment[..at + length + 2], of);
                let here = all.places.split_off(before.places.len());
                let is_of_others = all.of_others > before.of_others;
                Places { here, is_of_others, is_alone: all.alone > before.alone }
            }
            // The next one of a row.
            None if found.get(n + 1).is_some_and(|next| next.start == at) => {
                all.last().map(|(_, places)| places.clone()).unwrap_or_default()
            }
            None => Places::default(),
        };
        all.push((own.clone(), places));
    }
    all
}

/// The places behind a quotation.
#[derive(Clone, Debug, Default)]
struct Places {
    here: Vec<Citation>,
    /// Whether one of them is of a text that has no name here, `(§5.3.4; RFC 4648 §7)`.
    is_of_others: bool,
    /// Whether one of them came without a text.
    is_alone: bool,
}

/// A quotation with the places right behind it, without its marks.
pub struct Quoted {
    pub quotation: String,
    pub places: Vec<Citation>,
    /// Whether one of them came without a text, and so is of the last one that was named.
    pub is_alone: bool,
}

/// The quotations of a comment that name a place right behind them, each without its marks: none that can be of a text which has no name here.
pub fn placed(comment: &str, of: Option<&str>) -> Vec<Quoted> {
    let all = all_quoted(comment, of).into_iter();
    all.filter(|(_, places)| !places.here.is_empty() && !places.is_of_others)
        .map(|(quotation, Places { here, is_alone, .. })| Quoted { quotation, places: here, is_alone })
        .collect()
}

/// All of them, in their order, each without its marks: one that stands inside of another is a part of that.
pub fn quoted_in(comment: &str, of: Option<&str>) -> Vec<(String, Vec<Citation>)> {
    all_quoted(comment, of).into_iter().map(|(own, places)| (own, places.here)).collect()
}

fn all_quoted(comment: &str, of: Option<&str>) -> Vec<(String, Places)> {
    let all = with_places(comment, of).into_iter().rev();
    let inside = |own: Range<usize>| {
        let text = comment[own].split_whitespace().collect::<Vec<_>>().join(" ");
        let mut inside = text.chars();
        let _marks = (inside.next(), inside.next_back());
        inside.as_str().to_string()
    };
    all.map(|(own, places)| (inside(own), places)).collect()
}

/// What a comment quotes. A quotation can have marks inside of it, so that each two marks may be its ends; one that is no
/// quotation has words that no text has. `of` is the text of a section that comes without one.
pub fn quotations(comment: &str, of: Option<&str>) -> Vec<Quotation> {
    let marks = marks(comment);
    let places = with_places(comment, of);
    let mut found = Vec::new();
    for (n, from) in marks.iter().enumerate() {
        // Between marks that are far apart there is more than one quotation.
        for to in marks[n + 1..].iter().take(8) {
            let inside = &comment[*from..*to];
            let pieces: Vec<String> = inside
                .split('…')
                .flat_map(|piece| piece.split("..."))
                .map(|piece| words(piece, 0).iter().map(|word| format!(" {}", word.text)).collect::<String>())
                .filter(|piece| piece.split_whitespace().count() >= SHORT)
                .map(|piece| piece + " ")
                .collect();
            // With its signs a quotation can have the points of the text itself: `CMODE[0], ..., CMODE[NBLTYPESL - 1]`. And of several
            // sentences, another text can have one.
            let whole = inside.trim_start_matches(['"', '“', '”']);
            let parts = [whole].into_iter().chain(whole.split('…').flat_map(|piece| piece.split("...")));
            let mut exact: Vec<String> = parts
                .flat_map(|part| [part].into_iter().chain(sentences_of(part)))
                .map(line_of)
                .filter(|piece| count_words(piece) >= SHORT)
                .collect();
            exact.sort_unstable();
            exact.dedup();
            if !pieces.is_empty() || !exact.is_empty() {
                let own = places.iter().find(|(place, _)| place.start <= *from && *to < place.end);
                let places = own.map_or_else(Vec::new, |(_, places)| places.here.clone());
                found.push(Quotation { pieces, exact, places, at: Arc::default() });
            }
        }
    }
    found
}

/// So many words in a row of a sentence are from that one.
const OF_ONE: usize = 6;

/// Whether each sentence of a text is called by its number, or is in a quotation with something by which it is told from all others: some words of it in a row, half of it, or all of it. Whoever wrote that had each before them. What is too short to be
/// quoted, such as `Note 1.`, asks for nothing.
pub fn account_for_each<'a>(
    quotations: impl IntoIterator<Item = &'a Quotation>,
    places: &BTreeSet<usize>,
    text: &str,
) -> bool {
    let line = |text: &str| -> String {
        words(text, 0).iter().map(|word| format!(" {}", word.text)).collect::<String>() + " "
    };
    let count = |line: &str| line.split_whitespace().count();
    let pieces: Vec<&String> = quotations.into_iter().flat_map(|own| &own.pieces).collect();
    let is_quoted = |own: &str| {
        pieces.iter().any(|piece| {
            own.contains(piece.as_str()) && (count(piece) >= OF_ONE || 2 * count(piece) >= count(own))
                || piece.contains(own)
        })
    };
    let all = (1..).zip(of_paragraph(text).into_iter().map(line));
    let mut all = all.filter(|(place, own)| places.contains(place) || count(own) >= SHORT).peekable();
    all.peek().is_some() && all.all(|(place, own)| places.contains(&place) || is_quoted(&own))
}

/// The sentences of a paragraph that is one unit, in their order: what a comment and a mark call `flow-content/prose-47/2` is the second of these.
pub fn of_paragraph(text: &str) -> Vec<&str> {
    sentences_of(text).into_iter().filter(|own| own.contains(char::is_alphanumeric)).collect()
}

/// The sentences of a quotation.
fn sentences_of(part: &str) -> Vec<&str> {
    let mut ends = sentence_ends(part);
    ends.push(part.len());
    let starts = [0].into_iter().chain(ends.clone());
    starts.zip(ends).map(|(start, end)| part[start..end].trim()).collect()
}

/// Words with a full stop that ends no sentence.
const ABBREVIATIONS: [&str; 25] = [
    "e.g", "i.e", "etc", "cf", "vs", "sec", "sect", "fig", "al", "no", "nos", "inc", "dr", "mr", "mrs", "st",
    "approx", "resp", "eq", "pp", "vol", "ed", "eds", "viz", "rec",
];

/// Where the sentences of a paragraph end.
fn sentence_ends(line: &str) -> Vec<usize> {
    let mut ends = Vec::new();
    for (at, c) in line.char_indices().filter(|(_, c)| matches!(c, '.' | '?' | '!')) {
        let rest = &line[at + 1..];
        let closing = rest.len() - rest.trim_start_matches(['"', '”', ')', '\'', '’', ']']).len();
        let after = &rest[closing..];
        let Some(next) = after.strip_prefix(' ').and_then(|after| after.chars().next()) else { continue };
        if next.is_lowercase() {
            continue;
        }
        let word = line[..at].rsplit([' ', '(', '"', '“', '[']).next().unwrap_or_default().to_lowercase();
        // `e.g.`, and the letter of a name, `J. Doe`.
        let is_short = ABBREVIATIONS.contains(&word.as_str())
            || word.chars().count() == 1 && word.chars().all(char::is_alphabetic) && next.is_uppercase();
        if c != '.' || !is_short {
            ends.push(at + 1 + closing);
        }
    }
    ends
}

#[cfg(test)]
mod tests {
    use super::*;

    fn passage(paragraph: &str) -> Passage {
        let mut passage = Passage::default();
        passage.push(paragraph, Form::Prose);
        passage
    }

    fn bindings(paragraph: &str) -> Vec<Binding> {
        passage(paragraph).sentences().into_iter().map(|(binding, _)| binding).collect()
    }

    /// spec 004 FR25: a text that has marks counts by its sentences: each has its place, what is no prose is one part, and one that only announces rules is
    /// said with each of them.
    #[test]
    fn a_passage_has_parts() {
        let mut own = Passage::default();
        own.push("It is so (see 4. or e.g. 5).  The lid shall be blue. What of it? ", Form::Prose);
        own.push("Lid ::= INTEGER -- it must be. It is.", Form::Notation);
        own.push("The key shall be so:", Form::Prose);
        own.push("a) it must be new;", Form::Prose);
        own.push("b) red.", Form::Prose);
        let parts: Vec<&str> = own.parts().into_iter().map(|(_, part)| part).collect();
        let expected = [
            "It is so (see 4. or e.g. 5).",
            "The lid shall be blue.",
            "What of it?",
            "Lid ::= INTEGER -- it must be. It is.",
            "The key shall be so:",
            "a) it must be new;",
            "b) red.",
        ];
        assert_eq!(parts, expected);
        let rules: Vec<Vec<usize>> = own.places_of_rules().into_iter().map(|(_, rules)| rules).collect();
        assert_eq!(rules, [vec![], vec![1], vec![], vec![2], vec![], vec![3], vec![4], vec![3]]);
        assert_eq!(own.rules().len(), 4);
        // One that announces nothing but rules is none of them, and stands with each.
        let mut own = Passage::default();
        for line in ["The key shall be so:", "a) it must be new;", "b) it must be red."] {
            own.push(line, Form::Prose);
        }
        let rules: Vec<Vec<usize>> = own.places_of_rules().into_iter().map(|(_, rules)| rules).collect();
        assert_eq!((rules, own.rules().len()), (vec![vec![1, 2], vec![1], vec![2]], 2));
    }

    /// spec 004 FR25: a rule begins in its own sentence, and not in the space behind the one before it: by that place the sentence is found that it is.
    #[test]
    fn a_rule_begins_in_its_sentence() {
        let mut own = Passage::default();
        own.push("It is so. The lid shall be blue.  It must be new. What of it?", Form::Prose);
        let parts = own.places_of_parts();
        let begins_in = |place: Range<usize>| parts.iter().position(|(_, part)| part.contains(&place.start));
        let of_rules = own.places_of_rules().into_iter().map(|(place, rules)| (begins_in(place), rules));
        let expected = [(0, vec![]), (1, vec![1]), (2, vec![2]), (3, vec![])];
        assert_eq!(of_rules.collect::<Vec<_>>(), expected.map(|(part, rules)| (Some(part), rules)));
    }

    /// spec 004 FR25: which sentences say what must, should or may be.
    #[test]
    fn sentences_that_bind() {
        use Binding::{May, Must, Should};
        for (sentence, expected) in [
            ("The label MUST be empty.", vec![Must]),
            ("The salt shall have 16 bytes.", vec![Must]),
            ("Salt values are REQUIRED.", vec![Must]),
            ("A seed is always required.", vec![Must]),
            ("The seed is not allowed to repeat, and must not be sent.", vec![Must]),
            ("Two keys may not be\n   permitted; it is forbidden.", vec![Must]),
            ("The bytes required to hold the modulus follow.", vec![]),
            ("Senders SHOULD pad.", vec![Should]),
            ("A longer key is not recommended.", vec![Should]),
            ("We recommend 16 bytes.", vec![Should]),
            ("Clients are strongly encouraged to check it.", vec![Should]),
            ("It is not for this document to recommend one of the recommended curves.", vec![]),
            ("Receivers MAY ignore it, and may do so twice.", vec![May]),
            ("The field is OPTIONAL but MUST be zero.", vec![May, Must]),
            ("The word \"MUST\" is a word.", vec![]),
            (
                "The key words \"MUST\", \"MAY\" and \"SHOULD\" in this document are to be interpreted as in BCP 14, and MUST be.",
                vec![],
            ),
            ("Keys can be of any length.", vec![]),
        ] {
            assert_eq!(bindings(sentence), expected, "{sentence}");
        }
        // Notations have their own words, and comments that bind; in code only capitals do.
        let of = |paragraph: &str, form: Form| {
            let mut passage = Passage::default();
            passage.push(paragraph, form);
            passage.sentences().into_iter().map(|(binding, _)| binding).collect::<Vec<_>>()
        };
        let comment = "parameters ANY DEFINED BY algorithm OPTIONAL -- must be NULL";
        assert_eq!((of(comment, Form::Notation), of(comment, Form::Code)), (vec![Must], vec![]));
        assert_eq!(of("PARAMS TYPE NULL ARE required", Form::Notation), []);
        assert_eq!(of("nonce | MUST be 12 bytes", Form::Code), [Must]);
        // A text can say that only capitals bind.
        let mut capitals = Passage::of_capitals();
        capitals.push("Keys must be secret, and MUST be long. Nonces should be new.", Form::Prose);
        assert_eq!(capitals.sentences(), [(Must, "Keys must be secret, and MUST be long.")]);
        // One that does not say what capitals mean has words of ASN.1 in them.
        let of = |paragraph: &str, form: Form| {
            let mut passage = Passage::without_convention();
            passage.push(paragraph, form);
            passage.sentences().into_iter().map(|(binding, _)| binding).collect::<Vec<_>>()
        };
        assert_eq!(of("With OPTIONAL behind it a value shall be new.", Form::Prose), [Must]);
        assert_eq!(of("With OPTIONAL behind it nobody has to give a value.", Form::Prose), []);
        assert_eq!(
            of("top OBJECT-CLASS ::= { MUST CONTAIN {objectClass} } -- it must be so", Form::Notation),
            [Must]
        );
        assert_eq!(of("It MUST be non-critical.", Form::Prose), [Must]);
    }

    /// spec 004 FR25: a sentence ends at its full stop, and not at that of an abbreviation, a number or a section.
    #[test]
    fn sentences_end() {
        let text = "See e.g. Section 5.1.7. A key MUST have 2.5 parts (cf. J. Doe et al. and Sec. 3). It is\n   short.";
        let passage = passage(text);
        let found = passage.sentences();
        assert_eq!(found, [(Binding::Must, "A key MUST have 2.5 parts (cf. J. Doe et al. and Sec. 3).")]);
        assert_eq!(passage.text().lines().count(), 1);
    }

    /// spec 004 FR25: what is quoted of a sentence accounts for the words that bind in it, and for no others.
    #[test]
    fn quotations_account_for_sentences() {
        let text = "The nonce MUST be 12 octets long, and it MUST NOT be used again. The tag MUST be checked. A tag MUST be \
            checked in constant time.";
        let passage = passage(text);
        let left = |comment: &str| {
            passage
                .not_quoted(&quotations(comment, None))
                .into_iter()
                .map(|(_, sentence)| sentence)
                .collect::<Vec<_>>()
        };
        let [first, second, third] = [
            "The nonce MUST be 12 octets long, and it MUST NOT be used again.",
            "The tag MUST be checked.",
            "A tag MUST be checked in constant time.",
        ];
        assert_eq!(left("nothing"), [first, second, third]);
        // One of the two words of the first is quoted only.
        assert_eq!(left("\"The nonce MUST be 12 octets long\""), [first, second, third]);
        assert_eq!(
            left("“The nonce must be 12 octets\n   long, and it must not be used again”"),
            [second, third]
        );
        assert_eq!(left("\"The nonce MUST be 12 … it MUST NOT be used again\""), [second, third]);
        // Few words that stand in two places say nothing, and so do three words.
        assert_eq!(left("\"tag MUST be checked\", \"the nonce MUST\""), [first, second, third]);
        assert_eq!(left("\"The tag MUST be checked\""), [first, third]);
        // Marks inside of marks.
        assert_eq!(left("\"a \"tag\" is x\", \"A tag MUST be checked in constant time\""), [first, second]);
        assert_eq!(left("The tag MUST be checked."), [first, second, third]);
    }

    /// spec 003 FR8: a sentence is said when each of its words and signs is quoted, or in a part of the text that is accounted for. Only the
    /// sign at its end may be missing.
    #[test]
    fn quotations_have_every_sign() {
        let text = "If the length >= 4, then x = (a << 2) + 1. The tag is empty. The key is long, and secret. The key is long.";
        let passage = passage(text);
        let left = |comment: &str, said: &[Range<usize>]| -> Vec<String> {
            let quoted = quotations(comment, None);
            let quoted: Vec<&Quotation> = quoted.iter().collect();
            passage.not_said(&quoted, said).into_iter().map(str::to_string).collect()
        };
        let [first, second, third, fourth] = [
            "If the length >= 4, then x = (a << 2) + 1.",
            "The tag is empty.",
            "The key is long, and secret.",
            "The key is long.",
        ];
        assert_eq!(left("nothing", &[]), [first, second, third, fourth]);
        assert_eq!(left("\"If the length >= 4, then x = (a << 2) + 1\"", &[]), [second, third, fourth]);
        // Another sign, another word, a word in capitals, and no comma.
        for wrong in [
            "If the length > 4, then x = (a << 2) + 1.",
            "If the length >= 4, then x = (a >> 2) + 1.",
            "If the length >= 4, then x = a << 2 + 1.",
            "If the length >= 5, then x = (a << 2) + 1.",
            "If the Length >= 4, then x = (a << 2) + 1.",
            "If the length >= 4 then x = (a << 2) + 1.",
        ] {
            assert_eq!(left(&format!("\"{wrong}\""), &[]).len(), 4, "{wrong}");
        }
        // Each sentence of a quotation counts, also where the text does not have all of them in a row.
        assert_eq!(
            left("\"The tag is empty. If the length >= 4, then x = (a << 2) + 1.\"", &[]),
            [third, fourth]
        );
        assert_eq!(left("\"The tag is … then x = (a << 2) + 1\"", &[]), [first, second, third, fourth]);
        // Four words that stand in two places are from neither.
        assert_eq!(left("\"The key is long\"", &[]), [first, second, third, fourth]);
        assert_eq!(left("\"The key is long, and secret\"", &[]), [first, second, fourth]);
        // A part that is accounted for in another way.
        let place = text.find("The tag").unwrap();
        let part = place..place + "The tag is empty.".len();
        assert_eq!(left("nothing", std::slice::from_ref(&part)), [first, third, fourth]);
        let most = part.start..part.end - 3;
        assert_eq!(left("nothing", std::slice::from_ref(&most)), [first, second, third, fourth]);
        let is_quoted = |comment: &str| {
            passage.is_said(&quotations(comment, None).iter().collect::<Vec<_>>(), &[], &part)
        };
        assert!(is_quoted("\"The tag is empty\"") && !is_quoted("\"The tag is\""));
        assert!(
            passage.is_said(&[], std::slice::from_ref(&part), &part) && !passage.is_said(&[], &[], &part)
        );
    }

    /// spec 003 FR8: a quotation is from the place that is named right behind it, or behind the last one of a row, and one that names none can
    /// be from everywhere.
    #[test]
    fn quotations_have_their_places() {
        let is_from = |comment: &str, words: &str, places: &[(&str, &str)]| {
            let all = quotations(comment, Some("rfc1951"));
            let mut own = all.iter().filter(|one| one.exact.iter().any(|exact| exact.trim() == words));
            let own = own.next().unwrap_or_else(|| panic!("nothing quotes `{words}`"));
            places.iter().map(|(text, section)| own.is_from(text, section)).collect::<Vec<_>>()
        };
        let places = [("rfc1951", "2"), ("rfc1951", "2.1"), ("rfc1950", "2.1"), ("rfc1951", "3")];
        let comment = "\"The first of four words\", \"the \"second\" of four words\" and \"the third of four words\" (§2.1). \"The \
                       fourth of four words\" is alone, \"the fifth of four words\"\n(RFC 1950 §2.1), \"the sixth of four words\" (a \
                       remark), “the last of four words” (§2 and §3)";
        for (words, expected) in [
            ("The first of four words", [false, true, false, false]),
            ("the \" second \" of four words", [false, true, false, false]),
            ("the third of four words", [false, true, false, false]),
            ("The fourth of four words", [true; 4]),
            ("the fifth of four words", [false, false, true, false]),
            ("the sixth of four words", [true; 4]),
            // Without a text it is the one named last.
            ("the last of four words", [false; 4]),
        ] {
            assert_eq!(is_from(comment, words, &places), expected, "{words}");
        }
        let shown: Vec<String> = placed(comment, None).into_iter().map(|own| own.quotation).collect();
        assert_eq!(shown[..2], ["the fifth of four words", "the last of four words"]);
        assert_eq!(placed(comment, Some("rfc1951")).len(), 5);
        let comment = "\"The last of four words\" (§2 and §3), \"all of these four words\" (RFC 1951)";
        assert_eq!(is_from(comment, "The last of four words", &places), [true, false, false, true]);
        assert_eq!(is_from(comment, "all of these four words", &places), [true, true, false, true]);
    }

    /// spec 003 FR8: a text has a quotation whose words and signs it has in this order, but for what is left out or in brackets.
    #[test]
    fn texts_have_quotations() {
        let passage = passage(
            "A length >= 4: * is allowed; * asks for (more) than CMODE[0], ..., CMODE[3]. As long as it is there.",
        );
        for is_there in [
            "A length >= 4: is allowed",
            "[a] length >= 4: is allowed",
            "length … asks for (more)",
            "than CMODE[0], ..., CMODE[3]",
            "[a]s long as it is",
            "A length […] is allowed; asks [for something] than CMODE",
            "A length […] than CMODE[0], ..., CMODE[3]",
        ] {
            assert!(passage.has(is_there), "{is_there}");
        }
        for is_not in [
            "a length >= 4",
            "A length > 4",
            "A length >= 4 is",
            "as long as it is",
            "[A] width >= 4",
            "A … width",
            // In another order, too short, or nothing at all.
            "as it is there … A length >= 4",
            "than CMODE [and] is allowed for",
            "A length […] of",
            "A length",
            "… than …",
            "[anything at all]",
            "…",
        ] {
            assert!(!passage.has(is_not), "{is_not}");
        }
    }

    /// spec 003 FR8: the words and signs of a text. The star of an item is none, and one between two words is.
    #[test]
    fn signs_are_tokens() {
        let shown = |text: &str| {
            tokens(text).iter().map(|token| text[token.place.clone()].to_string()).collect::<Vec<_>>()
        };
        assert_eq!(shown("a_1 >= 2*b."), ["a", "_", "1", ">", "=", "2", "*", "b", "."]);
        assert_eq!(shown("* two: * three"), ["two", ":", "three"]);
        let says =
            |text: &str| tokens(text).iter().map(|token| token.says_something(text)).collect::<Vec<_>>();
        assert_eq!(says("a - b, c-d"), [true, true, true, false, true, false, true]);
    }
}
