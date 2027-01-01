//! The round trip of the web standards (spec 010 FR3, spec 020 FR1): the steps of a text printed from its transcription, with its dictionary.
//!
//! What is printed is compared with the text as its page has it, word for word and link for link, with a mark for what is no word there: `↪` in
//! front of a case, `•` in front of a point, `|` between the cells of a table. The reader reads steps in one form (`whatwg.rs`, `cases.rs`): “If
//! _x_ is null, then run these steps:” is “If _x_ is null:” for it, and the case “↪ null” is that too. Here each line has the words that were
//! published, and the reader's form only says which of them it knows. So the dictionary has “If $a, then run these steps:”, and no word
//! gets lost on the way to the reader either: every word of a paragraph belongs to one of the lines that are made of it.
//!
//! Which wording each part of a sentence has is found from the text each time, as the choices of ECMA-262's lines are when they are drafted. What
//! the check says is that the committed notation, printed with the wordings of the committed dictionary, gives the published words.

use std::sync::Arc;

use super::*;
use notation::prose::{Paragraph, Token};

use crate::dictionary::{Dictionary, Said, Wording, print as printed};
use crate::trace;
use crate::wording::Sayer;

/// A sentence of a list of steps with the line that stands for it.
struct Sentence<'a> {
    place: String,
    /// The label that other steps jump to, when the step has one and this is its first sentence.
    label: Option<&'a str>,
    /// None for one that is left out.
    line: Option<&'a Term>,
    /// All that it says, and the part of it that is read: “Rethrow any exceptions.” is only a `?` in the sentence before it.
    says: Text,
    read: Text,
}

/// The sentences of some steps with their lines, in the order of the text.
fn items<'a>(lines: &'a [Line], steps: &'a [Step], place: &str, out: &mut Vec<Sentence<'a>>) {
    let one = |place: &str, line: Option<&'a Term>, text: &Text| Sentence {
        place: place.to_string(),
        label: None,
        line,
        says: text.clone(),
        read: text.clone(),
    };
    for (i, step) in steps.iter().enumerate() {
        let place = format!("{place}{}", i + 1);
        let under = format!("{place}.");
        let first = out.len();
        let line = lines.get(i).filter(|line| !line.step.is(UNTRANSCRIBED));
        let said = sentences(&step.text);
        // What only tells something behind a line with steps under it is the first of those.
        let notes = line.map_or(0, |line| {
            line.body.iter().take_while(|line| line.step.is("note") && !says_nothing(&line.step)).count()
        });
        match line {
            None => {
                out.push(one(&place, None, &step.text));
                items(&[], &step.body, &under, out);
            }
            Some(line) if line.step.is(SEVERAL) => {
                let mut own = line.body.iter();
                for sentence in &said {
                    if out.len() > first && passes_on_what_is_thrown(sentence) {
                        let before = &mut out.last_mut().expect("just seen").says;
                        *before = Text::of(&[&*before, &" ", sentence]);
                    } else {
                        out.push(one(&place, own.next().map(|line| &line.step), sentence));
                    }
                }
                items(line.body.last().map_or(&[], |last| &last.body), &step.body, &under, out);
            }
            Some(line) if notes > 0 && opens(&line.step) && said.len() == notes + 1 => {
                let own = std::iter::once(line).chain(&line.body[..notes]);
                out.extend(own.zip(&said).map(|(line, sentence)| one(&place, Some(&line.step), sentence)));
                items(&line.body[notes..], &step.body, &under, out);
            }
            Some(line) => {
                out.push(one(&place, Some(&line.step), &step.text));
                items(&line.body, &step.body, &under, out);
            }
        }
        if let Some(item) = out.get_mut(first) {
            item.label = step.label.as_deref();
        }
    }
}

/// The lines that stand for no sentence: the text does not have what they do.
fn left_over<'a>(lines: &'a [Line], items: &[Sentence]) -> Vec<&'a Term> {
    fn go<'a>(lines: &'a [Line], out: &mut Vec<&'a Term>) {
        for line in lines {
            if !line.step.is(SEVERAL) && !line.step.is(UNTRANSCRIBED) {
                out.push(&line.step);
            }
            go(&line.body, out);
        }
    }
    let mut all = Vec::new();
    go(lines, &mut all);
    let is_said =
        |step: &&Term| items.iter().any(|item| item.line.is_some_and(|line| std::ptr::eq(line, *step)));
    all.retain(|step| !is_said(step));
    all
}

/// Where some words of a line are: a paragraph as it was published, and the part of it that the line has.
#[derive(Clone)]
struct Own {
    of: Arc<Paragraph>,
    from: usize,
    to: usize,
}

/// A paragraph with what is known of the lines that are made of it: each with the place where it starts there, or from where to where it goes.
type Shared = (Arc<Paragraph>, Vec<(usize, usize)>);

/// Which words each of some lines has, by the paragraphs that they are in. A paragraph is of the first line that is made of it: “Switch on _x_:”
/// is in each of its cases too, and each has its own words. A line that only has paragraphs of others is one of several that a paragraph was made
/// into, and they share it out: each goes on up to where the next one starts. So every word of a paragraph is in a line. A line has none when its
/// words are in no paragraph.
fn shares(items: &[Sentence]) -> Vec<Vec<Own>> {
    let mut lines: Vec<Shared> = Vec::new();
    for (i, item) in items.iter().enumerate() {
        for run in item.says.runs() {
            let at = lines.iter().position(|(paragraph, _)| Arc::ptr_eq(paragraph, &run.of));
            let at = at.unwrap_or_else(|| {
                lines.push((run.of.clone(), Vec::new()));
                lines.len() - 1
            });
            match lines[at].1.iter_mut().find(|(line, _)| *line == i) {
                Some((_, start)) => *start = run.at.min(*start),
                None => lines[at].1.push((i, run.at)),
            }
        }
    }
    // The paragraphs of each line, in the order in which it has them.
    let made_of = |i: usize| {
        let mut of: Vec<usize> = Vec::new();
        for run in items[i].says.runs() {
            let at =
                lines.iter().position(|(paragraph, _)| Arc::ptr_eq(paragraph, &run.of)).expect("just added");
            if !of.contains(&at) {
                of.push(at);
            }
        }
        of
    };
    let of: Vec<Vec<usize>> = (0..items.len())
        .map(|i| {
            let all = made_of(i);
            let own: Vec<usize> =
                all.iter().copied().filter(|at| lines[*at].1.iter().all(|(line, _)| *line >= i)).collect();
            match own.is_empty() {
                true => all.into_iter().min_by_key(|at| lines[*at].1.len()).into_iter().collect(),
                false => own,
            }
        })
        .collect();
    let part = |i: usize, at: usize| {
        let (paragraph, all) = &lines[at];
        let mut starts: Vec<usize> = all
            .iter()
            .filter(|(line, _)| *line != i && of[*line].contains(&at))
            .map(|(_, start)| *start)
            .collect();
        starts.sort_unstable();
        let start = all.iter().find(|(line, _)| *line == i).expect("it is one of them").1;
        let is_first = starts.iter().all(|other| *other > start);
        let to = starts.into_iter().find(|other| *other > start).unwrap_or(paragraph.text.len());
        Own { of: paragraph.clone(), from: if is_first { 0 } else { start }, to }
    };
    (0..items.len()).map(|i| of[i].iter().map(|at| part(i, *at)).collect()).collect()
}

/// The words of the paragraphs that are in none of the lines, each with its paragraph.
fn lost(shares: &[Vec<Own>]) -> Vec<(String, String)> {
    let mut parts: Vec<Shared> = Vec::new();
    for Own { of, from, to } in shares.iter().flatten() {
        match parts.iter_mut().find(|(paragraph, _)| Arc::ptr_eq(paragraph, of)) {
            Some((_, parts)) => parts.push((*from, *to)),
            None => parts.push((of.clone(), vec![(*from, *to)])),
        }
    }
    let mut out = Vec::new();
    for (paragraph, mut parts) in parts {
        parts.sort_unstable();
        parts.push((paragraph.text.len(), paragraph.text.len()));
        let mut at = 0;
        for (from, to) in parts {
            let between = paragraph.text.get(at..from).unwrap_or_default().trim();
            if !between.is_empty() {
                out.push((paragraph.text.to_string(), between.to_string()));
            }
            at = at.max(to);
        }
    }
    out
}

/// The words that a line has.
struct Words {
    text: Text,
    /// The parts that they are put together from, each with the place where it starts in the text.
    parts: Vec<(Own, usize)>,
}

impl Words {
    fn of(own: &[Own]) -> Words {
        let mut out = Words { text: Text::default(), parts: Vec::new() };
        for Own { of, from, to } in own {
            let words = &of.text[*from..*to];
            let start = from + words.len() - words.trim_start().len();
            let end = start + words.trim().len();
            if start == end {
                continue;
            }
            if !out.text.is_empty() {
                out.text.push(&" ".into());
            }
            out.parts.push((Own { of: of.clone(), from: start, to: end }, out.text.len()));
            out.text.push(&of.text.slice(start, end));
        }
        out
    }

    /// Which of the words each token of a text is: the token at the place that it comes from.
    fn origin(&self, text: &Text) -> Vec<Option<usize>> {
        let known = self.text.places();
        let place = |at: usize| {
            let run = text.runs().iter().find(|run| run.start <= at && at < run.end)?;
            let place = run.at + at - run.start;
            let is_in = |own: &Own| Arc::ptr_eq(&own.of, &run.of) && own.from <= place && place < own.to;
            let (own, start) = self.parts.iter().find(|(own, _)| is_in(own))?;
            known.binary_search(&(start + place - own.from)).ok()
        };
        text.places().into_iter().map(place).collect()
    }
}

/// How the words about something that a struct or an object has say what it holds.
fn told_of_a_field(language: Language, words: &Words, kind: &Term) -> Result<Said> {
    let tokens = words.text.tokens();
    trace::with_parts(|| {
        let found = read::every(language, "holds", &words.text)?;
        let least = found.first().map(|(_, cost)| *cost);
        let [(term, cost)] = found.iter().filter(|(_, cost)| Some(*cost) == least).collect::<Vec<_>>()[..]
        else {
            bail!("it has no one reading")
        };
        ensure!(term == kind, "the transcription has something else: {}", print::ty(kind));
        let origin = words.origin(&words.text);
        let sayer = Sayer { tokens: &tokens, origin: &origin, vocabulary: language.vocabulary };
        sayer.sentence("holds", term, *cost)
    })
}

/// What a line says, and how the words that it has say it.
fn told(language: Language, item: &Sentence, words: &Words, line: &Term) -> Result<Said> {
    let tokens = words.text.tokens();
    let of = |text: &Text, before: &dyn Fn(Term) -> Term| -> Result<Option<Said>> {
        trace::with_parts(|| {
            let found = chosen(language, text)?;
            let [(term, cost)] = found.as_slice() else { return Ok(None) };
            let said = before(term.clone());
            // A call that has no `?` of its own says that what it throws goes on when the next sentence does.
            let said = if said != *line && passes_on(&said) == *line { passes_on(&said) } else { said };
            ensure!(said == *line, "the transcription has something else: {}", print::step(line));
            // “Let _positionStart_ be _position_.” takes a copy of this one thing: the wording has the names, and says nothing of the same words with others.
            if language.book.is_by_name("line", &tokens) {
                return Ok(Some(Said::Words(Wording::of_words("line", said, &tokens), BTreeMap::new())));
            }
            let origin = words.origin(text);
            let sayer = Sayer { tokens: &tokens, origin: &origin, vocabulary: language.vocabulary };
            Ok(Some(sayer.sentence("line", &said, *cost)?))
        })
    };
    let same = |term: Term| term;
    let said = match notation::cases::left(&item.read) {
        // A sentence that somebody has read as a whole.
        Some(_) if readings_of(language, &item.read).is_ok_and(|read| !read.is_empty()) => {
            of(&item.read, &same)?
        }
        // “Switch on _x_:” has no meaning of its own beside its cases.
        Some(None) => {
            ensure!(line.is("parts"), "the transcription has something else: {}", print::step(line));
            Some(Said::Words(Wording::of_words("line", line.clone(), &tokens), BTreeMap::new()))
        }
        Some(Some(left)) => match of(&left, &goes_on)? {
            Some(said) => Some(said),
            None => named_again(language, &left).map(|again| of(&again, &goes_on)).transpose()?.flatten(),
        },
        None => match of(&item.read, &same)? {
            Some(said) => Some(said),
            None => named_again(language, &item.read).map(|again| of(&again, &same)).transpose()?.flatten(),
        },
    };
    said.context("it has no one reading")
}

/// Whether some words are the published ones, with their links. Where the first one has a space in front is said by what it stands in.
fn are_the_same(printed: &[Token], published: &[Token]) -> bool {
    let is_same = |(i, (a, b)): (usize, (&Token, &Token))| {
        a.kind == b.kind && a.link == b.link && (i == 0 || a.space == b.space)
    };
    printed.len() == published.len() && printed.iter().zip(published).enumerate().all(is_same)
}

/// What the round trip of some steps found.
#[derive(Default)]
pub struct Back {
    pub dictionary: Dictionary,
    /// The sentences that are printed back, and those that are left out.
    pub same: usize,
    pub left_out: usize,
    /// Those that are not, each with its place, its words and why.
    pub wrong: Vec<(String, String, String)>,
    /// The sentences that are printed back.
    pub sentences: Vec<Same>,
}

/// A sentence that is printed back.
#[derive(Debug)]
pub struct Same {
    /// The algorithm, and the place of its step there.
    pub of: String,
    pub place: String,
    pub words: String,
    /// The line that stands for it, and the wordings that it is printed with.
    pub line: String,
    pub dictionary: Dictionary,
}

impl Back {
    /// Print a line of the transcription, and compare it with the words that it stands for.
    fn line(
        &mut self,
        language: Language,
        (item, name): (&Sentence, &str),
        words: &Words,
        line: &Term,
    ) -> Result<()> {
        ensure!(!words.parts.is_empty(), "its words are in no paragraph");
        let same = |dictionary: Dictionary| Same {
            of: name.to_string(),
            place: item.place.clone(),
            words: words.text.to_string(),
            line: crate::print::step(line),
            dictionary,
        };
        let said = match line {
            // The words are the note. A line of the text can end without the full stop that every line is read with.
            Term::Node("note", said) if said[0].text() == &*item.read => {
                let is_it =
                    item.read.strip_prefix(&*words.text).is_some_and(|rest| ["", "."].contains(&rest));
                ensure!(is_it, "the text has other words: {}", words.text);
                let mut dictionary = Dictionary::default();
                dictionary.note(&words.text);
                self.dictionary.extend(dictionary.clone());
                self.sentences.push(same(dictionary));
                return Ok(());
            }
            _ => told(language, item, words, line)?,
        };
        let mut dictionary = Dictionary::default();
        let mut open = vec![&said];
        while let Some(one) = open.pop() {
            if let Said::Words(wording, inner) = one {
                dictionary.add(wording)?;
                open.extend(inner.values());
            }
        }
        let printed = printed(&dictionary, &said, line)?;
        ensure!(
            are_the_same(&printed, &words.text.tokens()),
            "it is printed as “{}”",
            crate::dictionary::show_words(&printed)
        );
        self.dictionary.extend(dictionary.clone());
        self.sentences.push(same(dictionary));
        Ok(())
    }

    /// The steps of an algorithm with the lines that stand for them.
    fn steps(&mut self, language: Language, lines: &[Line], steps: &[Step], name: &str) {
        let mut all = Vec::new();
        items(lines, steps, "", &mut all);
        for more in left_over(lines, &all) {
            self.wrong.push((
                name.to_string(),
                crate::print::step(more),
                "the text has no such step".to_string(),
            ));
        }
        let shares = shares(&all);
        for (paragraph, words) in lost(&shares) {
            self.wrong.push((name.to_string(), paragraph, format!("no line has the words “{words}”")));
        }
        for (item, own) in all.iter().zip(&shares) {
            let words = Words::of(own);
            let Some(line) = item.line else {
                self.left_out += 1;
                continue;
            };
            // Cases that nothing introduces.
            if own.is_empty() && line.is("parts") && &*item.says == notation::cases::GOES_ON {
                continue;
            }
            match self.line(language, (item, name), &words, line) {
                Ok(()) => self.same += 1,
                Err(why) => {
                    let words = if own.is_empty() { &item.says } else { &words.text };
                    self.wrong.push((
                        format!("{name} {}", item.place),
                        words.to_string(),
                        format!("{why:#}"),
                    ));
                }
            }
        }
    }
}

/// The round trip of a text's lists of steps.
pub fn back(web: &Web, words: &Vocabulary) -> Result<Back> {
    let sections = web.sections()?;
    let entries: Vec<&Entry> = sections.iter().flat_map(|section| &section.entries).collect();
    // Beside each other, some of them in each thread: most are read in a hundredth of a second, and the longest in one.
    let parts: Vec<&[&Entry]> = entries.chunks(OF_A_PART).collect();
    let of_part = |part: &&[&Entry]| -> Result<Back> {
        let mut out = Back::default();
        part.iter().try_for_each(|entry| out.entry(web, words, entry))?;
        Ok(out)
    };
    let mut out = Back::default();
    for part in in_parallel(&parts, of_part) {
        let Back { dictionary, same, left_out, wrong, sentences } = part?;
        out.dictionary.extend(dictionary);
        out.same += same;
        out.left_out += left_out;
        out.wrong.extend(wrong);
        out.sentences.extend(sentences);
    }
    Ok(out)
}

/// How many entries one thread prints back before it takes others.
const OF_A_PART: usize = 8;

impl Back {
    /// The steps of an entry, if they are those of a list.
    pub fn entry(&mut self, web: &Web, words: &Vocabulary, entry: &Entry) -> Result<()> {
        if let Some((.., kind)) = fields::member_of(entry) {
            return match entry.source {
                Source::Clause => self.field(web, words, entry, kind),
                _ => Ok(()),
            };
        }
        let [Item::Algorithm(header, lines)] = entry.clause.items.as_slice() else { return Ok(()) };
        if entry.source != Source::Clause {
            return Ok(());
        }
        let page = web.standard()?;
        let mut own = own_of(header);
        let algorithm = algorithm_of(page, &entry.clause.id, &entry.words)?;
        let steps = match rest_of(&algorithm.intro, &entry.words) {
            // The only step, in the same paragraph.
            Some(rest) if !rest.is_empty() => {
                if let Some(own) = &mut own {
                    own.it = said::it(header, &entry.words);
                }
                vec![only_step(&said::as_a_step(&rest, &entry.words), &algorithm.steps)]
            }
            _ => algorithm.steps,
        };
        let language = web.language(words).of(own.as_ref());
        match lines.as_slice() {
            // “To append _node_ to _parent_: pre-insert _node_ into _parent_ before null.” What the one gives, the other does.
            [Line { step: Term::Node("return", value), label, body }]
                if is_done(language, &steps, value)? =>
            {
                let does = [Line {
                    step: Term::node("perform", value.clone()),
                    label: label.clone(),
                    body: body.clone(),
                }];
                self.steps(language, &does, &steps, &entry.clause.id);
            }
            lines => self.steps(language, lines, &steps, &entry.clause.id),
        }
        Ok(())
    }

    /// What an entry says that something has.
    fn field(&mut self, web: &Web, words: &Vocabulary, entry: &Entry, kind: &Term) -> Result<()> {
        let id = &entry.clause.id;
        let held = fields::of_definition(web.standard()?, words, &web.name, id);
        let held =
            held.with_context(|| format!("no sentence says that something has what `{id}` defines"))?;
        let language = web.language(words);
        let own: Vec<Own> = held
            .rest
            .runs()
            .iter()
            .map(|run| Own { of: run.of.clone(), from: run.at, to: run.at + run.end - run.start })
            .collect();
        let said = Words::of(&own);
        let made = told_of_a_field(language, &said, kind).and_then(|told| {
            let mut dictionary = Dictionary::default();
            let mut open = vec![&told];
            while let Some(one) = open.pop() {
                if let Said::Words(wording, inner) = one {
                    dictionary.add(wording)?;
                    open.extend(inner.values());
                }
            }
            let printed = printed(&dictionary, &told, kind)?;
            ensure!(
                are_the_same(&printed, &said.text.tokens()),
                "it is printed as “{}”",
                crate::dictionary::show_words(&printed)
            );
            Ok(dictionary)
        });
        match made {
            Ok(dictionary) => {
                self.same += 1;
                self.dictionary.extend(dictionary.clone());
                self.sentences.push(Same {
                    of: id.clone(),
                    place: "holds".to_string(),
                    words: said.text.to_string(),
                    line: print::ty(kind),
                    dictionary,
                });
            }
            Err(why) => self.wrong.push((id.clone(), said.text.to_string(), format!("{why:#}"))),
        }
        Ok(())
    }

    /// Whether every sentence is printed back.
    pub fn is_whole(&self) -> bool {
        self.left_out == 0 && self.wrong.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dictionary::show_words;

    const BOOK: &str = "[atom]\n@var($x)\n  _$x_\nnull\n  null\n@string($s)\n  *\"$s\"*\n[single]\nRootOf($x)\n  $x's root\n\
        [test]\n$x is $y\n  $x is $y\n$x is $a or $x is $b\n  $x is $a or $b\n[step]\nreturn $x\n  return $x\nreturn ~unused~\n  return\n\
        [line]\nif $c then\n  If $c:\nif $c then $s\n  If $c, then $s.\nelse if $c then\n  Otherwise, if $c:\nelse\n  Otherwise:\n$s\n  $s:Step.\n";

    /// The round trip of the first list of a page, whose steps are read with the phrasebook of this test.
    fn back(page: &str, change: impl Fn(&mut Vec<Line>)) -> Back {
        let page = Standard::parse(page).expect("the page reads");
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let vocabulary = Vocabulary::default();
        let language = Language { book: &book, vocabulary: &vocabulary, standard: "a", own: None };
        let steps = &page.lists()[0].algorithm.steps;
        let mut left = 0;
        let mut lines = read_steps(language, steps, &mut left);
        change(&mut lines);
        let mut back = Back::default();
        back.steps(language, &lines, steps, "a");
        back
    }

    /// The wordings that the round trip needs, each after what it means.
    fn wordings(back: &Back) -> Vec<String> {
        back.dictionary
            .show()
            .lines()
            .filter(|line| !line.starts_with('#') && !line.is_empty())
            .map(str::to_string)
            .collect()
    }

    /// spec 020 FR1, spec 010 FR3: each step is printed from its notation, and what the reader leaves out of a sentence stands in the dictionary.
    #[test]
    fn steps_are_printed_back() {
        let page = "<p>To <dfn id=a>do it</dfn>:<ol><li>If <var>x</var> is <a href=#n>null</a>, then run these steps:<ol><li>Return.</ol>\
            <li>Return <var>x</var>’s root.</ol>";
        let back = back(page, |_| {});
        assert_eq!((back.same, back.left_out, &back.wrong), (3, 0, &vec![]));
        let wordings = wordings(&back);
        for words in ["  If $a, then run these steps:", "  ⟦null⟧(#n)", "  $a's root"] {
            assert!(wordings.contains(&words.to_string()), "{words}: {wordings:?}");
        }
    }

    /// spec 020 FR1, spec 010 FR3: another step than the text's is found, and one that is left out is counted.
    #[test]
    fn another_step_is_not_printed_back() {
        let page = "<p>To <dfn id=a>do it</dfn>:<ol><li>Return <var>x</var>.<li>Return.</ol>";
        let other = back(page, |lines| lines[0].step = lines[1].step.clone());
        assert_eq!((other.same, other.wrong.len()), (1, 1));
        assert!(other.wrong[0].2.contains("something else"), "{}", other.wrong[0].2);
        let left = back(page, |lines| lines[0].step = Term::node(UNTRANSCRIBED, vec![]));
        assert_eq!((left.same, left.left_out, left.wrong.len()), (1, 1, 0));
    }

    /// spec 020 FR1: a case is printed as its page has it, without the subject that it takes from the step in front, which it says.
    #[test]
    fn cases_are_printed_as_they_stand() {
        let page = "<p>To <dfn id=a>do it</dfn>:<ol><li><p>Switch on <var>x</var>:</p><dl class=switch><dt>\"<code>a</code>\"<dt>null\
            <dd>Return.<dt>Otherwise<dd>Return <var>x</var>.</dl></ol>";
        let back = back(page, |_| {});
        assert_eq!(back.wrong, vec![]);
        let wordings = wordings(&back);
        for words in ["  Switch on _x_:", "  ↪ $a ↪ $b {$c is not named}", "  ↪ Otherwise"] {
            assert!(wordings.contains(&words.to_string()), "{words}: {wordings:?}");
        }
    }

    /// spec 020 FR1, spec 006 FR15: a phrase that is about just its names keeps them in its wording, so the same words with other names have the meaning that they have everywhere, and one with a place is refused.
    #[test]
    fn a_phrase_by_name_says_nothing_of_other_names() {
        let page = "<p>To <dfn id=a>do it</dfn>:<ol><li>Return <var>x</var>.<li>Return <var>y</var>.</ol>";
        let page = Standard::parse(page).expect("the page reads");
        let own = "return RootOf(x)\n  Return _x_. {by name}\n";
        let book = Phrasebook::parse(&format!("{BOOK}{own}")).expect("the phrasebook reads");
        let vocabulary = Vocabulary::default();
        let language = Language { book: &book, vocabulary: &vocabulary, standard: "a", own: None };
        let steps = &page.lists()[0].algorithm.steps;
        let mut left = 0;
        let lines = read_steps(language, steps, &mut left);
        let mut back = Back::default();
        back.steps(language, &lines, steps, "a");
        assert_eq!((back.same, &back.wrong), (2, &vec![]));
        let shown = back.dictionary.show();
        assert!(shown.contains("return RootOf(x)\n  Return _x_.\n"), "{shown}");
        assert!(shown.contains("return $a\n  Return $a.\n"), "{shown}");
        let refused =
            Phrasebook::parse("[line]\nreturn $x\n  Return $x. {by name}\n").err().expect("it has a place");
        assert!(format!("{refused:#}").contains("a phrase by name has no places"), "{refused:#}");
    }

    /// spec 020 FR1: “it” is printed as the text has it, and the wording says that it names nothing.
    #[test]
    fn what_a_sentence_does_not_name_is_said() {
        let page = "<p>To <dfn id=a>do it</dfn>:<ol><li>If <var>x</var> is null, then return it.</ol>";
        let back = back(page, |_| {});
        assert_eq!((back.same, &back.wrong), (1, &vec![]));
        assert!(
            wordings(&back)
                .iter()
                .any(|line| line.contains("return it") && line.contains("is not named")
                    || line == "  return it"),
            "{:?}",
            wordings(&back)
        );
    }

    /// spec 020 FR1, spec 010 FR3: every word of a paragraph is in one of the lines that are made of it, and what is in none is found.
    #[test]
    fn a_paragraph_is_shared_out() {
        let paragraph = Text::from("If _x_: return. Then go.").published(vec![1]);
        let one =
            |says: Text| Sentence { place: String::new(), label: None, line: None, read: says.clone(), says };
        let lines = [one(paragraph.slice(0, 7)), one(paragraph.slice(8, 15)), one(paragraph.slice(16, 24))];
        let shares = shares(&lines);
        let words: Vec<String> = shares.iter().map(|own| Words::of(own).text.to_string()).collect();
        assert_eq!(words, ["If _x_:", "return.", "Then go."]);
        assert_eq!(lost(&shares), vec![]);
        assert_eq!(lost(&shares[1..]), [(paragraph.to_string(), "If _x_:".to_string())]);
    }

    /// spec 020 FR1, spec 004 FR25: words of a page that no step and no unit has are found, and a note's are not among them.
    #[test]
    fn words_that_nothing_has_are_found() {
        let page = "<h2 id=s>Words</h2><p>One.<p class=note>Two.<table><caption>Three<tr><th>Four<td>Five</table><ol><li>Return.</ol><figure><figcaption>Six</figcaption></figure>";
        let page = Standard::parse(page).expect("the page reads");
        assert_eq!(page.lost(), vec![]);
        assert!(
            page.others().iter().any(|other| other.text.contains("Three") && other.text.contains("Five"))
        );
        // Words between the items of a list are in none of them.
        let page = "<h2 id=s>Words</h2><ol>Stray words<li>Return.</ol><pre class=idl>interface A {};</pre>";
        let page = Standard::parse(page).expect("the page reads");
        let lost = page.lost();
        assert_eq!(
            lost.iter().map(|lost| (&*lost.heading, &*lost.words)).collect::<Vec<_>>(),
            [("s", "Stray words")]
        );
    }

    #[test]
    fn links_are_compared() {
        let (a, b) = (Text::marked("⟦Return⟧(#a) _x_."), Text::marked("⟦Return⟧(#b) _x_."));
        assert!(are_the_same(&a.tokens(), &a.tokens()) && !are_the_same(&a.tokens(), &b.tokens()));
        assert_eq!(show_words(&a.tokens()), "⟦Return⟧(#a) _x_.");
    }
}
