//! What files have of the texts whose words are not to be there.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::Names;
use serde::{Deserialize, Serialize};

use crate::runs::{RUN, Word, runs, words};
use crate::text::{ids_of, of_page, text_of};

/// A run is found from so many words on, and in quotation marks from the least that is looked for.
const LONG: usize = 8;

/// So many different words of it have to say something.
const SAYING: usize = 3;

/// What stands between the names of the texts and their runs in the file that keeps them.
const END: &str = "end\n";

/// How far a quotation mark can be from the words that it is about.
const NEAR: usize = 700;

/// What a text has: its words, and the ids that its page gives to its parts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Text {
    pub words: Vec<Word>,
    pub ids: Vec<String>,
}

/// What only these texts have: the runs of each that none of the others has, as sorted numbers. And their ids: whoever refers to a part of one does it
/// by such an id, as by the number of a section.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Own {
    texts: BTreeMap<String, Vec<u64>>,
    all: Vec<u64>,
    ids: BTreeSet<String>,
}

/// Words of a text that a file has.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Found {
    pub path: String,
    /// 1-based.
    pub line: usize,
    /// The text that has the most of it, and of several the first.
    pub text: String,
    /// The words, without what is between them.
    pub words: String,
    /// Which of the turns has all of them.
    pub turn: Option<usize>,
}

/// What may be said though a text has it, by its words.
#[derive(Clone, Debug, Default)]
pub struct Passes {
    /// The names of texts.
    names: Vec<Vec<String>>,
    /// What anybody would write. What is found says which of these it is.
    turns: Vec<Vec<String>>,
    /// The names that a file of data whose words may be here gives to the values of something, in small letters: a list of them is that file's.
    values: HashSet<String>,
}

impl Passes {
    pub fn new(names: &[String], turns: &[String]) -> Passes {
        let of = |one: &String| words(one).into_iter().map(|word| word.text).collect();
        Passes {
            names: names.iter().map(of).collect(),
            turns: turns.iter().map(of).collect(),
            values: HashSet::new(),
        }
    }

    /// The same, with such names.
    pub fn with_values(self, values: &[String]) -> Passes {
        Passes { values: values.iter().map(|name| name.to_lowercase()).collect(), ..self }
    }

    /// Whether words are a list of such names, one after the other, as a generated file has them: each one of them, and in the file one at least with
    /// `_` or all in capitals, which no word of a sentence is, or each one with a capital, as the codes of scripts are.
    fn are_values(&self, text: &str, own: &[Word]) -> bool {
        let written = |word: &Word| &text[word.place.clone()];
        let is_a_name = |word: &Word| {
            written(word).contains('_')
                || written(word).chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
        };
        let is_a_code = |word: &Word| written(word).starts_with(|c: char| c.is_ascii_uppercase());
        own.iter().all(|word| self.values.contains(&word.text))
            && (own.iter().any(is_a_name) || own.iter().all(is_a_code))
    }

    fn first(all: &[Vec<String>], own: &[Word]) -> Option<usize> {
        let is_in = |one: &Vec<String>| {
            one.windows(own.len()).any(|part| part.iter().eq(own.iter().map(|word| &word.text)))
        };
        all.iter().position(is_in)
    }
}

/// Do this for each, by as many threads as there are processors, and give the results in their order.
fn at_once<T: Sync, R: Send>(all: &[T], work: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let threads = processors::share().min(all.len().max(1));
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::with_capacity(all.len()));
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(one) = all.get(i) else { return };
                    let result = work(one);
                    done.lock().expect("no thread panicked").push((i, result));
                }
            });
        }
    });
    let mut done = done.into_inner().expect("no thread panicked");
    done.sort_by_key(|(i, _)| *i);
    done.into_iter().map(|(_, result)| result).collect()
}

/// What a file of a text has; nothing when it is no text.
pub fn read(path: &Path, names: Option<&Names>) -> Result<Text> {
    let shown = path.display().to_string();
    let bytes = std::fs::read(path).with_context(|| format!("reading {shown}"))?;
    let ids = ids_of(&shown, &bytes);
    Ok(Text { words: text_of(&shown, bytes, names)?.map(|text| words(&text)).unwrap_or_default(), ids })
}

fn sorted(mut runs: Vec<u64>) -> Vec<u64> {
    runs.sort_unstable();
    runs.dedup();
    runs
}

impl Own {
    /// What these texts have, each with its files, and the others have not, with why a file of the others cannot be read: then what it has
    /// counts as theirs alone. One of the texts itself has to be read, or nothing of it would be found.
    pub fn of(
        texts: &BTreeMap<String, Vec<PathBuf>>,
        others: &[PathBuf],
        read_one: impl Fn(&Path) -> Result<Text> + Sync,
    ) -> Result<(Own, Vec<String>)> {
        let files: Vec<(&String, &PathBuf)> =
            texts.iter().flat_map(|(name, files)| files.iter().map(move |file| (name, file))).collect();
        let read = at_once(&files, |(_, file)| -> Result<(Vec<u64>, Vec<String>)> {
            let text = read_one(file)?;
            Ok((sorted(runs(&text.words)), text.ids))
        });
        let mut found: BTreeMap<String, Vec<u64>> =
            texts.keys().map(|name| (name.clone(), Vec::new())).collect();
        let mut ids = BTreeSet::new();
        for ((name, _), read) in files.iter().zip(read) {
            let (runs, own) = read?;
            found.entry(name.to_string()).or_default().extend(runs);
            ids.extend(own.into_iter().filter(|id| is_an_address(id)));
        }
        if let Some((name, _)) = found.iter().find(|(_, runs)| runs.is_empty()) {
            bail!("no words can be read in {name}");
        }
        let all: HashSet<u64> = found.values().flatten().copied().collect();
        let read = at_once(others, |file| -> Result<Vec<u64>> {
            Ok(sorted(runs(&read_one(file)?.words).into_iter().filter(|run| all.contains(run)).collect()))
        });
        let mut shared: HashSet<u64> = HashSet::new();
        let mut unread = Vec::new();
        for runs in read {
            match runs {
                Ok(runs) => shared.extend(runs),
                Err(why) => unread.push(format!("{why:#}")),
            }
        }
        for runs in found.values_mut() {
            runs.retain(|run| !shared.contains(run));
        }
        Ok((Own::new(found, ids), unread))
    }

    fn new(texts: BTreeMap<String, Vec<u64>>, ids: BTreeSet<String>) -> Own {
        let texts: BTreeMap<String, Vec<u64>> =
            texts.into_iter().map(|(name, runs)| (name, sorted(runs))).collect();
        let all = sorted(texts.values().flatten().copied().collect());
        Own { texts, all, ids }
    }

    /// For a file that keeps them: a line for each text with how many runs it has and its name, one for each id, `#sec-lamps`, a line `end`, and all of these runs.
    pub fn bytes(&self) -> Vec<u8> {
        let lines: String =
            self.texts.iter().map(|(name, runs)| format!("{} {name}\n", runs.len())).collect();
        let ids: String = self.ids.iter().map(|id| format!("#{id}\n")).collect();
        let runs = self.texts.values().flatten().flat_map(|run| run.to_le_bytes());
        format!("{lines}{ids}{END}").into_bytes().into_iter().chain(runs).collect()
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Own> {
        let is_end =
            |at: &usize| bytes[*at..].starts_with(END.as_bytes()) && (*at == 0 || bytes[at - 1] == b'\n');
        let end = (0..bytes.len()).find(is_end).context("no end of the names")?;
        let (names, mut rest) = (std::str::from_utf8(&bytes[..end])?, &bytes[end + END.len()..]);
        let (mut texts, mut ids) = (BTreeMap::new(), BTreeSet::new());
        for line in names.lines() {
            if let Some(id) = line.strip_prefix('#') {
                ids.insert(id.to_string());
                continue;
            }
            let (count, name) = line.split_once(' ').context("a name without a number")?;
            let length = count.parse::<usize>()? * 8;
            ensure!(rest.len() >= length, "{name} is cut short");
            let (own, others) = rest.split_at(length);
            let runs = own.as_chunks().0.iter().map(|run| u64::from_le_bytes(*run));
            texts.insert(name.to_string(), runs.collect());
            rest = others;
        }
        ensure!(rest.is_empty(), "more than its names say");
        Ok(Own::new(texts, ids))
    }

    /// Where these files have words of the texts, by their paths. A run of eight words is found, or of six in quotation marks, if three
    /// of them say something: what is shorter is a name, or what anybody would write.
    pub fn found_in(&self, files: &[(String, String)], passes: &Passes) -> Vec<Found> {
        let mut found = at_once(files, |(path, text)| self.found_in_text(path, text, passes)).concat();
        found.sort();
        found
    }

    fn found_in_text(&self, path: &str, text: &str, passes: &Passes) -> Vec<Found> {
        let mut found = self.found_as_it_is(path, text, passes);
        // Between the words of a page stand the names of its tags, and without these its attributes would go unseen.
        if path.ends_with(".html") {
            let of_page = self.found_as_it_is(path, &of_page(text), passes);
            found.extend(of_page.into_iter().filter(|one| !found.contains(one)).collect::<Vec<_>>());
        }
        found
    }

    /// The words of a file, but for those of an id that one of the texts has, written as it is there: `sec-lamps-of-the-harbour` is an address, and no words, as
    /// `https://example.com/lamps` is none. The same words with spaces between them are words.
    fn words_of(&self, text: &str) -> Vec<Word> {
        let mut all = words(text);
        let mut address = 0..0;
        all.retain(|word| {
            if word.place.start >= address.end {
                let start = text[..word.place.start].rfind(|c| !is_of_an_id(c));
                let start = start.map_or(0, |at| at + text[at..].chars().next().map_or(0, char::len_utf8));
                let rest = &text[word.place.start..];
                let end = word.place.start + rest.find(|c| !is_of_an_id(c)).unwrap_or(rest.len());
                let is_known = self.ids.contains(text[start..end].trim_end_matches('.'));
                address = if is_known { start..end } else { 0..0 };
            }
            !address.contains(&word.place.start)
        });
        all
    }

    fn found_as_it_is(&self, path: &str, text: &str, passes: &Passes) -> Vec<Found> {
        let words = self.words_of(text);
        let is_theirs: Vec<Option<u64>> =
            runs(&words).into_iter().map(|run| self.all.binary_search(&run).is_ok().then_some(run)).collect();
        let mut found = Vec::new();
        let mut from = 0;
        while let Some(start) = (from..is_theirs.len()).find(|i| is_theirs[*i].is_some()) {
            let runs: Vec<u64> = is_theirs[start..].iter().map_while(|run| *run).collect();
            from = start + runs.len();
            let own = &words[start..from + RUN - 1];
            let (first, last) = (own[0].place.start, own[own.len() - 1].place.end);
            let says: BTreeSet<&str> =
                own.iter().filter(|word| word.says_something()).map(|word| word.text.as_str()).collect();
            let is_short = says.len() < SAYING || own.len() < LONG && !is_quoted(text, first, last);
            if is_short || Passes::first(&passes.names, own).is_some() || passes.are_values(text, own) {
                continue;
            }
            let has = |of: &Vec<u64>| runs.iter().filter(|run| of.binary_search(run).is_ok()).count();
            let most = self.texts.iter().map(|(name, of)| (has(of), name));
            let most =
                most.fold((0, ""), |most, (count, name)| if count > most.0 { (count, name) } else { most });
            found.push(Found {
                path: path.to_string(),
                line: 1 + text[..first].matches('\n').count(),
                text: most.1.to_string(),
                words: own.iter().map(|word| word.text.as_str()).collect::<Vec<_>>().join(" "),
                turn: Passes::first(&passes.turns, own),
            });
        }
        found
    }
}

/// What an id can have: `sec-%wrapforvaliditeratorprototype%.return`, `table_lamps`.
fn is_of_an_id(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.' | '%')
}

/// Whether an id says by its look that it is one: several words with hyphens between them. `intro` is a word like others.
fn is_an_address(id: &str) -> bool {
    id.contains('-') && id.chars().all(is_of_an_id)
}

/// What opens a quotation, and what ends one.
const OPENING: [char; 2] = ['"', '“'];
const ENDING: [char; 2] = ['"', '”'];

/// Whether a place is quoted: between two quotation marks of the same paragraph, or so many of its words are that a run is, or in a paragraph
/// that begins with `>`, which is how a page quotes.
fn is_quoted(text: &str, first: usize, last: usize) -> bool {
    let line = text[..first].rfind('\n').map_or(0, |end| end + 1);
    // `-- > `, `/// > `
    if text[line..first].trim_start_matches([' ', '\t', '/', '-', '!', '*', '#']).starts_with('>') {
        return true;
    }
    let mut parts = text[first..last].split(|c| OPENING.contains(&c) || ENDING.contains(&c));
    if !parts.any(|part| words(part).len() >= RUN) {
        return false;
    }
    let near = |at: usize| (at..=text.len()).find(|at| text.is_char_boundary(*at)).unwrap_or(text.len());
    let before = &text[near(first.saturating_sub(NEAR))..first];
    let before = before.rsplit("\n\n").next().unwrap_or_default();
    let after = &text[last..near((last + NEAR).min(text.len()))];
    let after = after.split("\n\n").next().unwrap_or_default();
    before.contains(OPENING) && after.contains(ENDING)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two texts that nobody may quote, and one that anybody may. They are made up here.
    const LAMPS: &str = "Every lamp of the harbour is lit before the third bell rings, and its keeper writes the hour into the green book. \
                         A keeper who sleeps pays seven shells. The bell of the harbour is as heavy as nine goats.";
    const BELLS: &str =
        "The third bell rings when the tide turns, and nobody may touch its rope with a wet hand.";
    const BOATS: &str = "A keeper who sleeps pays seven shells. No boat leaves while the tide turns.";

    fn text(says: &str, ids: &[&str]) -> Text {
        Text { words: words(says), ids: ids.iter().map(|id| id.to_string()).collect() }
    }

    fn own() -> Own {
        let texts = [("lamps 1", "lamps"), ("bells 2", "bells")];
        let texts = texts.map(|(name, file)| (name.to_string(), vec![PathBuf::from(file)])).into();
        let read = |path: &Path| match path.to_str() {
            Some("lamps") => Ok(text(LAMPS, &["sec-every-lamp-of-the-harbour-is-lit", "lamps"])),
            Some("bells") => Ok(text(BELLS, &[])),
            Some("boats") => Ok(text(BOATS, &["sec-the-tide-turns"])),
            other => bail!("no {other:?}"),
        };
        let (own, unread) = Own::of(&texts, &["boats".into(), "gone".into()], read).unwrap();
        assert_eq!(unread, ["no Some(\"gone\")"]);
        own
    }

    fn found(text: &str, passes: &Passes) -> Vec<(usize, String, String, Option<usize>)> {
        let found = own().found_in(&[("a.md".to_string(), text.to_string())], passes);
        found.into_iter().map(|one| (one.line, one.text, one.words, one.turn)).collect()
    }

    /// spec 003 FR14: eight words of such a text are found wherever they stand, whatever is between them, and six in quotation marks.
    #[test]
    fn words_of_a_text_are_found() {
        let none = Passes::default();
        let one = |text: &str| -> (usize, String, String) {
            let all = found(text, &none);
            assert_eq!(all.len(), 1, "{text}: {all:?}");
            let (line, text, words, _) = all.into_iter().next().unwrap();
            (line, text, words)
        };
        let (line, text, words) =
            one("-- One line.\n-- its keeper writes the\n-- _hour_ into the “green” book, or so\n");
        assert_eq!(
            (line, &text[..], &words[..]),
            (2, "lamps 1", "its keeper writes the hour into the green book")
        );
        assert_eq!(one("nobody may touch its rope with a wet hand").1, "bells 2");
        assert_eq!(found("the keeper writes the hour into the", &none), []);
        assert_eq!(
            one("it says “keeper writes the hour into the green” there").2,
            "keeper writes the hour into the green"
        );
        assert_eq!(found("“Keeper”: the keeper writes the hour into the.\n\n“Goat”", &none).len(), 0);
        // A page quotes with `>`, also in a comment.
        for quoted in [
            "> keeper writes the hour into the green",
            "  /// > keeper writes the hour\n  /// > into the green",
        ] {
            assert_eq!(found(quoted, &none).len(), 1, "{quoted}");
        }
        assert_eq!(found("a > b: keeper writes the hour into the green", &none), []);
        // The mark is in the middle of what the text has.
        assert_eq!(found("“The keeper writes the hour” into the green one, and “goats”", &none), []);
        // Two places of one file, each with its line.
        let two = found(
            "the harbour is lit before the third bell rings\n\nIts rope is wet.\nnobody may touch its rope with a wet hand",
            &none,
        );
        assert_eq!(
            two.iter().map(|one| (one.0, &one.1[..])).collect::<Vec<_>>(),
            [(1, "lamps 1"), (4, "bells 2")]
        );
    }

    /// spec 003 FR14: an id that the page of such a text has is an address, by which one refers to it as by the number of a section, wherever it stands. The same words without its
    /// hyphens are words, and so are those of an id that no page has.
    #[test]
    fn an_id_is_an_address() {
        let none = Passes::default();
        assert_eq!(own().ids.len(), 1);
        let id = "sec-every-lamp-of-the-harbour-is-lit";
        for said in [
            format!("`{id}`"),
            format!("n%\"{id}:2:1\" «{id}:2:1»"),
            format!("see lamps 1#{id}/prose-2, and {id}."),
        ] {
            assert_eq!(found(&said, &none), [], "{said}");
        }
        for said in [
            "“every lamp of the harbour is lit”".to_string(),
            "“sec every lamp of the harbour is lit”".to_string(),
            format!("“{id}-before”"),
            format!("“{}”", id.replace('-', " ")),
            format!("{id}: every lamp of the harbour is lit before the third"),
        ] {
            assert_eq!(found(&said, &none).len(), 1, "{said}");
        }
    }

    /// spec 003 FR14: what such a text shares with one that may be quoted counts as that one's, and so does what says nothing.
    #[test]
    fn what_a_text_shares_is_not_its_own() {
        let none = Passes::default();
        assert_eq!(found("“A keeper who sleeps pays seven shells.”", &none), []);
        assert_eq!(found("The bell is as heavy as nine goats and it is as good as a goat", &none), []);
        // `goats` alone says something here.
        assert_eq!(found("“is as heavy as nine”", &none), []);
        assert_eq!(found("the harbour is as heavy as nine goats", &none).len(), 1);
    }

    /// spec 003 FR14: the name of a text passes, and what anybody would write is found with the line of the list that has it.
    #[test]
    fn names_and_turns_pass() {
        let text = "the third bell rings when the tide turns";
        let of = |names: &[&str], turns: &[&str]| {
            let all = |all: &[&str]| all.iter().map(|one| one.to_string()).collect::<Vec<_>>();
            found(text, &Passes::new(&all(names), &all(turns)))
        };
        assert_eq!(of(&["The Third Bell Rings When the Tide Turns, second edition"], &[]), []);
        assert_eq!(
            of(&["The Third Bell Rings"], &["a goat", "The third bell rings, when the tide turns"])[0].3,
            Some(1)
        );
        assert_eq!(of(&[], &["bell rings when the tide turns"])[0].3, None);
    }

    /// spec 003 FR14: a list of the names that a file of data gives to values passes, though a text that may not be here lists them too. The same words as a
    /// sentence, and a list that has one other word, are found.
    #[test]
    fn names_of_values_pass() {
        let listed = "| keeper_of_lamps | green_book | third_bell | tide_turns | wet_hand | seven_shells | nine_goats | harbour";
        let values: Vec<String> = [
            "Keeper_Of_Lamps",
            "Green_Book",
            "Third_Bell",
            "Tide_Turns",
            "Wet_Hand",
            "Seven_Shells",
            "Nine_Goats",
            "Harbour",
        ]
        .map(str::to_string)
        .to_vec();
        let lists = format!("{LAMPS} {}", listed.replace('|', ""));
        let texts = [("lamps 1".to_string(), vec![PathBuf::from("lamps")])].into();
        let read = |path: &Path| match path.to_str() {
            Some("lamps") => Ok(text(&lists, &[])),
            other => bail!("no {other:?}"),
        };
        let (own, _) = Own::of(&texts, &[], read).unwrap();
        let found = |text: &str, passes: &Passes| {
            own.found_in(&[("a.lean".to_string(), text.to_string())], passes).len()
        };
        let passes = Passes::default().with_values(&values);
        assert_eq!((found(listed, &Passes::default()), found(listed, &passes)), (1, 0));
        // One word of the list that the file does not give to a value.
        assert_eq!(found(listed, &Passes::default().with_values(&values[..7])), 1);
        // Without a word with `_` or in capitals it is no list of such names, but a sentence. In capitals it is one.
        let sentence = "Every lamp of the harbour is lit before the third bell rings";
        let plain: Vec<String> = sentence.split(' ').map(str::to_string).collect();
        assert_eq!(found(sentence, &Passes::default().with_values(&plain)), 1);
        let shouted = sentence.replace("Every lamp", "EVERY LAMP");
        assert_eq!(found(&shouted, &Passes::default().with_values(&plain)), 0);
        // Each word with a capital is a list of codes, and one without is not.
        let capital = |word: &str| word[..1].to_uppercase() + &word[1..];
        let codes: Vec<String> = sentence.split(' ').map(capital).collect();
        assert_eq!(found(&codes.join(" "), &Passes::default().with_values(&plain)), 0);
        let without = codes.join(" ").replace("Third", "third");
        assert_eq!(found(&without, &Passes::default().with_values(&plain)), 1);
    }

    /// spec 003 FR14: the attributes of a page's source are looked at, and its text as somebody reads it.
    #[test]
    fn a_page_of_ours_is_looked_at_twice() {
        let of = |path: &str, text: &str| {
            own().found_in(&[(path.to_string(), text.to_string())], &Passes::default()).len()
        };
        let split = "<p>nobody may <b>touch</b> its rope with a <var>w</var>et hand</p>";
        assert_eq!((of("a.html", split), of("a.txt", split)), (1, 0));
        assert_eq!(of("a.html", "<p title=\"nobody may touch its rope with a wet hand\">"), 1);
        assert_eq!(of("a.html", "<p>nobody may touch its rope with a wet hand"), 1);
    }

    /// spec 003 FR14: what only such texts have is kept in a file, and one that is cut short is refused. So is a text in which nothing can be read:
    /// nobody would find anything of it.
    #[test]
    fn what_is_kept_is_what_was_read() {
        let own = own();
        assert_eq!(Own::from_bytes(&own.bytes()).unwrap(), own);
        assert!(Own::from_bytes(&own.bytes()[..own.bytes().len() - 8]).is_err());
        assert!(Own::from_bytes(&[own.bytes(), vec![0; 8]].concat()).is_err());
        assert!(Own::from_bytes(b"").is_err());
        assert_eq!(Own::from_bytes(&Own::default().bytes()).unwrap(), Own::default());
        let texts = [("lamps 1".to_string(), vec!["lamps".into()])].into();
        assert!(Own::of(&texts, &[], |_| Ok(text("five words are no run", &[]))).is_err());
        assert!(Own::of(&texts, &[], |_| bail!("it is encrypted")).is_err());
    }
}
