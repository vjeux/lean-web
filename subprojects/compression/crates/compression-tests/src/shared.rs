//! Shared dictionaries of Brotli (RFC 9841 §3, §5) that nobody wrote, and streams that use them, read here and by the reference implementation, which has
//! them when it is built with `BROTLI_EXPERIMENTAL` (spec 062 FR5, FR9).

use anyhow::{Context as _, Result};
use conformance::Worker;
use serde::{Deserialize, Serialize};
use serde_json::json;

use crate::brotli::{self, BUILT_IN_CHANGES, WORD_BITS};
use crate::case::{Decoded, Format, Hex, SHOWN, answer, crc32};
use crate::compare::{self, Compared, Difference, Options};
use crate::driver::{BROTLI, Driver, unword, word};
use crate::node::{LIMITS, name_of};
use crate::random::{Random, damage, text};

/// The lengths of words that a list can have (§5).
const LENGTHS: std::ops::RangeInclusive<usize> = 4..=31;
/// How many transform operations there are, and the last two, which have a parameter (§3.1.1).
const OPERATIONS: usize = 23;
const SHIFT_FIRST: usize = 21;
/// How many contexts a literal can have (RFC 7932 §7.1).
const CONTEXTS: usize = 64;

/// A list of words: for each of the lengths, how many bits the number of one has, and all of them.
struct Words {
    bits: Vec<usize>,
    data: Vec<u8>,
}

impl Words {
    fn bits(&self, length: usize) -> usize {
        length.checked_sub(*LENGTHS.start()).and_then(|i| self.bits.get(i)).copied().unwrap_or(0)
    }

    fn word(&self, length: usize, index: usize) -> &[u8] {
        let before: usize = LENGTHS.take_while(|other| *other < length).map(|other| self.size(other)).sum();
        &self.data[before + index * length..][..length]
    }

    fn size(&self, length: usize) -> usize {
        match self.bits(length) {
            0 => 0,
            bits => length << bits,
        }
    }

    fn random(random: &mut Random) -> Words {
        let mut bits = vec![0; LENGTHS.count()];
        for _ in 0..random.within(0, 5) {
            // Few lists have long words, or many of them.
            let most = if random.percent(80) { 8 } else { bits.len() };
            let length = random.below(most);
            bits[length] = if random.percent(95) { random.within(1, 4) } else { random.within(5, 9) };
        }
        let mut words = Words { bits, data: Vec::new() };
        let size = LENGTHS.map(|length| words.size(length)).sum();
        let kind = random.below(3);
        words.data = (0..size)
            .map(|_| match kind {
                0 => b'a' + u8::try_from(random.below(26)).unwrap_or(0),
                // The first bytes of the patterns that the operations look for (§3.1.1; RFC 7932 §8).
                1 => *random.pick(&[
                    b'a', b'z', b'Z', 0x7f, 0x80, 0xbf, 0xc3, 0xdf, 0xe2, 0xef, 0xf0, 0xf4, 0xf7, 0xff,
                ]),
                _ => random.byte(),
            })
            .collect();
        words
    }
}

/// A transformation: the numbers of its prefix and its suffix among the strings of its list, and what it does in between.
struct Transform {
    before: usize,
    operation: usize,
    parameter: usize,
    after: usize,
}

/// A list of transformations, and their strings, the last of which is empty.
struct Transforms {
    strings: Vec<Vec<u8>>,
    all: Vec<Transform>,
}

impl Transforms {
    fn random(random: &mut Random) -> Transforms {
        let count = if random.percent(95) { random.within(0, 8) } else { random.within(9, 255) };
        let mut strings: Vec<Vec<u8>> = Vec::new();
        for _ in 0..count {
            let size = if random.percent(97) { random.within(1, 6) } else { random.within(7, 255) };
            strings.push((0..size).map(|_| random.byte()).collect());
        }
        strings.push(Vec::new());
        let count = if random.percent(95) { random.within(0, 6) } else { random.within(7, 255) };
        let has_shifts = random.percent(60);
        let mut one = || {
            let operation = random.below(if has_shifts { OPERATIONS } else { SHIFT_FIRST });
            let mut string =
                || if random.percent(40) { strings.len() - 1 } else { random.below(strings.len()) };
            let (before, after) = (string(), string());
            let parameter = if operation < SHIFT_FIRST {
                0
            } else {
                usize::from(random.byte()) << 8 | usize::from(random.byte())
            };
            Transform { before, operation, parameter, after }
        };
        let all = (0..count).map(|_| one()).collect();
        Transforms { strings, all }
    }

    /// A word after one of them. Of a word that is changed itself only the size is known here, which stays the same.
    fn apply(&self, transform: &Transform, word: &[u8]) -> Vec<Option<u8>> {
        let known = |bytes: &[u8]| bytes.iter().copied().map(Some).collect::<Vec<_>>();
        let own = match transform.operation {
            last @ 0..=9 => known(&word[..word.len().saturating_sub(last)]),
            first @ 12..=20 => known(&word[(first - 11).min(word.len())..]),
            _ => vec![None; word.len()],
        };
        [known(&self.strings[transform.before]), own, known(&self.strings[transform.after])].concat()
    }
}

/// What both sides know: the bytes of all dictionaries together, and the static ones, each a list of words with a list of transformations. A number
/// that is above those of the lists stands for the built-in one (§5).
#[derive(Default)]
pub struct Known {
    pub bytes: Vec<u8>,
    words: Vec<Words>,
    transforms: Vec<Transforms>,
    /// Without any, there is the built-in one.
    dictionaries: Vec<(usize, usize)>,
    contexts: Vec<usize>,
}

impl Known {
    /// Nothing but some bytes before the output.
    pub fn of(bytes: &[u8]) -> Known {
        Known { bytes: bytes.to_vec(), ..Known::default() }
    }

    pub fn random(random: &mut Random, bytes: Vec<u8>) -> Known {
        let words: Vec<Words> = (0..random.within(0, 2)).map(|_| Words::random(random)).collect();
        let least = usize::from(words.is_empty());
        let transforms: Vec<Transforms> =
            (0..random.within(least, 2)).map(|_| Transforms::random(random)).collect();
        let count = if random.percent(95) { random.within(1, 4) } else { random.within(5, 64) };
        let mut one = || (random.below(words.len() + 1), random.below(transforms.len() + 1));
        let dictionaries: Vec<(usize, usize)> = (0..count).map(|_| one()).collect();
        let contexts =
            if random.percent(50) { (0..CONTEXTS).map(|_| random.below(count)).collect() } else { vec![] };
        Known { bytes, words, transforms, dictionaries, contexts }
    }

    /// One that the reference encoder can have.
    pub fn small(random: &mut Random, bytes: Vec<u8>) -> Known {
        loop {
            let known = Known::random(random, bytes.clone());
            if known.is_small() {
                return known;
            }
        }
    }

    /// The stream that says it (§5), with a varint of so many bytes at least.
    pub fn serialized(&self, width: usize) -> Vec<u8> {
        let byte = |n: usize| u8::try_from(n).unwrap_or(u8::MAX);
        let mut all = vec![0x91, 0x00];
        all.extend(varint(self.bytes.len(), width));
        all.extend(&self.bytes);
        all.push(byte(self.words.len()));
        for words in &self.words {
            all.extend(words.bits.iter().map(|bits| byte(*bits)));
            all.extend(&words.data);
        }
        all.push(byte(self.transforms.len()));
        for Transforms { strings, all: own } in &self.transforms {
            let strings: Vec<u8> =
                strings.iter().flat_map(|string| [&[byte(string.len())][..], string].concat()).collect();
            all.extend(&strings.len().to_le_bytes()[..2]);
            all.extend(strings);
            all.push(byte(own.len()));
            all.extend(own.iter().flat_map(|t| [t.before, t.operation, t.after].map(byte)));
            if own.iter().any(|t| t.operation >= SHIFT_FIRST) {
                all.extend(own.iter().flat_map(|t| [byte(t.parameter & 0xff), byte(t.parameter >> 8)]));
            }
        }
        if !self.words.is_empty() || !self.transforms.is_empty() {
            all.push(byte(self.dictionaries.len()));
            all.extend(
                self.dictionaries.iter().flat_map(|(words, transforms)| [byte(*words), byte(*transforms)]),
            );
            all.push(u8::from(!self.contexts.is_empty()));
            all.extend(self.contexts.iter().map(|first| byte(*first)));
        }
        all
    }

    /// The static dictionaries in the order for a context (§3.1).
    pub fn order(&self, context: usize) -> Vec<(usize, usize)> {
        let mut order = if self.dictionaries.is_empty() { vec![(0, 0)] } else { self.dictionaries.clone() };
        if let Some(first) = self.contexts.get(context) {
            let first = order.remove(*first);
            order.insert(0, first);
        }
        order
    }

    /// Whether the last two bytes decide which dictionary is the first.
    pub fn has_contexts(&self) -> bool {
        !self.contexts.is_empty()
    }

    /// How many bits the number of a word of a length has in a dictionary, or 0 when there are no such words.
    pub fn bits(&self, (words, _): (usize, usize), length: usize) -> usize {
        match self.words.get(words) {
            Some(words) => words.bits(length),
            None => WORD_BITS.get(length).copied().unwrap_or(0),
        }
    }

    /// How many transformations a dictionary has.
    pub fn count(&self, (_, transforms): (usize, usize)) -> usize {
        self.transforms.get(transforms).map_or(brotli::TRANSFORMS, |transforms| transforms.all.len())
    }

    /// How many references a dictionary has for the words of a length.
    pub fn references(&self, dictionary: (usize, usize), length: usize) -> usize {
        match self.bits(dictionary, length) {
            0 => 0,
            bits => self.count(dictionary) << bits,
        }
    }

    /// Whether the reference encoder can have it: that writes down every word after every transformation, but for the built-in ones with each other.
    fn is_small(&self) -> bool {
        let is_own = |one: &&(usize, usize)| one.0 < self.words.len() || one.1 < self.transforms.len();
        let count = |one: &(usize, usize)| LENGTHS.map(|length| self.references(*one, length)).sum::<usize>();
        self.dictionaries.iter().filter(is_own).map(count).sum::<usize>() <= 20_000
    }

    /// What a reference stands for, as far as it is known here, and nothing when there is no such word, or one whose size is not known.
    pub fn find(&self, context: usize, length: usize, id: usize) -> Option<Vec<Option<u8>>> {
        let mut id = id;
        for dictionary in self.order(context) {
            let references = self.references(dictionary, length);
            if id >= references {
                id -= references;
                continue;
            }
            let bits = self.bits(dictionary, length);
            let (index, transform) = (id % (1 << bits), id >> bits);
            let unknown = vec![None; length];
            let word = self.words.get(dictionary.0).map(|words| words.word(length, index));
            return match self.transforms.get(dictionary.1) {
                Some(transforms) => match word {
                    Some(word) => Some(transforms.apply(&transforms.all[transform], word)),
                    None => {
                        let size = transforms.apply(&transforms.all[transform], &vec![0; length]).len();
                        Some(vec![None; size])
                    }
                },
                None if transform == 0 => {
                    Some(word.map_or(unknown, |word| word.iter().copied().map(Some).collect()))
                }
                None => {
                    let size = i64::try_from(length).unwrap_or(0) + BUILT_IN_CHANGES.get(transform)?;
                    Some(vec![None; usize::try_from(size).unwrap_or(0)])
                }
            };
        }
        None
    }

    /// A text that an encoder can find some of these words and bytes in.
    fn text(&self, random: &mut Random) -> Vec<u8> {
        let mut own = Vec::new();
        for _ in 0..random.within(0, 12) {
            let words: Vec<&Words> = self.words.iter().filter(|words| !words.data.is_empty()).collect();
            if !self.bytes.is_empty() && random.percent(30) {
                let place = random.below(self.bytes.len());
                own.extend(&self.bytes[place..random.within(place, self.bytes.len())]);
            } else if !words.is_empty() && random.percent(70) {
                let words = random.pick(&words);
                let lengths: Vec<usize> = LENGTHS.filter(|length| words.bits(*length) > 0).collect();
                let length = *random.pick(&lengths);
                own.extend(words.word(length, random.below(1 << words.bits(length))));
            } else {
                own.extend(text(random).iter().take(40));
            }
        }
        own
    }
}

/// A number as §4 has it, in so many bytes at least.
pub fn varint(n: usize, width: usize) -> Vec<u8> {
    let low = u8::try_from(n & 127).unwrap_or(0);
    if n < 128 && width < 2 {
        vec![low]
    } else {
        [vec![low | 128], varint(n >> 7, width.saturating_sub(1))].concat()
    }
}

/// A dictionary that is given to a decoder.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Dictionary {
    /// Whether it is a stream of §5, and otherwise bytes before the output.
    pub serialized: bool,
    pub data: Hex,
}

/// Something to decode.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    pub dictionaries: Vec<Dictionary>,
    /// Whether the decoder takes large windows (§6).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub large: bool,
    pub data: Hex,
}

impl Case {
    /// What the reference decoder makes of it, or nothing when it refuses a dictionary.
    pub fn asked(&self, theirs: &mut Driver) -> Result<Option<Decoded>> {
        let question =
            format!("decode {} {} {}", u8::from(self.large), word_of(&self.dictionaries), word(&self.data.0));
        theirs.ask(&question).and_then(|said| read(&said))
    }
}

/// Dictionaries as the driver has them.
pub fn word_of(dictionaries: &[Dictionary]) -> String {
    let one = |Dictionary { serialized, data: Hex(data) }: &Dictionary| {
        let digits: String = data.iter().map(|byte| format!("{byte:02x}")).collect();
        format!("{}{digits}", if *serialized { 's' } else { 'r' })
    };
    match dictionaries {
        [] => "-".to_string(),
        all => all.iter().map(one).collect::<Vec<_>>().join(","),
    }
}

struct Sides {
    ours: Worker,
    theirs: Driver,
}

pub fn run(options: &Options) -> Result<bool> {
    let reference = BROTLI.build(options.input("brotli-source")?)?;
    compare::run(options, || {
        Ok(Sides { ours: Worker::new(options.runner(), LIMITS), theirs: Driver::new(reference.clone()) })
    })
}

/// How the reference decoder ends, or nothing when it refuses a dictionary.
fn read(said: &str) -> Result<Option<Decoded>> {
    if said == "refused" {
        return Ok(None);
    }
    let words: Vec<&str> = said.split(' ').collect();
    let [ended, used, seen, output] = words[..] else { anyhow::bail!("`{said}` is no answer") };
    let ended = match ended {
        "done" | "needsInput" => ended.to_string(),
        // One that has no name here is a difference, and shown as it is.
        said => format!(
            "error.{}",
            name_of(Format::Brotli, &format!("ERR_{said}")).unwrap_or_else(|| format!("`{said}`"))
        ),
    };
    let output = unword(output)?;
    let (used, seen) = (used.parse()?, seen.parse()?);
    let shown = (output.len() <= SHOWN).then(|| Hex(output.clone()));
    Ok(Some(Decoded { ended, used, seen, size: output.len(), crc32: crc32(&output), output: shown }))
}

impl Sides {
    /// Some dictionaries, and what they are together. One of them at most is a stream, which can have static dictionaries of its own.
    fn dictionaries(random: &mut Random) -> (Vec<Dictionary>, Known) {
        let count = match random.below(20) {
            0..5 => 0,
            5..18 => random.within(1, 3),
            _ => random.within(4, 15),
        };
        let mut raw = || Dictionary { serialized: false, data: Hex(text(random)) };
        let mut all: Vec<Dictionary> = (0..count).map(|_| raw()).collect();
        let mut known = Known::default();
        if random.percent(if count == 0 { 85 } else { 60 }) {
            let bytes = if count < 15 && random.percent(40) { text(random) } else { Vec::new() };
            known = if random.percent(90) { Known::random(random, bytes) } else { Known::of(&bytes) };
            let mut data = known.serialized(if random.percent(95) { 1 } else { random.within(2, 10) });
            if random.percent(8) {
                data = damage(random, &data);
            }
            all.insert(random.within(0, all.len()), Dictionary { serialized: true, data: Hex(data) });
        }
        // The one that is given last is the nearest.
        let own = std::mem::take(&mut known.bytes);
        known.bytes =
            all.iter().flat_map(|one| if one.serialized { &own } else { &one.data.0 }).copied().collect();
        (all, known)
    }

    fn ask(&mut self, case: &Case) -> Result<(Decoded, Option<Decoded>)> {
        let mut request = json!(case);
        request["format"] = json!("brotli-shared");
        request["rules"] = json!("reference");
        let shown = || json!(case).to_string();
        let ours: Decoded =
            answer(self.ours.ask(&request)?).with_context(|| format!("here, for {}", shown()))?;
        let theirs = case.asked(&mut self.theirs).with_context(|| format!("there, for {}", shown()))?;
        Ok((ours, theirs))
    }
}

impl compare::Sides for Sides {
    type Case = Case;

    fn fresh(&mut self, random: &mut Random) -> Result<(Case, Compared)> {
        let (dictionaries, known) = Sides::dictionaries(random);
        let large = random.percent(30);
        let mut data = match random.below(10) {
            0..4 => brotli::words_of(random, large, &known),
            7.. if known.is_small() => {
                let window = random.within(10, if large { 30 } else { 24 });
                let text = word(&known.text(random));
                let quality = random.below(12);
                let question = format!(
                    "encode {quality} {window} {} {} {text}",
                    u8::from(large),
                    word_of(&dictionaries)
                );
                let said = self
                    .theirs
                    .ask(&question)
                    .with_context(|| format!("there, for {}", &question[..60.min(question.len())]))?;
                match said.as_str() {
                    // Its encoder has fewer places for dictionaries than its decoder.
                    "refused" => brotli::stream(random, large, &known),
                    said => unword(said)?,
                }
            }
            _ => brotli::stream(random, large, &known),
        };
        if random.percent(35) {
            data = damage(random, &data);
        }
        let case = Case { dictionaries, large, data: Hex(data) };
        let compared = self.compare(&case)?;
        Ok((case, compared))
    }

    fn compare(&mut self, case: &Case) -> Result<Compared> {
        judged(case, &mut |case| self.ask(case))
    }

    fn kind(case: &Case) -> String {
        let serialized = case.dictionaries.iter().any(|one| one.serialized);
        let raw = case.dictionaries.iter().filter(|one| !one.serialized).count();
        let raw = match raw {
            0 => "no prefix",
            1 => "a prefix",
            _ => "prefixes",
        };
        let large = if case.large { ", large" } else { "" };
        format!("{raw}{}{large}", if serialized { " and a stream" } else { "" })
    }

    fn bytes(case: &mut Case) -> &mut Vec<u8> {
        &mut case.data.0
    }
}

/// What two answers about a case come to, of which the other one is none where a dictionary is refused. `ask` gives both for any case: of an error the bytes before it are asked about too.
fn judged(
    case: &Case,
    ask: &mut impl FnMut(&Case) -> Result<(Decoded, Option<Decoded>)>,
) -> Result<Compared> {
    let (ours, theirs) = ask(case)?;
    let shown = |decoded: &Decoded| format!("{decoded:?}");
    let different = |what: &str, theirs: String| {
        Ok(Compared::Different(Difference { what: what.to_string(), ours: shown(&ours), theirs }))
    };
    let Some(theirs) = theirs else {
        return match ours.ended.strip_prefix("refused.") {
            Some(_) => Ok(Compared::Alike("a dictionary that is none".to_string())),
            None => different("dictionary", "refused".to_string()),
        };
    };
    if ours.ended.starts_with("refused.") {
        return different("dictionary", shown(&theirs));
    }
    let what = match ours.ended.as_str() {
        ended if ended != theirs.ended => "end",
        "done" if ours.used != theirs.used => "number of bytes used",
        "done" | "needsInput" if (ours.size, ours.crc32) != (theirs.size, theirs.crc32) => "output",
        "done" | "needsInput" => return Ok(Compared::Alike(ours.ended)),
        _ if ours.seen != theirs.seen => "place where the error is seen",
        // The bytes before the one that shows the error ask for more, and give the same output.
        _ if ours.seen == 0 => return Ok(Compared::Alike(ours.ended)),
        _ => {
            let mut before = case.clone();
            before.data.0.truncate(ours.seen - 1);
            return match judged(&before, ask)? {
                Compared::Alike(ended) if ended == "needsInput" => Ok(Compared::Alike(ours.ended)),
                Compared::Alike(_) | Compared::Known(_) => different("end before the error", shown(&theirs)),
                Compared::Different(difference) => Ok(Compared::Different(difference)),
            };
        }
    };
    different(what, shown(&theirs))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5, FR9: a dictionary is written as §5 of RFC 9841 has it, and a word is found where §3.1 says: by the context first, and then in the
    /// other dictionaries.
    #[test]
    fn dictionaries_are_written_and_searched() {
        let mut bits = vec![0; 28];
        bits[0] = 1;
        let words = Words { bits: bits.clone(), data: b"wordtext".to_vec() };
        let strings = vec![b"<".to_vec(), vec![]];
        let all = vec![
            Transform { before: 1, operation: 0, parameter: 0, after: 1 },
            Transform { before: 0, operation: 1, parameter: 0, after: 1 },
        ];
        let mut contexts = vec![0; 64];
        contexts[1] = 1;
        let known = Known {
            bytes: b"ab".to_vec(),
            words: vec![words],
            transforms: vec![Transforms { strings, all }],
            dictionaries: vec![(0, 0), (1, 1)],
            contexts,
        };
        let stream = known.serialized(1);
        assert_eq!(stream[..6], [0x91, 0, 2, b'a', b'b', 1]);
        assert_eq!(
            stream[34..],
            [&b"wordtext"[..], &[1, 3, 0, 1, b'<', 0, 2, 1, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 1, 0, 1], &[0; 62]]
                .concat()
        );
        let find = |context: usize, id: usize| {
            let found = known.find(context, 4, id)?;
            Some(found.into_iter().map(|byte| byte.map_or('?', char::from)).collect::<String>())
        };
        assert_eq!(find(0, 1).as_deref(), Some("text"));
        assert_eq!(find(0, 2).as_deref(), Some("<wor"));
        assert_eq!((find(0, 4).as_deref(), find(1, 0).as_deref()), (Some("????"), Some("????")));
        assert_eq!(find(1, brotli::TRANSFORMS << 10).as_deref(), Some("word"));
        assert_eq!(find(0, 4 + (brotli::TRANSFORMS << 10)), None);
    }

    /// spec 062 FR3, FR5: a varint has its lowest digits first (§4).
    #[test]
    fn varints_have_their_lowest_digits_first() {
        assert_eq!(
            [varint(0, 1), varint(127, 1), varint(300, 1), varint(1, 3)].concat(),
            [0, 127, 0xac, 2, 0x81, 0x80, 0]
        );
    }

    /// spec 004 FR6, spec 062 FR5: of two answers about a stream with dictionaries that are the same but for one thing this says what it is, a dictionary that only one of them takes among them.
    #[test]
    fn wrong_answers_about_dictionaries_are_refused() {
        let answer = |ended: &str, used: usize, seen: usize| Decoded {
            ended: ended.to_string(),
            used,
            seen,
            size: 3,
            crc32: 7,
            output: None,
        };
        let case = Case { dictionaries: vec![], large: false, data: Hex(vec![0; 9]) };
        let ask = |whole: (&Decoded, Option<&Decoded>), less: &Decoded| {
            let compared = judged(&case, &mut |own| {
                let (ours, theirs) = if own.data.0.len() == 9 { whole } else { (less, Some(less)) };
                Ok((ours.clone(), theirs.cloned()))
            });
            match compared.unwrap() {
                Compared::Alike(_) => "alike".to_string(),
                Compared::Known(name) => name.to_string(),
                Compared::Different(difference) => difference.what,
            }
        };
        let (done, more, refused) =
            (answer("done", 5, 5), answer("needsInput", 9, 9), answer("refused.size", 0, 0));
        assert_eq!(ask((&done, Some(&done)), &more), "alike");
        assert_eq!(ask((&refused, None), &more), "alike");
        assert_eq!(ask((&done, None), &more), "dictionary");
        assert_eq!(ask((&refused, Some(&done)), &more), "dictionary");
        for (theirs, what) in [
            (Decoded { used: 6, ..done.clone() }, "number of bytes used"),
            (Decoded { size: 4, ..done.clone() }, "output"),
            (Decoded { crc32: 8, ..done.clone() }, "output"),
            (answer("error.distance", 0, 5), "end"),
            (more.clone(), "end"),
        ] {
            assert_eq!(ask((&done, Some(&theirs)), &more), what);
            assert_eq!(ask((&theirs, Some(&done)), &more), what);
        }
        let error = answer("error.distance", 0, 5);
        assert_eq!(ask((&error, Some(&error)), &more), "alike");
        assert_eq!(
            ask((&error, Some(&answer("error.distance", 0, 6))), &more),
            "place where the error is seen"
        );
        assert_eq!(ask((&error, Some(&error)), &done), "end before the error");
    }
}
