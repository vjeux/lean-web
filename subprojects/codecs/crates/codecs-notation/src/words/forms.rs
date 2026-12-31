//! Wordings that a text has beside those that `clauses` reads: `readings.txt` says of each which of those it means, `reads <words> => <words>`. One line holds
//! for every sentence with this form. `$a` stands for an expression and `@a` for one sign, `a|b` for one of several words, and a word with `?` behind it can
//! be missing. `...a` is any words up to those that come next. The lines are gone through in their order, each at every place.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

use crate::markdown::{Kind, Section};
use crate::parse;
use crate::signs::Sign;
use crate::words::Paragraph;
use crate::words::phrases::paragraph;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Part {
    Words {
        all: Vec<String>,
        is_needed: bool,
    },
    Expression(String),
    Sign(String),
    /// A bracket directly behind a name.
    Behind(String),
    /// Signs of the text by their numbers at the place that the line names, until the text is there.
    Place(Vec<usize>),
    /// Any words, up to what comes next, and none beyond the end of the sentence.
    Any(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Wording {
    /// Where the text has the signs that stand here as numbers: section, paragraph and how many signs that has.
    place: Option<(String, usize, usize)>,
    from: Vec<Part>,
    to: Vec<Part>,
}

fn part(own: &str) -> Part {
    // `#3-5`
    if let Some(own) = own.strip_prefix('#')
        && let Some((from, to)) = own.split_once('-').or(Some((own, own)))
        && let (Ok(from), Ok(to)) = (from.parse::<usize>(), to.parse::<usize>())
    {
        return Part::Place((from..=to).collect());
    }
    let hole =
        |mark: char| own.strip_prefix(mark).filter(|own| own.starts_with(|c: char| c.is_ascii_lowercase()));
    if let Some(name) = hole('$') {
        return Part::Expression(name.into());
    }
    if let Some(name) = hole('@') {
        return Part::Sign(name.into());
    }
    // `[1.2]` is the section with this number.
    let number = own.strip_prefix('[').and_then(|own| own.strip_suffix(']'));
    if let Some(number) = number.filter(|own| own.starts_with(|c: char| c.is_ascii_digit())) {
        return Part::Words { all: vec![format!("[section {number}]")], is_needed: true };
    }
    if let Some(name) = own.strip_prefix("...") {
        return Part::Any(name.into());
    }
    let (own, is_needed) = match own.strip_suffix('?') {
        Some(short) if !short.is_empty() => (short, false),
        _ => (own, true),
    };
    let all = if own == "||" || own == "|" {
        vec![own.into()]
    } else {
        own.split('|').map(str::to_string).collect()
    };
    Part::Words { all, is_needed }
}

/// `Name[` is two signs, the second one directly behind the first: so an index or an argument begins.
fn cut(own: &str) -> Vec<Part> {
    match own.strip_suffix(['[', '(']) {
        Some(name) if parse::is_name(name) => vec![part(name), Part::Behind(own[name.len()..].into())],
        _ => vec![part(own)],
    }
}

impl Wording {
    pub fn read(line: &str) -> Result<Wording> {
        let (from, to) =
            line.split_once(" => ").or_else(|| Some((line.strip_suffix(" =>")?, ""))).context("no `=>`")?;
        let parts = |own: &str| own.split_whitespace().flat_map(cut).collect::<Vec<_>>();
        let own = Wording { place: None, from: parts(from), to: parts(to) };
        let is_known = |one: &Part| match one {
            Part::Words { all, is_needed } => all.len() == 1 && *is_needed,
            Part::Behind(_) => true,
            Part::Place(_) => false,
            hole => own.from.contains(hole),
        };
        ensure!(
            !own.from.is_empty() && own.to.iter().all(is_known),
            "`{line}` says something that it has not read"
        );
        Ok(own)
    }

    /// `1.2 3 14 #2-5 $a #9 => …`: the signs with these numbers of the third paragraph of a section, which has 14. The words of a text that may not stand here are said so.
    pub fn placed(line: &str) -> Result<Wording> {
        let mut words = line.splitn(4, ' ');
        let mut next =
            || words.next().context("a section, a paragraph, how many signs it has, and the wording");
        let place = (next()?.to_string(), next()?.parse()?, next()?.parse()?);
        Ok(Wording { place: Some(place), ..Wording::read(next()?)? })
    }

    /// Take the signs from their places.
    pub fn take(&mut self, sections: &[Section]) -> Result<()> {
        let Some((section, number, count)) = &self.place else { return Ok(()) };
        let own = paragraph(sections, section, *number)?;
        let signs = own.signs();
        ensure!(signs.len() == *count, "{section} {number} has {} signs, and not {count}", signs.len());
        let mut from = Vec::new();
        for own in std::mem::take(&mut self.from) {
            let Part::Place(all) = own else {
                from.push(own);
                continue;
            };
            for at in all {
                let sign = at.checked_sub(1).and_then(|at| signs.get(at)).context("no such sign")?;
                from.push(Part::Words { all: vec![sign.text.clone()], is_needed: true });
            }
        }
        self.from = from;
        Ok(())
    }

    /// The line of `readings.txt` for a wording: the first place where the text has it, and the numbers of its signs there. Nothing when it has it nowhere.
    pub fn at_its_place(line: &str, sections: &[Section]) -> Result<Option<String>> {
        let own = Wording::read(line)?;
        let (words, to) =
            line.split_once(" => ").or_else(|| Some((line.strip_suffix(" =>")?, ""))).context("no `=>`")?;
        let words: Vec<&str> = words.split_whitespace().collect();
        for section in sections {
            for (number, block) in section.numbered(&[Kind::Prose]) {
                let Ok(paragraph) = Paragraph::cut(&block.source, block.line) else { continue };
                let signs = paragraph.signs();
                let Some(at) = (0..signs.len()).find(|&at| own.behind(signs, at).is_some()) else { continue };
                // Go through it again, sign by sign.
                let mut out: Vec<String> = Vec::new();
                let mut run: Option<(usize, usize)> = None;
                let mut place = at;
                let mut left = own.from.iter();
                let end = |run: &mut Option<(usize, usize)>, out: &mut Vec<String>| {
                    if let Some((a, b)) = run.take() {
                        out.push(if a == b { format!("#{a}") } else { format!("#{a}-{b}") });
                    }
                };
                for word in &words {
                    for piece in cut(word) {
                        let rest: Vec<Part> =
                            std::iter::once(piece.clone()).chain(left.clone().skip(1).cloned()).collect();
                        left.next();
                        let is_one = matches!(&piece, Part::Words { all, is_needed: true } if all.len() == 1)
                            || matches!(piece, Part::Behind(_));
                        if is_one {
                            run = match run {
                                Some((a, b)) if b == place => Some((a, place + 1)),
                                _ => {
                                    end(&mut run, &mut out);
                                    Some((place + 1, place + 1))
                                }
                            };
                            place += 1;
                            continue;
                        }
                        end(&mut run, &mut out);
                        out.push(word.to_string());
                        place = match &piece {
                            Part::Words { all, .. } => {
                                place
                                    + usize::from(
                                        signs.get(place).is_some_and(|sign| all.contains(&sign.text)),
                                    )
                            }
                            Part::Sign(_) => place + 1,
                            _ => {
                                let (_, holes) =
                                    Self::behind_all(&rest, signs, place).context("it was there")?;
                                let name = match &piece {
                                    Part::Expression(name) | Part::Any(name) => name,
                                    _ => continue,
                                };
                                place + holes[&**name].len()
                            }
                        };
                    }
                }
                end(&mut run, &mut out);
                return Ok(Some(format!(
                    "reads-at {} {number} {} {} => {to}",
                    section.number,
                    signs.len(),
                    out.join(" ")
                )));
            }
        }
        Ok(None)
    }

    /// Where it ends when it begins here, and what stands in its holes.
    fn behind(&self, signs: &[Sign], at: usize) -> Option<(usize, BTreeMap<&str, Vec<Sign>>)> {
        Self::behind_all(&self.from, signs, at)
    }

    fn behind_all<'p>(
        parts: &'p [Part],
        signs: &[Sign],
        mut at: usize,
    ) -> Option<(usize, BTreeMap<&'p str, Vec<Sign>>)> {
        let mut holes = BTreeMap::new();
        for (number, own) in parts.iter().enumerate() {
            match own {
                Part::Words { all, is_needed } => {
                    let is_it = signs.get(at).is_some_and(|sign| all.contains(&sign.text));
                    if is_it {
                        at += 1;
                    } else if *is_needed {
                        return None;
                    }
                }
                Part::Place(_) => return None,
                Part::Behind(own) => {
                    signs.get(at).filter(|sign| sign.text == *own)?;
                    at += 1;
                }
                Part::Sign(name) => {
                    holes.insert(&**name, vec![signs.get(at)?.clone()]);
                    at += 1;
                }
                Part::Expression(name) => {
                    let end = parse::in_words(signs, at).ok()?.1;
                    holes.insert(&**name, signs[at..end].to_vec());
                    at = end;
                }
                Part::Any(name) => {
                    let start = at;
                    loop {
                        if let Some((end, more)) = Self::behind_all(&parts[number + 1..], signs, at) {
                            holes.insert(&**name, signs[start..at].to_vec());
                            holes.extend(more);
                            return Some((end, holes));
                        }
                        if signs
                            .get(at)
                            .is_none_or(|sign| sign.text == "." && !sign.joined || sign.text == ";")
                        {
                            return None;
                        }
                        at += 1;
                    }
                }
            }
        }
        Some((at, holes))
    }

    fn put(&self, signs: &[Sign], at: usize, holes: &BTreeMap<&str, Vec<Sign>>) -> Vec<Sign> {
        let first = &signs[at];
        let mut out: Vec<Sign> = Vec::new();
        for own in &self.to {
            match own {
                Part::Words { all, .. } => out.push(first.instead(&all[0])),
                Part::Place(_) => {}
                Part::Behind(own) => {
                    let mut sign = first.instead(own);
                    sign.joined = true;
                    out.push(sign);
                }
                Part::Expression(name) | Part::Sign(name) | Part::Any(name) => {
                    out.extend(holes[&**name].iter().cloned());
                }
            }
        }
        out
    }
}

/// The signs with every form that is there in the words that it means, and which of them were.
pub fn rewritten(signs: &[Sign], forms: &[Wording]) -> (Vec<Sign>, Vec<usize>) {
    let mut own = signs.to_vec();
    let mut used = Vec::new();
    for (number, form) in forms.iter().enumerate() {
        let mut at = 0;
        while at < own.len() {
            match form.behind(&own, at) {
                Some((end, holes)) if end > at => {
                    let by = form.put(&own, at, &holes);
                    let count = by.len();
                    own.splice(at..end, by);
                    at += count;
                    used.push(number);
                }
                _ => at += 1,
            }
        }
    }
    (own, used)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signs::{Form as Cut, Piece};

    /// spec 068 FR21: a line about a wording holds for every sentence that has it, with what stands in its holes, and one line goes on from the one before.
    #[test]
    fn wordings_mean_others() {
        let forms: Vec<Wording> = [
            "the lid $a is shut => Lid[ $a ] is equal to 1",
            "$a is painted bright? @c => $a is set equal to @c",
            "with a|one key =>",
        ]
        .map(|line| Wording::read(line).unwrap())
        .to_vec();
        let of = |source: &str| {
            let signs = Piece::cut(source, Cut::Words, 1).unwrap().signs;
            let own = rewritten(&signs, &forms).0;
            own.iter().map(|sign| &*sign.text).collect::<Vec<_>>().join(" ")
        };
        assert_eq!(
            of("If the lid b + 1 is shut with one key, x is painted red."),
            "If Lid [ b + 1 ] is equal to 1 , x is set equal to red ."
        );
        assert_eq!(of("the lid is shut"), "the lid is shut");
        assert!(Wording::read("a $b => $c").is_err() && Wording::read("a b").is_err());
    }
}
