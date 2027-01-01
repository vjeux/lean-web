//! A process that is invoked, in whatever words: by its section, with what stands before `as the input`, and with where its outputs go. The words between the variables only say
//! what these are, and may not say when something is done.

use crate::parse;
use crate::signs::Sign;
use crate::tree::Expr;
use crate::words::clauses::is_free;
use crate::words::cursor::{Reader, section};
use crate::words::{Clause, Range, Start, Words};

/// Between what a process is given and what it gives.
const INPUT: &str = "as the? input|inputs";

/// Where nothing is given to it, before this.
const OUTPUT: &str = "as the? output|outputs";

/// Words that look like a variable.
const WORDS: &[&str] = &["a", "A", "I", "Intra", "Inter", "PCM", "DC", "AC"];

/// Whether a sign is the name of a variable, and no word: it has a capital letter, a digit or an underscore in it, or it is one letter.
fn is_variable(own: &str) -> bool {
    parse::is_name(own)
        && !WORDS.contains(&own)
        && !own.starts_with("Intra_")
        && !own.starts_with("I_")
        && (own.len() == 1
            || own.ends_with("prime")
            || own[1..].contains(|c: char| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_'))
}

/// The array whose places for all numbers of these ranges an expression is.
fn whole(own: &Expr, ranges: &[Range]) -> Expr {
    let is_range =
        |index: &Expr| matches!(index, Expr::Name(name) if ranges.iter().any(|own| own.name == *name));
    match own {
        Expr::At(array, index) if is_range(index) => whole(array, ranges),
        own => own.clone(),
    }
}

impl Reader<'_> {
    /// The process of a section is invoked, with an expression that goes in and a variable for what comes out; or a variable is derived by invoking it.
    pub fn starts(&mut self) -> Option<Clause> {
        let start = self.at;
        let end = self.end(start);
        // What is done besides is a clause of its own.
        let more = (start..end).find(|&at| self.is_at(at, ", and the variable|variables"));
        let end = more.unwrap_or(end);
        let all = &self.signs[start..end];
        // `run [1.2] on a , b give c .`, as `readings.txt` says it in short.
        let is_short = all.first().is_some_and(|own| own.text == "run");
        let word = |own: &Sign| is_short || matches!(&*own.text, "invoked" | "invoking");
        all.iter().any(word).then_some(())?;
        let mut sections = all.iter().filter_map(|own| section(&own.text));
        let number = sections.next().filter(|_| sections.next().is_none())?;
        let place = start + all.iter().position(|own| section(&own.text).is_some())?;
        // `with a give b`, in the same way.
        let is_split = |at: &usize| self.is_at(*at, INPUT) || self.signs[*at].text == "give";
        let with = (place..end).find(|&at| self.is_at(at, if is_short { "on" } else { "with" }));
        let split = (place..end).find(is_split);
        let split =
            split.or_else(|| (place..end).find(|&at| self.is_at(at, ",? and the output|outputs is|are")));
        let (mut inputs, mut outputs, mut written) = (Vec::new(), Vec::new(), Vec::new());
        // Ranges behind all of it hold for the outputs, which are arrays, and say nothing more.
        if let (Some(with), Some(split)) = (with, split) {
            inputs = self.variables(with + 1, split, &mut written)?;
            outputs = self.variables(split, end, &mut vec![])?.into_iter().map(|(_, own)| own).collect();
        } else if let (Some(with), Some(split)) = (with, (place..end).find(|&at| self.is_at(at, OUTPUT))) {
            let all = self.variables(with + 1, split, &mut vec![])?;
            outputs = all.into_iter().map(|(_, own)| own).collect();
        } else if with.is_some() {
            return None;
        }
        self.at = start;
        let words = self.up_to(end);
        // What comes in front of it may not be a condition.
        let before = words[..place - start].to_vec();
        // `a is set equal to 8, and the process is invoked`: what is set is a clause of its own, and doesn't go by unseen.
        let is_set = before.windows(3).any(|own| matches!(own, [_, is, set] if is == "is" && set == "set"));
        (is_free(&before) && !is_set).then_some(())?;
        // And no condition stands behind it either: `is invoked when …, with a as the input`. `x = 0..3` says how large an array is.
        let behind: Words = words[place - start..].iter().filter(|word| *word != "=").cloned().collect();
        is_free(&behind).then_some(())?;
        Some(Clause::Start(Box::new(Start {
            words,
            section: number,
            inputs,
            outputs,
            ranges: vec![],
            written,
        })))
    }

    /// Which of several processes is run hangs on a value: `… in clauses 1.2.1 to 1.2.4 is invoked`.
    pub fn one_of_several(&mut self) -> Option<Clause> {
        let start = self.at;
        let end = self.end_of_numbers(start);
        let place = (start..end).find(|&at| self.is_at(at, "clauses"))?;
        self.at = place + 1;
        let from = self.number()?;
        self.takes("to")?;
        let to = self.number()?;
        self.takes("is invoked")?;
        self.at = start;
        let words = self.up_to(end);
        words.contains(&"one".to_string()).then_some(Clause::OneOf { words, from, to })
    }

    /// Where the sentence ends, whose numbers of sections have points.
    fn end_of_numbers(&self, start: usize) -> usize {
        let is_last = |at: &usize| {
            self.signs[*at].text == "." && self.signs.get(at + 1).is_none_or(|next| !next.joined)
        };
        (start..self.signs.len()).find(is_last).unwrap_or(self.signs.len())
    }

    /// `1.2.3`, cut into its signs.
    fn number(&mut self) -> Option<String> {
        let is_number = |own: &str| own.bytes().all(|b| b.is_ascii_digit());
        let mut all = self.next().filter(|own| is_number(own))?.to_string();
        self.at += 1;
        while self.is(".")
            && self.signs.get(self.at + 1).is_some_and(|own| own.joined && is_number(&own.text))
        {
            all = format!("{all}.{}", self.signs[self.at + 1].text);
            self.at += 2;
        }
        Some(all)
    }

    /// The variables between two places, each with the name that it is given to: `b set equal to a`, and `( a, b ) equal to ( c, d )` for two at once. Arrays that are written out
    /// there, `( x[ k ], y[ k ] ) = ( 0, k ) with k = 0..3`, go to `written`.
    fn variables(
        &mut self,
        from: usize,
        to: usize,
        written: &mut Vec<(Expr, Expr, Vec<Range>)>,
    ) -> Option<Vec<(Option<String>, Expr)>> {
        let mut all: Vec<(Option<String>, Expr)> = Vec::new();
        let mut names: Vec<Expr> = Vec::new();
        self.at = from;
        while self.at < to {
            let here = self.at;
            if let Some(pair) = self.attempt(Self::pair) {
                match self.one_of(&["set? equal to", "assigned to", "="]) {
                    Some(how) if how == ["="] => {
                        let values = self.attempt(Self::pair)?;
                        let ranges = self.ranges(&["with"])?;
                        for (place, value) in pair.into_iter().zip(values) {
                            all.push((None, whole(&place, &ranges)));
                            written.push((place, value, ranges.clone()));
                        }
                    }
                    Some(how) if how == ["assigned", "to"] => {
                        let names = self.attempt(Self::pair)?;
                        all.extend(
                            names.iter().zip(pair).map(|(name, own)| (name.base().map(str::to_string), own)),
                        );
                    }
                    Some(_) => names = pair,
                    None if !names.is_empty() => {
                        let names = std::mem::take(&mut names);
                        all.extend(
                            names.iter().zip(pair).map(|(name, own)| (name.base().map(str::to_string), own)),
                        );
                    }
                    None => all.extend(pair.into_iter().map(|own| (None, own))),
                }
                continue;
            }
            // `with x = 0..3` or `( x = 0..3 )` says how large the arrays before it are: all places of an array are the array.
            let ranges = match self.next() {
                Some("with") => self.ranges(&["with"]),
                Some("(") => self.attempt(|own| {
                    let ranges = own.ranges(&["("])?;
                    own.takes(")").map(|_| ranges)
                }),
                _ => None,
            };
            if let Some(ranges) = ranges {
                all.iter_mut().for_each(|(_, own)| *own = whole(own, &ranges));
                continue;
            }
            self.at = here;
            if self.is("(") {
                // A remark, or a size: `( a ) x ( b )`.
                self.at = self.closes()?;
                if self.is("x") && self.is_at(self.at + 1, "(") {
                    self.at += 1;
                }
                continue;
            }
            if self.takes("with elements").is_some() {
                self.place()?;
                continue;
            }
            if self.next().is_some_and(is_variable) {
                let own = self.place()?;
                if let (Expr::Name(name), Some(_)) = (&own, self.one_of(&["set? equal to", "="])) {
                    let value = self.expression()?;
                    all.push((Some(name.clone()), value));
                } else {
                    all.push((None, own));
                }
                continue;
            }
            self.at += 1;
        }
        (self.at == to).then_some(all)
    }

    /// `( xN, yN )`
    fn pair(&mut self) -> Option<Vec<Expr>> {
        self.takes("(")?;
        let mut all = vec![self.expression()?];
        while self.takes(",").is_some() {
            all.push(self.expression()?);
        }
        self.takes(")")?;
        (all.len() > 1).then_some(all)
    }
}
