//! Which sentences of a text a run carries out. `Codecs.Notation.Noted` numbers the steps of a program and notes those that are done, and those conditions that hold. Here the same steps
//! are numbered in the same order, each with the sentence that it is made of (`Stmt::placed`); that both have the same numbers is seen by those that each function begins with.
//!
//! `carried.txt` beside what is said by hand of a text has what its examples carried out, by its functions. `codecs-tests carried h264` writes it, and nothing else does: a function that
//! has other steps now counts for nothing until that has run again, and when an example goes away only the command shows it.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result};

use crate::scopes::Kind;
use crate::text::Text;
use crate::tree::{Expr, Stmt};

/// The steps of the functions of a text, with the sentence of each where there is one.
pub struct Steps {
    /// The functions in their order, with the number of the first step of each.
    pub firsts: Vec<(String, usize)>,
    /// What each function is, in short: another number when it has other steps, or steps of other sentences.
    sums: BTreeMap<String, u64>,
    /// `8.3.1/7` for each number.
    pub places: Vec<Option<String>>,
    /// What each is, for people: its signs, or the first of them.
    pub says: Vec<String>,
    /// What each is: the same step of a sentence can stand in several functions, or in several places of the text's own table, and it is done when it was done in one of them. Two
    /// equal steps of one sentence are two: the second one has another number.
    keys: Vec<String>,
    /// The variables that are compared with a number, and with which: `a == 1`, and `a` alone for any but 0.
    compares: Vec<BTreeSet<(String, String)>>,
    /// The names that each looks at, and whether it is one of a syntax table or of a function in pseudo-code: such a table asks only what is there.
    looks: Vec<(BTreeSet<String>, bool)>,
    /// The elements that each reads.
    reads: BTreeMap<usize, String>,
    /// The function that is gone through: its section, and whether words say what it does.
    section: String,
    is_process: bool,
}

/// The names that an expression looks at whenever it is calculated: of a choice only those of its condition, for each side has a number of its own.
fn names(own: &Expr) -> BTreeSet<String> {
    fn look(own: &Expr, all: &mut BTreeSet<String>) {
        if let Expr::Name(name) = own {
            all.insert(name.clone());
        }
        inside(own).into_iter().for_each(|own| look(own, all));
    }
    let mut all = BTreeSet::new();
    look(own, &mut all);
    all
}

/// The expressions in one, but for the sides of a choice.
fn inside(own: &Expr) -> Vec<&Expr> {
    match own {
        Expr::Number(_) | Expr::Name(_) => vec![],
        Expr::Paren(a) | Expr::Before(_, a) | Expr::After(a, _) => vec![a],
        Expr::There(a) | Expr::Every(a) | Expr::Of(_, a) => vec![a],
        Expr::At(a, b) | Expr::Between(_, a, b) | Expr::Set(a, b) => vec![a, b],
        Expr::Choice(condition, ..) => vec![condition],
        Expr::Call(_, all) | Expr::List(all, _) => all.iter().collect(),
    }
}

/// The names that a step looks at. What is only given a value, or taken away, is not looked at; the indices of its place are.
fn looked_at(own: &Stmt) -> BTreeSet<String> {
    let to = match own {
        Stmt::Read(to, _) | Stmt::Set(to, ..) | Stmt::Forget(to) | Stmt::Copy(to, _) => Some(to),
        _ => None,
    };
    let mut all = BTreeSet::new();
    let mut place = to;
    loop {
        place = match place {
            Some(Expr::At(array, index)) => {
                all.extend(names(index));
                Some(array)
            }
            Some(Expr::Of(_, own)) => Some(own),
            _ => break,
        };
    }
    let is_other = |own: &&Expr| to.is_none_or(|to| !std::ptr::eq(*own, to));
    own.expressions().into_iter().filter(is_other).for_each(|own| all.extend(names(own)));
    all
}

impl Steps {
    /// Those of the program with checks.
    pub fn of(text: &Text) -> Result<Steps> {
        let mut own = Steps {
            firsts: vec![],
            sums: BTreeMap::new(),
            places: vec![],
            says: vec![],
            looks: vec![],
            keys: vec![],
            compares: vec![],
            reads: BTreeMap::new(),
            section: String::new(),
            is_process: false,
        };
        for routine in text.checked_with(true)?.0 {
            own.section.clone_from(&routine.section);
            own.is_process = routine.kind == Kind::Process;
            let (name, first) = (routine.function.name.clone(), own.places.len());
            // The call of a syntax table is what is done with one that is empty.
            let piece =
                text.pieces.iter().find(|piece| piece.items.iter().any(|own| own.name() == Some(&name)));
            let place = piece.map(|own| format!("{}/{}", own.section, own.piece));
            own.put(place.as_deref(), "called".into(), BTreeSet::new());
            routine.function.body.iter().for_each(|step| own.step(step));
            own.tell_apart(first);
            let mut signs = Vec::new();
            routine.function.signs(&mut signs);
            let places = own.places[first..].iter().map(|own| own.as_deref().unwrap_or("-"));
            own.sums.insert(name.clone(), sum(signs.iter().map(String::as_str).chain(places)));
            own.firsts.push((name, first));
        }
        Ok(own)
    }

    /// Give each of the equal steps that one sentence has in a function a key of its own. Where all of a sentence stands there several times, once for each of the ranges that are
    /// gone through, these are the same.
    fn tell_apart(&mut self, first: usize) {
        let mut all: BTreeMap<Option<String>, Vec<usize>> = BTreeMap::new();
        for (at, place) in self.places.iter().enumerate().skip(first) {
            all.entry(place.clone()).or_default().push(at);
        }
        for own in all.into_values() {
            let is_so = |length: &usize| {
                own.len() % length == 0
                    && own.iter().zip(&own[*length..]).all(|(a, b)| self.keys[*a] == self.keys[*b])
            };
            let length = (1..own.len()).find(is_so).unwrap_or(own.len());
            for part in own.chunks(length) {
                let mut seen: BTreeMap<String, usize> = BTreeMap::new();
                for &at in part {
                    let count = seen.entry(self.keys[at].clone()).or_default();
                    *count += 1;
                    if *count > 1 {
                        self.keys[at] = format!("{} ({count})", self.keys[at]);
                    }
                }
            }
        }
    }

    fn put(&mut self, place: Option<&str>, key: String, looks: BTreeSet<String>) {
        self.keys.push(key);
        self.compares.push(BTreeSet::new());
        let is_own = place.and_then(|own| own.split_once('/')).is_none_or(|(own, _)| own == self.section);
        self.looks.push((looks, !self.is_process && is_own));
        self.says.push(String::new());
        self.places.push(place.map(str::to_string));
    }

    /// In the order of `Expr.sided`. What is given a value in the middle of an expression has no choices.
    fn sides(&mut self, own: &Expr, place: Option<&str>) {
        match own {
            Expr::Choice(condition, a, b) => {
                self.put(place, key("yes", own), names(a));
                self.put(place, key("no", own), names(b));
                let at = self.compares.len();
                self.compares[at - 2] = compared(condition, true);
                self.compares[at - 1] = compared(condition, false);
                [condition, a, b].into_iter().for_each(|own| self.sides(own, place));
            }
            Expr::Set(_, b) => self.sides(b, place),
            Expr::After(..) | Expr::There(_) => {}
            other => inside(other).into_iter().for_each(|own| self.sides(own, place)),
        }
    }

    /// In the order of `Expr.held`.
    fn condition(&mut self, own: &Expr) {
        let place = own.place();
        let mut inside = own;
        while let Expr::Of(_, own) = inside {
            inside = own;
        }
        // What holds only when the condition does is said by the case, and a part that is a sentence by itself has a place of its own.
        self.put(place, key("holds", inside), names(inside));
        match inside {
            Expr::Between(mark, a, b) if ["&&", "||"].contains(&&**mark) => {
                self.condition(a);
                self.condition(b);
            }
            Expr::Paren(own) => self.condition(own),
            other => self.sides(other, place),
        }
    }

    /// In the order of `Stmt.noting`.
    fn step(&mut self, own: &Stmt) {
        let at = self.places.len();
        self.step_inside(own);
        let mut signs = Vec::new();
        own.signs(&mut signs);
        if let Some(says) = self.says.get_mut(at).filter(|own| own.is_empty()) {
            *says = signs.join(" ").chars().take(90).collect();
        }
    }

    fn step_inside(&mut self, own: &Stmt) {
        let place = own.place();
        match own {
            Stmt::Break | Stmt::Return(None) => {}
            Stmt::Block(all) => all.iter().for_each(|own| self.step(own)),
            Stmt::Said(place, all) => {
                self.put(Some(place), "said".into(), BTreeSet::new());
                all.iter().for_each(|own| self.step(own));
            }
            Stmt::If(condition, yes, no) => {
                // To know which case it is, its condition was looked at.
                self.put(place, key("case", condition), names(condition));
                self.put(own.place_of_others(), key("others", condition), names(condition));
                let at = self.compares.len();
                self.compares[at - 2] = compared(condition, true);
                self.compares[at - 1] = compared(condition, false);
                self.condition(condition);
                self.step(yes);
                no.iter().for_each(|own| self.step(own));
            }
            Stmt::While(condition, body)
            | Stmt::DoWhile(body, condition)
            | Stmt::For(_, condition, _, body) => {
                self.put(place, key("turn", condition), names(condition));
                let at = self.compares.len();
                self.compares[at - 1] = compared(condition, true);
                self.condition(condition);
                self.step(body);
            }
            Stmt::Require(condition) => {
                self.put(place, key("asks", condition), names(condition));
                self.condition(condition);
            }
            _ => {
                if let Stmt::Read(to, _) = own {
                    self.reads.extend(to.base().map(|name| (self.places.len(), name.to_string())));
                }
                let mut signs = vec!["step".to_string()];
                own.signs(&mut signs);
                self.put(place, signs.join(" "), looked_at(own));
                match own {
                    Stmt::Return(Some(own)) | Stmt::Set(_, _, own) | Stmt::Do(own) => self.sides(own, place),
                    Stmt::Read(_, how) => how.iter().for_each(|own| self.sides(own, place)),
                    Stmt::Invoke(_, inputs, _) => inputs.iter().for_each(|own| self.sides(own, place)),
                    _ => {}
                }
            }
        }
    }
}

/// Which values a side of a case is for: `a == 1` for the first and `a != 1` for the other one, and of `a` alone `a != 0` and `a == 0`. Of several conditions it says each, for the case
/// that is entered; the other case can be so for any of them, and says nothing.
fn compared(condition: &Expr, is_first: bool) -> BTreeSet<(String, String)> {
    let mut all = BTreeSet::new();
    match condition {
        Expr::Of(_, own) | Expr::Paren(own) => all.extend(compared(own, is_first)),
        Expr::Name(name) => all.extend([(name.clone(), if is_first { "!=0" } else { "0" }.to_string())]),
        Expr::At(..) => {
            let name = condition.base().unwrap_or_default().to_string();
            all.extend([(name, if is_first { "!=0" } else { "0" }.to_string())]);
        }
        Expr::Before(mark, own) if mark == "!" => all.extend(compared(own, !is_first)),
        Expr::Between(mark, a, b) if mark == "&&" && is_first || mark == "||" && !is_first => {
            all.extend(compared(a, is_first));
            all.extend(compared(b, is_first));
        }
        Expr::Between(mark, a, b) if ["==", "!="].contains(&&**mark) => {
            if let (Some(name), Expr::Number(value)) = (a.base(), &**b) {
                let is = (mark == "==") == is_first;
                all.extend([(name.to_string(), if is { value.clone() } else { format!("!={value}") })]);
            }
        }
        Expr::Between(mark, a, b) if mark == ">" && matches!(&**b, Expr::Number(own) if own == "0") => {
            all.extend(compared(a, is_first));
        }
        _ => {}
    }
    all
}

/// What a part of a step is: the same words are the same part.
fn key(kind: &str, own: &Expr) -> String {
    let mut signs = vec![kind.to_string()];
    own.signs(&mut signs);
    signs.join(" ")
}

/// FNV-1a over some words, with an end behind each.
fn sum<'a>(all: impl Iterator<Item = &'a str>) -> u64 {
    all.flat_map(|own| own.bytes().chain([0xff]))
        .fold(0xcbf2_9ce4_8422_2325, |own, byte| (own ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3))
}

/// What was carried out: by the names of functions, each with a number that says which steps it has, and the numbers of those that were done.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Carried(pub BTreeMap<String, (u64, BTreeSet<usize>)>);

impl Carried {
    /// From the numbers that `lean-web-codecs` gives for each function.
    pub fn of(steps: &Steps, all: &BTreeMap<String, BTreeSet<usize>>) -> Result<Carried> {
        let mut own = Carried::default();
        for (name, numbers) in all {
            let sum = steps.sums.get(name).with_context(|| format!("there is no {name}"))?;
            own.0.insert(name.clone(), (*sum, numbers.clone()));
        }
        Ok(own)
    }

    /// Both together.
    pub fn join(&mut self, other: Carried) {
        for (name, (sum, numbers)) in other.0 {
            self.0.entry(name).or_insert_with(|| (sum, BTreeSet::new())).1.extend(numbers);
        }
    }

    /// The sentences that are carried out whole: each step that is made of one was needed by some example, in one of the functions that have it. A function that has other steps now
    /// counts for nothing.
    pub fn places(&self, steps: &Steps) -> BTreeSet<String> {
        let mut all: BTreeSet<String> = BTreeSet::new();
        let mut left: BTreeSet<String> = BTreeSet::new();
        for (own, parts) in self.parts(steps) {
            if parts.iter().any(|(_, is_done)| !is_done) {
                left.insert(own);
            } else {
                all.insert(own);
            }
        }
        all.retain(|own| !left.contains(own));
        all
    }

    /// The steps of each sentence, by what they are, and whether some example needed one that is so. Of its functions only those that are called at all, when there are any.
    pub fn parts(&self, steps: &Steps) -> BTreeMap<String, BTreeMap<String, bool>> {
        let done: BTreeSet<usize> = self.numbers(steps).into_iter().collect();
        let called = self.functions(steps);
        let mut all: BTreeMap<String, BTreeMap<String, bool>> = BTreeMap::new();
        for is_called in [true, false] {
            let before: BTreeSet<String> = all.keys().cloned().collect();
            for (at, place) in steps.places.iter().enumerate() {
                let of = steps.firsts.partition_point(|(_, first)| *first <= at);
                let is_it =
                    steps.firsts[..of].last().is_some_and(|(name, _)| called.contains(name) == is_called);
                for own in place.iter().filter(|_| is_it).flat_map(|own| each_of(own)) {
                    if !before.contains(&own) {
                        *all.entry(own).or_default().entry(steps.keys[at].clone()).or_default() |=
                            done.contains(&at);
                    }
                }
            }
        }
        all
    }

    /// Each sentence of which there are steps, with the functions that they are in: `+` before one in which some of them was carried out, and `-` before one in which none was.
    pub fn by_sentence(&self, steps: &Steps) -> BTreeMap<String, String> {
        let done: BTreeSet<usize> = self.numbers(steps).into_iter().collect();
        let mut all: BTreeMap<String, BTreeMap<&str, bool>> = BTreeMap::new();
        for (at, place) in steps.places.iter().enumerate() {
            let of = steps.firsts.partition_point(|(_, first)| *first <= at);
            let Some((name, _)) = steps.firsts[..of].last() else { continue };
            for own in place.iter().flat_map(|own| each_of(own)) {
                *all.entry(own).or_default().entry(name).or_default() |= done.contains(&at);
            }
        }
        let show = |own: BTreeMap<&str, bool>| {
            let own = own.iter().map(|(name, is)| format!("{}{name}", if *is { "+" } else { "-" }));
            own.collect::<Vec<_>>().join(" ")
        };
        all.into_iter().map(|(own, of)| (own, show(of))).collect()
    }

    /// The functions of which something was carried out.
    pub fn functions(&self, steps: &Steps) -> BTreeSet<String> {
        let own = self.0.iter().filter(|(name, (sum, _))| Some(sum) == steps.sums.get(*name));
        own.map(|(name, _)| name.clone()).collect()
    }

    /// The numbers among all steps.
    fn numbers(&self, steps: &Steps) -> Vec<usize> {
        let mut all = Vec::new();
        for (name, first) in &steps.firsts {
            let Some((sum, own)) = self.0.get(name) else { continue };
            if Some(sum) == steps.sums.get(name) {
                all.extend(own.iter().map(|at| first + at).filter(|at| *at < steps.places.len()));
            }
        }
        all
    }

    /// The elements that were read; and the names that a process looked at or a variable followed from, and those that a syntax table asked for.
    pub fn used(&self, steps: &Steps) -> Used {
        let mut all = Used::default();
        for at in self.numbers(steps) {
            let (names, is_table) = &steps.looks[at];
            let to = if *is_table { &mut all.by_tables } else { &mut all.by_steps };
            to.extend(names.iter().cloned());
            all.elements.extend(steps.reads.get(&at).cloned());
            all.values.extend(steps.compares[at].iter().cloned());
        }
        all
    }

    pub fn read(source: &str) -> Result<Carried> {
        let mut own = Carried::default();
        for line in source.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
            let what = || format!("`{line}` is no function with its steps");
            let mut words = line.split(' ');
            let name = words.next().with_context(what)?;
            let sum = u64::from_str_radix(words.next().with_context(what)?, 16).with_context(what)?;
            let numbers = crate::readings::numbers(words.next().with_context(what)?).with_context(what)?;
            own.0.insert(name.into(), (sum, numbers.into_iter().collect()));
        }
        Ok(own)
    }

    pub fn write(&self) -> String {
        let mut out = String::from(
            "# What the examples of this text carry out (`codecs-tests carried`, and not by hand): each function, a sum over its steps, and the numbers of those that some example needs.\n",
        );
        for (name, (sum, own)) in &self.0 {
            out.push_str(&format!("{name} {sum:016x} {}\n", in_runs(own)));
        }
        out
    }
}

/// The names that carried out steps speak of.
#[derive(Clone, Debug, Default)]
pub struct Used {
    pub elements: BTreeSet<String>,
    pub by_steps: BTreeSet<String>,
    pub by_tables: BTreeSet<String>,
    /// The variables with the values for which a case was entered: `1`, and `!=1` for a case that is for all others.
    pub values: BTreeSet<(String, String)>,
}

impl Used {
    /// Whether a case was entered that is for this value of a variable: one that asks for it, or one for all but another value, when the variable has no more than two.
    pub fn is_told(&self, name: &str, value: &str) -> bool {
        let is_other = |own: &str| {
            let other = if value == "0" { "!=1" } else { "!=0" };
            ["0", "1"].contains(&value) && own == other
        };
        self.values.iter().any(|(own, is)| own == name && (is == value || is_other(is)))
    }

    /// Whether anything looks at it.
    pub fn has(&self, name: &str) -> bool {
        self.by_steps.contains(name) || self.by_tables.contains(name)
    }
}

/// `7.4.5/16,30-32` is several sentences.
pub fn each_of(place: &str) -> Vec<String> {
    let Some((section, numbers)) = place.split_once('/') else { return vec![] };
    let all = crate::readings::numbers(numbers).unwrap_or_default();
    all.into_iter().map(|own| format!("{section}/{own}")).collect()
}

/// `1-3,7`
fn in_runs(all: &BTreeSet<usize>) -> String {
    let mut runs: Vec<(usize, usize)> = Vec::new();
    for &own in all {
        match runs.last_mut() {
            Some((_, last)) if *last + 1 == own => *last = own,
            _ => runs.push((own, own)),
        }
    }
    let runs = runs.iter().map(|(a, b)| if a == b { a.to_string() } else { format!("{a}-{b}") });
    runs.collect::<Vec<_>>().join(",")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn number(own: &str) -> Expr {
        Expr::Number(own.into())
    }

    fn name(own: &str) -> Expr {
        Expr::Name(own.into())
    }

    fn set(to: &str, value: Expr, place: &str) -> Stmt {
        let mut own = Stmt::Set(name(to), "=".into(), value);
        own.placed(place);
        own
    }

    fn steps(all: &[(&str, Vec<Stmt>)]) -> Steps {
        let mut own = Steps {
            firsts: vec![],
            sums: BTreeMap::new(),
            places: vec![],
            says: vec![],
            keys: vec![],
            looks: vec![],
            compares: vec![],
            reads: BTreeMap::new(),
            section: "7.1".into(),
            is_process: true,
        };
        for (at, (name, body)) in all.iter().enumerate() {
            own.firsts.push((name.to_string(), own.places.len()));
            own.sums.insert(name.to_string(), at as u64 + 1);
            let first = own.places.len();
            body.iter().for_each(|step| own.step(step));
            own.tell_apart(first);
        }
        own
    }

    /// `if ( wet == value ) { a = 1 } else …`, all of one sentence.
    fn case_of(value: &str, no: Option<Stmt>) -> Stmt {
        let is = Expr::Between("==".into(), Box::new(name("wet")), Box::new(number(value)));
        let yes = Stmt::Block(vec![set("a", number("1"), "7.1/2")]);
        let mut own = Stmt::If(is, Box::new(yes), no.map(Box::new));
        own.placed("7.1/2");
        own
    }

    /// spec 006 FR16, spec 068 FR21: two cases of one sentence can do the same: that somebody was in the one says nothing of the other. Where all of a sentence stands in a function
    /// several times, one of them is enough.
    #[test]
    fn equal_steps_of_a_sentence_are_several() {
        // Each case has its step, all others, its condition and what it does.
        let all = steps(&[("wash", vec![case_of("1", Some(case_of("2", None)))])]);
        assert_eq!(all.places.len(), 8);
        let is_done = |own: &[usize]| !carried(&[("wash", 1, own)]).places(&all).is_empty();
        assert!(is_done(&[0, 1, 2, 3, 4, 5, 6, 7]));
        assert!(!is_done(&[0, 1, 2, 3, 5]), "nobody was in the second case, whose step is that of the first");
        assert!(!is_done(&[1, 4, 5, 6, 7]), "and nobody in the first one");
        let twice = steps(&[("wash", vec![case_of("1", None), case_of("1", None)])]);
        assert_eq!(twice.places.len(), 8);
        // No sentence says what is when it is not so: one that was entered is enough.
        let own = carried(&[("wash", 1, &[0, 2, 3])]);
        assert_eq!(own.places(&twice).len(), 1, "one of the two is enough");
        assert!(carried(&[("wash", 1, &[1, 5])]).places(&twice).is_empty(), "nobody was in either");
    }

    /// spec 006 FR16, spec 068 FR21: a case says for which value of a variable it is, and it was only for those that somebody was in.
    #[test]
    fn cases_are_for_values() {
        let all = steps(&[("wash", vec![case_of("1", Some(case_of("2", None)))])]);
        let told = |own: &[usize], value: &str| carried(&[("wash", 1, own)]).used(&all).is_told("wet", value);
        assert!(told(&[0, 2, 3], "1") && !told(&[0, 2, 3], "2") && !told(&[0, 2, 3], "0"));
        // `wet != 1` is 0 for a flag, and says nothing of 2.
        assert!(told(&[1, 5], "0") && !told(&[1, 5], "2") && !told(&[1, 5], "1"));
        assert!(told(&[1, 4, 6, 7], "2"));
        let of = |source: &str, is_first: bool| {
            let own = crate::columns::expression(source, 1).unwrap();
            let own: Vec<String> =
                compared(&own, is_first).into_iter().map(|(name, is)| name + " " + &is).collect();
            own.join(", ")
        };
        assert_eq!(
            (of("wet", true), of("!wet", true), of("wool[ i ]", false)),
            ("wet !=0".into(), "wet 0".into(), "wool 0".into())
        );
        assert_eq!(of("wet == 1 && ( hay > 0 || wool )", true), "wet 1");
        assert_eq!(of("wet == 1 && hay", false), "", "it can be for either of them");
        assert_eq!(of("wet == 1 || hay != 3", false), "hay 3, wet !=1");
        assert_eq!(of("wet < 1", true), "");
    }

    fn carried(all: &[(&str, u64, &[usize])]) -> Carried {
        Carried(
            all.iter()
                .map(|(name, sum, own)| (name.to_string(), (*sum, own.iter().copied().collect())))
                .collect(),
        )
    }

    /// spec 006 FR16, spec 068 FR21: a sentence is carried out when each of its steps was, in one of the functions that have it: a case that nobody entered leaves its sentence open.
    #[test]
    fn a_sentence_is_carried_out_whole() {
        let mut case = Stmt::If(
            name("wet"),
            Box::new(Stmt::Block(vec![set("a", number("1"), "7.1/2")])),
            Some(Box::new(Stmt::Block(vec![set("a", number("2"), "7.1/3")]))),
        );
        case.placed("7.1/1");
        // The case, all others, its condition, and a step in each.
        let all = steps(&[("wash", vec![case.clone()])]);
        assert_eq!(all.places.len(), 5);
        assert_eq!(all.places[1].as_deref(), Some("7.1/1"), "all others are those of the same sentence");
        let of = |own: &[usize]| carried(&[("wash", 1, own)]).places(&all).into_iter().collect::<Vec<_>>();
        assert_eq!(of(&[0, 2, 3]), ["7.1/2"], "nobody was in the other case");
        assert_eq!(of(&[0, 1, 2, 3, 4]), ["7.1/1", "7.1/2", "7.1/3"]);
        assert!(of(&[]).is_empty());
        // The same sentence in two functions, each of which needs one side of it.
        let both = steps(&[("wash", vec![case.clone()]), ("dry", vec![case])]);
        let own = carried(&[("wash", 1, &[0, 2, 3]), ("dry", 2, &[1, 4])]);
        assert_eq!(own.places(&both).len(), 3);
    }

    /// spec 006 FR16, spec 068 FR21: what was noted of a function says nothing any more when it has other steps, and a file gives back what was written.
    #[test]
    fn notes_are_of_the_steps_that_are() {
        let all = steps(&[("wash", vec![set("a", number("1"), "7.1/2")])]);
        assert_eq!(carried(&[("wash", 1, &[0])]).places(&all).len(), 1);
        assert_eq!(carried(&[("wash", 9, &[0])]).places(&all).len(), 0);
        let own = carried(&[("wash", 9, &[0, 1, 2, 7]), ("dry", 3, &[4])]);
        assert_eq!(Carried::read(&own.write()).unwrap(), own);
        assert!(own.write().contains("wash 0000000000000009 0-2,7\n"));
        assert!(Carried::read("wash 9\n").is_err());
        assert_eq!(each_of("7.1/3,5-6"), ["7.1/3", "7.1/5", "7.1/6"]);
    }

    /// spec 006 FR16, spec 068 FR21: a choice has a number for each of its sides, and only the side that is taken looks at its names.
    #[test]
    fn choices_have_two_sides() {
        let choice = Expr::Choice(Box::new(name("wet")), Box::new(name("Towel")), Box::new(name("Sun")));
        let all = steps(&[("dry", vec![set("a", choice, "7.1/2")])]);
        assert_eq!(all.places.len(), 3);
        let own = carried(&[("dry", 1, &[0, 1])]);
        assert!(own.places(&all).is_empty(), "nobody took the other side");
        let used = own.used(&all);
        assert!(used.has("wet") && used.has("Towel") && !used.has("Sun"));
        assert!(carried(&[("dry", 1, &[0, 1, 2])]).used(&all).has("Sun"));
    }
}
