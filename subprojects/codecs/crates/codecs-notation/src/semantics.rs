//! What the semantics of H.264 say beside its syntax tables, sentence by sentence and by their wording: the value of an element that is not there, and between
//! which numbers one stays. The first is done where the element would be read, and the second is asked behind it, by whoever checks a stream.

use std::collections::{BTreeMap, BTreeSet};

use crate::markdown::{Kind, Section, Units};
use crate::processes::meaning::{between, meaning};
use crate::readings::Readings;
use crate::signs::Sign;
use crate::tree::{Expr, Function, Stmt};
use crate::words::cursor::{Reader, section};
use crate::words::phrases::NONE;
use crate::words::{self, Condition, Paragraph};

/// What one sentence says of elements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Says {
    /// Each has this value where it is not there, or where something else holds.
    Inferred { elements: Vec<Expr>, when: Option<Expr>, value: Expr },
    /// Streams keep to this about an element, when something else holds.
    Asked { element: Expr, when: Option<Expr>, what: Expr },
}

/// A sentence that was read, by its section, its unit there and its number in that: what is counted as one sentence can have two, `… to be equal to 0. a shall be …`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Said {
    pub section: String,
    pub unit: usize,
    pub sentence: usize,
    pub says: Says,
}

impl Said {
    /// Whether the elements that it gives a value have no index: then this can be done in a table that calls that of the elements.
    pub fn is_of_names(&self) -> bool {
        matches!(&self.says, Says::Inferred { elements, .. } if elements.iter().all(|own| matches!(own, Expr::Name(_))))
    }

    /// The elements that it is about.
    pub fn elements(&self) -> Vec<&str> {
        match &self.says {
            Says::Inferred { elements, .. } => elements.iter().filter_map(Expr::base).collect(),
            Says::Asked { element, .. } => element.base().into_iter().collect(),
        }
    }
}

impl Reader<'_> {
    /// `The value of x`, `x`, or several.
    fn elements(&mut self) -> Option<Vec<Expr>> {
        self.one_of(&["the|The values|value of? the?", "the|The"]);
        let mut all = vec![self.place()?];
        while let Some(more) = self.attempt(|own| {
            own.one_of(&[", and", ",", "and"])?;
            own.place()
        }) {
            all.push(more);
        }
        // `the x syntax element`, `x value`
        self.takes("syntax element|elements");
        self.takes("value|values");
        Some(all)
    }

    /// `equal to 5`, `in the range of 0 to 5, inclusive`, `greater than 0`, for this element.
    fn limit(&mut self, element: &Expr) -> Option<Expr> {
        if self.takes("in the range of|from").is_some() {
            let least = self.expression()?;
            self.takes("to")?;
            self.takes("+");
            let most = self.expression()?;
            self.takes(", inclusive");
            let (least, most) = (between(">=", element.clone(), least), between("<=", element.clone(), most));
            return Some(between("&&", least, most));
        }
        let mark = self.comparison()?.1;
        self.takes("the value of");
        let first = between(mark, element.clone(), self.expression()?);
        let mut all = first;
        while let Some(more) = self.attempt(|own| {
            own.one_of(&[", or", ",", "or"])?;
            own.expression()
        }) {
            all = between(if mark == "!=" { "&&" } else { "||" }, all, between(mark, element.clone(), more));
        }
        Some(all)
    }

    /// The condition before a comma, as far as it is one about elements and variables.
    fn before_comma(&mut self) -> Option<Expr> {
        let own: Condition = self.condition()?;
        self.takes(",");
        meaning(&own).ok()
    }

    /// `subject` is the element that the paragraph is about.
    fn says(&mut self, subject: Option<&Expr>) -> Option<Says> {
        let mut when = None;
        let mut elements = Vec::new();
        if self.takes("When").is_some() {
            // `When x is not present …, it …`
            let absent = self.attempt(|own| {
                let is_this = own.takes("this syntax element").is_some();
                let one = if is_this { vec![subject?.clone()] } else { own.elements()? };
                own.takes("is|are not present")?;
                let end = own.find(&[","]).or_else(|| own.find(&["it shall", "the value"]))?;
                own.at = end;
                own.takes(",");
                Some(one)
            });
            match absent {
                Some(own) => elements = own,
                None => {
                    // `When c and x is not present, x …`
                    let both = self.attempt(|own| {
                        let comma = (own.at..own.signs.len()).find(|&at| own.is_at(at, "not present ,"))?;
                        let from = (own.at..comma).rev().find(|&at| own.signs[at].text == "and")?;
                        let condition = words::condition(&own.signs[own.at..from], own.phrases).ok()?;
                        own.at = from + 1;
                        let one = own.elements()?;
                        own.takes("is|are not present ,")?;
                        Some((meaning(&condition).ok()?, one))
                    });
                    match both {
                        Some((own, one)) => (when, elements) = (Some(own), one),
                        None => when = Some(self.before_comma()?),
                    }
                }
            }
        }
        if !elements.is_empty() {
            let is_it = self.takes("it|its|they value?").is_some();
            let again = if is_it { None } else { Some(self.elements()?) };
            // When the first of several is not there, none is.
            if let Some(all) = again {
                all.starts_with(&elements).then_some(())?;
                elements = all;
            }
        } else {
            elements = self.elements()?;
        }
        if self.takes("shall|is|are be? inferred").is_some() {
            self.takes("as|to be? equal? to?")?;
            self.takes("the value of");
            let value = self.expression()?;
            self.is_over()?;
            return Some(Says::Inferred { elements, when, value });
        }
        self.takes("shall")?;
        let [element] = &elements[..] else { return None };
        let what = if self.takes("not be").is_some() {
            Expr::Before("!".into(), Box::new(Expr::Paren(Box::new(self.limit(element)?))))
        } else {
            self.takes("be")?;
            self.limit(element)?
        };
        self.is_over()?;
        Some(Says::Asked { element: element.clone(), when, what })
    }

    /// A sentence by which some elements mean what others do: which one is like which, and the section that explains those, when the sentence names another one than
    /// its own. What the names were changed for, `l0` for `l1`, they have already.
    #[allow(clippy::type_complexity)]
    fn alike(&mut self) -> Option<(Vec<(Expr, Expr)>, Option<String>)> {
        let own = self.elements()?;
        self.takes("has|have the same semantics as")?;
        let place = |own: &mut Self| {
            own.takes("specified? in")?;
            let number = section(own.next()?)?;
            own.at += 1;
            Some(number)
        };
        let (other, from) = match self.attempt(place) {
            Some(from) => (own.clone(), Some(from)),
            // As many as there are of the first ones: `respectively` is none.
            None => {
                self.takes("the|The");
                let mut all = vec![self.place()?];
                while all.len() < own.len() {
                    self.one_of(&[", and", ",", "and"])?;
                    all.push(self.place()?);
                }
                (all, self.attempt(place))
            }
        };
        self.takes(", respectively");
        if self.takes(", with").is_some() {
            self.at = self.end(self.at);
        }
        self.is_over()?;
        // `a[ i ]` is as `b`: with all of its places.
        let depth = |own: &Expr| std::iter::successors(Some(own), |own| inside(own)).count();
        let pair = |(own, other): (Expr, Expr)| {
            let more = depth(&own).checked_sub(depth(&other))?;
            let own = (0..more).try_fold(own, |own, _| inside(&own).cloned())?;
            Some((own, other))
        };
        (own.len() == other.len()).then_some(())?;
        Some((own.into_iter().zip(other).map(pair).collect::<Option<_>>()?, from))
    }

    /// The end of a sentence, before which something for people can stand in parentheses.
    fn is_over(&mut self) -> Option<()> {
        // `… for RefPicList0[ i ]`: it counts by the same index.
        self.attempt(|own| {
            own.takes("for")?;
            own.place()
        });
        self.aside();
        (self.at == self.signs.len() || self.is(".")).then_some(())
    }
}

/// The sentences of a unit, each up to its point.
pub fn sentences(signs: &[Sign]) -> Vec<&[Sign]> {
    let own = Reader { signs, at: 0, phrases: &NONE };
    let mut all = Vec::new();
    let mut at = 0;
    while at < signs.len() {
        let end = (own.end(at) + 1).min(signs.len());
        all.push(&signs[at..end]);
        at = end;
    }
    all
}

/// The array of a place, `a[ 1 ]` of `a[ 1 ][ i ]`.
fn inside(own: &Expr) -> Option<&Expr> {
    if let Expr::At(array, _) = own { Some(array) } else { None }
}

/// Whether a place is this one or lies in it.
fn lies_in(own: &Expr, place: &Expr) -> bool {
    std::iter::successors(Some(own), |own| inside(own)).any(|own| own == place)
}

impl Says {
    /// The same of the elements that are as these.
    fn of_those(&self, pairs: &[(Expr, Expr)]) -> Option<Says> {
        let is_one = |own: &Expr| pairs.iter().any(|(_, other)| lies_in(own, other));
        let of = |own: &Expr| {
            let mut own = own.clone();
            own.each(&mut |one| {
                if let Some((new, _)) = pairs.iter().find(|(_, other)| *one == *other) {
                    *one = new.clone();
                }
            });
            own
        };
        Some(match self {
            Says::Inferred { elements, when, value } => {
                let elements: Vec<Expr> = elements.iter().filter(|own| is_one(own)).map(of).collect();
                (!elements.is_empty()).then_some(())?;
                Says::Inferred { elements, when: when.as_ref().map(of), value: of(value) }
            }
            Says::Asked { element, when, what } => {
                is_one(element).then_some(())?;
                Says::Asked { element: of(element), when: when.as_ref().map(of), what: of(what) }
            }
        })
    }
}

/// A sentence by which elements are as others: where it stands, its pairs, and the section that explains the others.
type Alike = (String, usize, usize, Vec<(Expr, Expr)>, String);

/// What the sentences of these sections say of the elements of their syntax.
pub fn read(sections: &[Section], readings: &Readings, is_semantics: &dyn Fn(&str) -> bool) -> Vec<Said> {
    let mut all = Vec::new();
    let mut alike: Vec<Alike> = Vec::new();
    for section in sections.iter().filter(|own| is_semantics(&own.number)) {
        for block in section.blocks.iter().filter(|own| own.kind == Kind::Prose) {
            let mut subject = None;
            for (unit, own) in block.units.iter().flat_map(Units::numbered) {
                let Ok(own) = Paragraph::cut(own, block.line) else { continue };
                let signs = readings.reworded(own.signs());
                subject = subject.or_else(|| Reader::new(&signs).place());
                for (sentence, signs) in sentences(&signs).into_iter().enumerate() {
                    if let Some((pairs, from)) = (Reader { signs, at: 0, phrases: &NONE }.alike()) {
                        let from = from.unwrap_or_else(|| section.number.clone());
                        alike.push((section.number.clone(), unit, sentence, pairs, from));
                        continue;
                    }
                    let says = Reader { signs, at: 0, phrases: &NONE }.says(subject.as_ref());
                    all.extend(says.map(|says| Said {
                        section: section.number.clone(),
                        unit,
                        sentence,
                        says,
                    }));
                }
            }
        }
    }
    let own = readings.inferred().iter().filter(|(section, ..)| is_semantics(section));
    all.extend(own.map(|(section, unit, element, value)| Said {
        section: section.clone(),
        unit: *unit,
        sentence: 0,
        says: Says::Inferred { elements: vec![element.clone()], when: None, value: value.clone() },
    }));
    // One can be as another that is as a third.
    for _ in 0..2 {
        for (section, unit, sentence, pairs, from) in &alike {
            let of = all
                .iter()
                .filter(|own: &&Said| own.section == *from && (&own.section, own.unit) != (section, *unit));
            let new: Vec<Said> = of
                .filter_map(|own| {
                    let says = own.says.of_those(pairs)?;
                    Some(Said { section: section.clone(), unit: *unit, sentence: *sentence, says })
                })
                .collect();
            for own in new {
                if !all.contains(&own) {
                    all.push(own);
                }
            }
        }
    }
    all
}

/// The elements that each function reads, itself or by those that it calls.
pub type Elements = BTreeMap<String, BTreeSet<String>>;

/// The elements of all functions.
pub fn elements(functions: &[&Function]) -> Elements {
    let mut all: Elements = BTreeMap::new();
    loop {
        let mut next = all.clone();
        for own in functions {
            let mut read = BTreeSet::new();
            own.body.iter().for_each(|step| {
                step.walk(&mut |one| match one {
                    Stmt::Read(to, _) => read.extend(to.base().map(str::to_string)),
                    Stmt::Do(Expr::Call(name, _)) => {
                        read.extend(all.get(name).into_iter().flatten().cloned())
                    }
                    _ => {}
                });
            });
            next.insert(own.name.clone(), read);
        }
        if next == all {
            return all;
        }
        all = next;
    }
}

/// Whether a statement reads an element, or calls a function that does. Of `a[ 0 ]` this is not said by one that reads `a[ 1 ]`.
fn reads(step: &Stmt, element: &Expr, all: &Elements) -> bool {
    let Some(name) = element.base() else { return false };
    let mut is_it = false;
    step.walk(&mut |own| {
        is_it |= match own {
            Stmt::Read(to, _) => to.base() == Some(name) && !is_another(to, element),
            Stmt::Do(Expr::Call(called, _)) => all.get(called).is_some_and(|own| own.contains(name)),
            _ => false,
        }
    });
    is_it
}

/// Whether two places of an array have different numbers in one of their indices, from the first one on.
fn is_another(a: &Expr, b: &Expr) -> bool {
    let indices = |own: &Expr| {
        let mut all = Vec::new();
        let mut own = own.clone();
        while let Expr::At(array, index) = own {
            all.insert(0, *index);
            own = *array;
        }
        all
    };
    let (a, b) = (indices(a), indices(b));
    a.iter().zip(&b).any(|own| matches!(own, (Expr::Number(a), Expr::Number(b)) if a != b))
}

/// The body of a statement as a list, which a single one becomes.
fn list(own: &mut Box<Stmt>) -> &mut Vec<Stmt> {
    if !matches!(**own, Stmt::Block(_)) {
        let step = std::mem::replace(&mut **own, Stmt::Break);
        **own = Stmt::Block(vec![step]);
    }
    match &mut **own {
        Stmt::Block(all) => all,
        _ => unreachable!("it is a block now"),
    }
}

/// Give an element its value before the first case that reads it, when there is one. In a loop it has one for each turn, and what is counted by a loop inside of the
/// case is so here as well. False when it is always there.
fn before_its_case(
    steps: &mut Vec<Stmt>,
    element: &Expr,
    set: &Stmt,
    asked: &[String],
    all: &Elements,
) -> bool {
    let Some(at) = steps.iter().position(|step| reads(step, element, all)) else { return false };
    let is_asked_inside = asked
        .iter()
        .any(|own| Some(&**own) != element.base() && reads(&steps[at], &Expr::Name(own.clone()), all));
    match &mut steps[at] {
        // What the value depends on is read in there, too: only behind that is it known.
        Stmt::If(_, yes, no) if is_asked_inside => {
            let branch = if reads(yes, element, all) { Some(yes) } else { no.as_mut() };
            branch.is_some_and(|own| before_its_case(list(own), element, set, asked, all))
        }
        Stmt::If(..) => {
            let own =
                loops(&steps[at], element, all).into_iter().rev().fold(set.clone(), |own, one| match one {
                    Stmt::For(first, condition, next, _) => Stmt::For(first, condition, next, Box::new(own)),
                    _ => own,
                });
            steps.insert(at, own);
            true
        }
        Stmt::For(.., body) | Stmt::While(_, body) | Stmt::DoWhile(body, _) => {
            before_its_case(list(body), element, set, asked, all)
        }
        Stmt::Block(inside) => before_its_case(inside, element, set, asked, all),
        _ => false,
    }
}

/// The loops inside of a statement that count what an element has as an index, from the outermost on.
fn loops(step: &Stmt, element: &Expr, all: &Elements) -> Vec<Stmt> {
    let mut found = Vec::new();
    step.walk(&mut |own| {
        if matches!(own, Stmt::For(..)) && reads(own, element, all) {
            found.push(own.clone());
        }
    });
    found
}

/// The names that an expression looks at.
fn names(own: &Expr) -> Vec<String> {
    let mut all = Vec::new();
    own.walk(&mut |one| {
        if let Expr::Name(name) = one {
            all.push(name.clone());
        }
    });
    all
}

/// Have a function do what is said of the elements that it reads, or that those do which it calls. Gives the numbers of what was done.
pub fn put(function: &mut Function, said: &[&Said], all: &Elements) -> Vec<usize> {
    let mut done = Vec::new();
    for (number, own) in said.iter().enumerate() {
        let Says::Inferred { elements, when, value } = &own.says else { continue };
        let mut is_done = false;
        for element in elements {
            let mut set = Stmt::Set(element.clone(), "=".into(), value.clone());
            set.placed(&format!("{}/{}", own.section, own.unit));
            let set = match when {
                Some(when) => Stmt::If(when.clone(), Box::new(Stmt::Block(vec![set])), None),
                None => set,
            };
            let asked = when.as_ref().map(names).unwrap_or_default();
            is_done |= before_its_case(&mut function.body, element, &set, &asked, all);
        }
        if is_done {
            done.push(number);
        }
    }
    done
}

/// Whether steps give a name its value in every case.
fn is_sure(steps: &[Stmt], name: &str, sure: &Elements) -> bool {
    steps.iter().any(|own| match own {
        Stmt::Read(Expr::Name(to), _) | Stmt::Set(Expr::Name(to), ..) => to == name,
        Stmt::Do(Expr::Call(called, _)) => sure.get(called).is_some_and(|own| own.contains(name)),
        Stmt::Block(all) => is_sure(all, name, sure),
        Stmt::If(_, yes, Some(no)) => {
            is_sure(std::slice::from_ref(&**yes), name, sure)
                && is_sure(std::slice::from_ref(&**no), name, sure)
        }
        Stmt::DoWhile(body, _) => is_sure(std::slice::from_ref(&**body), name, sure),
        _ => false,
    })
}

/// Have functions forget the elements that they do not read in every case, before they begin: an element that is not there has the value that the text infers, or none.
pub fn forget(functions: &mut [&mut Function], elements: &Elements) {
    let mut sure: Elements = BTreeMap::new();
    loop {
        let mut next: Elements = BTreeMap::new();
        for own in functions.iter() {
            let read = elements.get(&own.name).into_iter().flatten();
            let all = read.filter(|name| is_sure(&own.body, name, &sure)).cloned().collect();
            next.insert(own.name.clone(), all);
        }
        if next == sure {
            break;
        }
        sure = next;
    }
    for own in functions {
        let read = elements.get(&own.name).into_iter().flatten();
        let open: Vec<Stmt> = read
            .filter(|name| !sure[&own.name].contains(*name))
            .map(|name| Stmt::Forget(Expr::Name(name.clone())))
            .collect();
        own.body.splice(0..0, open);
    }
}

/// Have a function ask what is said of its elements, each as soon as all is there that it looks at, and in the case alone where the element is read. Gives the numbers of
/// what is asked here.
pub fn ask(function: &mut Function, said: &[&Said]) -> Vec<usize> {
    let mut done = Vec::new();
    for (number, own) in said.iter().enumerate() {
        let Says::Asked { element, when, what } = &own.says else { continue };
        let Some(name) = element.base() else { continue };
        // With the indices that the element has where it is read.
        let step = |read: &Expr| {
            let of = |own: &Expr| with_place(own, element, read);
            let mut steps = vec![Stmt::Require(of(what))];
            if let Some(when) = when {
                steps = vec![Stmt::If(of(when), Box::new(Stmt::Block(steps)), None)];
            }
            Stmt::Said(format!("{}/{}", own.section, own.unit), steps)
        };
        let names: Vec<String> =
            when.iter().chain([what]).flat_map(names).filter(|own| own != name).collect();
        let mut known: BTreeSet<String> = function.parameters.iter().cloned().collect();
        if behind_all(&mut function.body, element, &names, &mut known, &step) {
            done.push(number);
        }
    }
    done
}

/// Put a question behind each place where an element is read; or, where something that it looks at is there only later, behind the last of these in the same list. What is
/// `known` before has the value that is meant, and what is done with it later changes nothing: `CurrMbAddr` goes on by the run that is asked about. Gives whether the element
/// is read at all.
fn behind_all(
    steps: &mut Vec<Stmt>,
    element: &Expr,
    names: &[String],
    known: &mut BTreeSet<String>,
    asks: &dyn Fn(&Expr) -> Stmt,
) -> bool {
    let (mut is_there, mut at) = (false, 0);
    while at < steps.len() {
        let new = given(&steps[at]);
        let read = match &steps[at] {
            Stmt::Read(to, _) if is_same_place(to, element) => Some(to.clone()),
            _ => None,
        };
        if let Some(read) = read {
            let later = (at + 1..steps.len())
                .rev()
                .find(|&at| given(&steps[at]).iter().any(|own| names.contains(own) && !known.contains(own)));
            steps.insert(later.unwrap_or(at) + 1, asks(&read));
            is_there = true;
            at += 1;
        } else {
            is_there |= match &mut steps[at] {
                Stmt::Block(inside) => behind_all(inside, element, names, &mut known.clone(), asks),
                Stmt::If(_, yes, no) => {
                    let own = |one: &mut Box<Stmt>| {
                        one.is_reading(element)
                            && behind_all(list(one), element, names, &mut known.clone(), asks)
                    };
                    own(yes) | no.as_mut().is_some_and(own)
                }
                Stmt::For(.., body) | Stmt::While(_, body) | Stmt::DoWhile(body, _) => {
                    body.is_reading(element)
                        && behind_all(list(body), element, names, &mut known.clone(), asks)
                }
                _ => false,
            };
        }
        known.extend(new);
        at += 1;
    }
    is_there
}

/// What a sentence says of `x[ i ]`, for the place where that is read: of `x[ iGroup ]`.
fn with_place(own: &Expr, said: &Expr, read: &Expr) -> Expr {
    let mut places = Vec::new();
    let (mut a, mut b) = (said, read);
    while let (Expr::At(x, i), Expr::At(y, j)) = (a, b) {
        if let Expr::Name(name) = &**i {
            places.push((name.as_str(), &**j));
        }
        (a, b) = (x, y);
    }
    let mut out = own.clone();
    out.rename(&|name| places.iter().find(|(own, _)| *own == name).map(|(_, to)| (*to).clone()));
    out
}

/// Whether what is read is what a sentence speaks of: `x[ 0 ]` is no `x[ 1 ]`, and any `x[ i ]`.
fn is_same_place(read: &Expr, said: &Expr) -> bool {
    match (read, said) {
        (Expr::At(a, i), Expr::At(b, j)) => {
            is_same_place(a, b) && !matches!((&**i, &**j), (Expr::Number(i), Expr::Number(j)) if i != j)
        }
        (Expr::Name(a), Expr::Name(b)) => a == b,
        _ => false,
    }
}

impl Stmt {
    /// Whether something in it reads this element.
    fn is_reading(&self, element: &Expr) -> bool {
        let mut is_it = false;
        self.walk(&mut |own| is_it |= matches!(own, Stmt::Read(to, _) if to.base() == element.base()));
        is_it
    }
}

/// The names that a statement gives a value.
fn given(step: &Stmt) -> BTreeSet<String> {
    let mut all = BTreeSet::new();
    step.walk(&mut |own| match own {
        Stmt::Read(to, _) | Stmt::Set(to, ..) | Stmt::Copy(to, _) => {
            all.extend(to.base().map(str::to_string))
        }
        Stmt::Invoke(_, _, outputs) => {
            all.extend(outputs.iter().filter_map(|own| own.to.base()).map(str::to_string));
        }
        _ => {}
    });
    all
}

/// The names that a statement looks at in every case, and those that it looks at in some alone. What its own loops count with is none, and neither is what it gives a
/// value first.
fn looked_at(step: &Stmt) -> (BTreeSet<String>, BTreeSet<String>) {
    fn look(
        step: &Stmt,
        always: bool,
        own: &mut BTreeSet<String>,
        all: &mut (BTreeSet<String>, BTreeSet<String>),
    ) {
        let mut take = |of: &Expr, own: &BTreeSet<String>| {
            let new = names(of).into_iter().filter(|name| !own.contains(name));
            if always { all.0.extend(new) } else { all.1.extend(new) }
        };
        match step {
            Stmt::Set(to, mark, from) => {
                take(from, own);
                match to {
                    Expr::Name(name) if mark == "=" => {
                        own.insert(name.clone());
                    }
                    // `a[ i ]` looks at `i`.
                    Expr::At(_, index) => take(index, own),
                    to => take(to, own),
                }
            }
            Stmt::If(condition, yes, no) => {
                take(condition, own);
                look(yes, false, &mut own.clone(), all);
                no.iter().for_each(|no| look(no, false, &mut own.clone(), all));
            }
            Stmt::For(first, condition, next, body) => {
                first.iter().for_each(|step| look(step, always, own, all));
                let mut take = |of: &Expr, own: &BTreeSet<String>| {
                    let new = names(of).into_iter().filter(|name| !own.contains(name));
                    if always { all.0.extend(new) } else { all.1.extend(new) }
                };
                take(condition, own);
                next.iter().for_each(|step| look(step, always, own, all));
                look(body, always, own, all);
            }
            Stmt::Block(steps) | Stmt::Said(_, steps) => {
                steps.iter().for_each(|step| look(step, always, own, all))
            }
            other => {
                other.expressions().into_iter().for_each(|of| take(of, own));
                other.walk(&mut |one| {
                    if !std::ptr::eq(one, other) {
                        one.expressions().into_iter().for_each(|of| take(of, own));
                    }
                });
            }
        }
    }
    let mut all = Default::default();
    look(step, true, &mut BTreeSet::new(), &mut all);
    all
}

/// Have a function calculate what follows from what it reads, each as soon as all is there that it looks at. What follows from an element that is read in one case alone,
/// and that has no value otherwise, is calculated in that case, and what has the number of a loop as an index in that loop.
pub fn follow(function: &mut Function, steps: &[Stmt]) {
    for step in steps {
        after(&mut function.body, step, &looked_at(step));
    }
}

fn after(all: &mut Vec<Stmt>, step: &Stmt, names: &(BTreeSet<String>, BTreeSet<String>)) {
    let (always, sometimes) = names;
    let has = |name: &String| always.contains(name) || sometimes.contains(name);
    let needs = |own: &Stmt| given(own).into_iter().any(|own| has(&own));
    let Some(at) = all.iter().rposition(needs) else {
        all.insert(0, step.clone());
        return;
    };
    // What this one gives that nothing before it does, and not in each of its cases.
    let own: BTreeSet<String> = given(&all[at]).into_iter().filter(|name| always.contains(name)).collect();
    let is_open = |name: &String| {
        !all[..at].iter().any(|own| given(own).contains(name))
            && !is_sure(std::slice::from_ref(&all[at]), name, &Elements::new())
    };
    let is_open = own.iter().any(is_open);
    match &mut all[at] {
        Stmt::If(_, yes, no) if is_open => {
            for branch in std::iter::once(yes).chain(no) {
                if needs(branch) {
                    after(list(branch), step, names);
                }
            }
        }
        Stmt::For(Some(first), _, _, body) if given(first).iter().any(has) && needs(body) => {
            after(list(body), step, names);
        }
        _ => all.insert(at + 1, step.clone()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse;
    use crate::readings::steps;
    use crate::signs::{Form, Piece};
    use crate::tree::Item;

    fn says(source: &str) -> Option<Says> {
        let signs = Piece::cut(source, Form::Words, 1).unwrap().signs;
        let mut reader = Reader { signs: &signs, at: 0, phrases: &NONE };
        reader.says(None)
    }

    fn signs(own: &[Stmt]) -> String {
        let mut signs = Vec::new();
        own.iter().for_each(|step| step.signs(&mut signs));
        signs.join(" ")
    }

    fn functions(table: &str) -> Vec<Function> {
        let items = parse::items(&Piece::cut(table, Form::Table, 1).unwrap().signs).unwrap();
        let own = items.into_iter().map(|item| match item {
            Item::Function(own) => own,
            _ => panic!("a function"),
        });
        own.collect()
    }

    fn said(source: &str) -> Said {
        let says = says(source).unwrap_or_else(|| panic!("{source}"));
        Said { section: "7".into(), unit: 1, sentence: 0, says }
    }

    const BARN: &str = "| barn( ) { | **Type**\n|   if ( Big ) {\n|     @@lamb | u(1)\n|     if ( lamb )\n|       @@wool | u(1)\n|   }\n\
        |   for ( i = 0; i < 2; i++ ) {\n|     @@goat | u(1)\n|     if ( goat )\n|       for ( j = 0; j < 3; j++ )\n|         @@horn[ i ][ j ] | u(1)\n|   }\n| }\n";

    /// spec 068 FR9, FR21: a value for an element that is not there is given before the first case that reads it, and one for a case behind what the case asks.
    #[test]
    fn missing_elements_have_values() {
        let mut own = functions(BARN).remove(0);
        let all = [
            said("When wool is not present in this barn, wool is inferred to be 7."),
            said("When goat is equal to 0, horn[ i ][ j ] is inferred to be i + j."),
        ];
        let known = elements(&[&own.clone()]);
        assert_eq!(put(&mut own, &all.each_ref(), &known), [0, 1]);
        let own = signs(&own.body);
        assert!(own.starts_with("wool = 7 if ( Big )"), "{own}");
        assert!(
            own.contains(
                "for ( j = 0 ; j < 3 ; j ++ ) if ( goat == 0 ) { horn [ i ] [ j ] = i + j } if ( goat )"
            ),
            "{own}"
        );
    }

    /// spec 068 FR9, FR21: an element of a function that is called in one case alone has its value before that case, too.
    #[test]
    fn elements_of_others_have_values() {
        let table = "| farm( ) { | **Type**\n|   @@big | u(1)\n|   if ( big )\n|     barn( )\n| }\n| barn( ) { | **Type**\n|   @@lamb | u(1)\n| }\n";
        let mut own = functions(table);
        let known = elements(&own.iter().collect::<Vec<_>>());
        let all = [said("When lamb is not present here, lamb is inferred to be 3.")];
        assert_eq!(put(&mut own[0], &all.each_ref(), &known), [0]);
        assert_eq!(signs(&own[0].body), "@big u ( 1 ) lamb = 3 if ( big ) barn ( )");
        assert!(put(&mut own[1], &all.each_ref(), &known).is_empty());
        // `a[ 1 ]` has its value where that is read, and not where `a[ 0 ]` is.
        let table = "| pens( ) { | **Type**\n|   if ( big )\n|     @@lamb[ 0 ] | u(1)\n|   if ( small )\n|     @@lamb[ 1 ] | u(1)\n| }\n";
        let mut own = functions(table);
        let known = elements(&own.iter().collect::<Vec<_>>());
        let all = [said("When lamb[ 1 ] is not present here, lamb[ 1 ] is inferred to be 3.")];
        assert_eq!(put(&mut own[0], &all.each_ref(), &known), [0]);
        assert!(signs(&own[0].body).contains("lamb [ 1 ] = 3 if ( small )"), "{}", signs(&own[0].body));
    }

    /// spec 068 FR9, FR21: what follows from elements is calculated as soon as all of them are read, and in the case where one alone is.
    #[test]
    fn values_follow_from_elements() {
        let of = |source: &str| {
            let mut own = functions(BARN).remove(0);
            follow(&mut own, &steps(source, 1).unwrap());
            signs(&own.body)
        };
        assert!(of("Warm = 2 * lamb + Big\n").contains("@lamb u ( 1 ) Warm = 2 * lamb + Big if ( lamb )"));
        assert!(of("Size = 0\nSize += goat\n").starts_with("Size = 0 if ( Big )"));
        assert!(of("Size = 0\nSize += goat\n").ends_with("} Size += goat"));
        assert!(of("Warm = 1\nCosy = Warm + 1\n").starts_with("Warm = 1 Cosy = Warm + 1"));
    }

    /// spec 068 FR6, FR21: what is asked of an element stands behind it, in its case and in its loop, and behind what it is compared with where that comes later.
    #[test]
    fn elements_are_asked() {
        let of = |source: &str| {
            let mut own = functions(BARN).remove(0);
            let said = said(source);
            (ask(&mut own, &[&said]).len(), signs(&own.body))
        };
        let (count, own) = of("wool shall not be equal to 0.");
        assert!(
            count == 1 && own.contains("if ( lamb ) { @wool u ( 1 ) said 7/1 { require ! ( wool == 0 ) } }"),
            "{own}"
        );
        let (_, own) = of("lamb shall be equal to goat.");
        assert!(own.contains("@lamb u ( 1 ) said 7/1 { require lamb == goat }"), "{own}");
        let (_, own) = of("horn[ x ][ y ] shall be equal to 1.");
        assert!(
            own.contains("@horn [ i ] [ j ] u ( 1 ) said 7/1 { require horn [ i ] [ j ] == 1 }"),
            "{own}"
        );
        assert_eq!(of("hay shall be equal to 1.").0, 0);
    }

    /// spec 068 FR6, FR21: what is asked is asked with the values that are there when the element is read: a loop behind it that goes on with one of them doesn't change the question
    /// (H.264 §7.4.4, `mb_skip_run`).
    #[test]
    fn elements_are_asked_with_what_was_there() {
        let mut own = functions(
            "| barn( ) { | **Type**\n|   Stall = 0\n|   @@wool | u(1)\n|   for ( i = 0; i < wool; i++ )\n|     Stall = Stall + 1\n|   @@lamb | u(1)\n| }\n",
        )
        .remove(0);
        assert_eq!(ask(&mut own, &[&said("wool shall be less than 9 - Stall.")]).len(), 1);
        assert_eq!(ask(&mut own, &[&said("wool shall not be equal to lamb.")]).len(), 1);
        let own = signs(&own.body);
        assert!(own.contains("@wool u ( 1 ) said 7/1 { require wool < 9 - Stall } for"), "{own}");
        // What is read later has no value before that.
        assert!(own.ends_with("@lamb u ( 1 ) said 7/1 { require ! ( wool == lamb ) }"), "{own}");
    }

    /// spec 068 FR9, FR21: what is said of an element holds for one that has the same semantics, with its own names, whether these stand in another section or in the same.
    #[test]
    fn elements_are_as_others() {
        let block = |source: &str| {
            let own = |(at, one): (usize, &str)| Units::of(at + 1, vec![one.to_string()]);
            let blocks = source.lines().enumerate().map(|one| crate::markdown::Block {
                kind: Kind::Prose,
                source: format!("{}\n", one.1),
                units: Some(own(one)),
                line: 1,
                depth: 0,
            });
            blocks.collect::<Vec<_>>()
        };
        let section = |number: &str, source: &str| Section {
            number: number.into(),
            title: String::new(),
            file: "",
            blocks: block(source),
        };
        let sections = [
            section(
                "7.1",
                "wool[ 0 ][ i ] shall be greater than 3.\nWhen lamb[ 0 ] is equal to 0, wool[ 0 ][ i ] shall be inferred to be equal to 5.\nlamb[ 1 ], wool[ 1 ] have the same semantics as lamb[ 0 ], wool[ 0 ], respectively, with w0, list 0 replaced by w1, list 1, respectively.",
            ),
            section("7.2", "wool has the same semantics as specified in [section 7.1]."),
        ];
        let all = read(&sections, &Readings::default(), &|_| true);
        let of = |own: &Said| {
            let mut signs = Vec::new();
            match &own.says {
                Says::Asked { what, .. } => what.signs(&mut signs),
                Says::Inferred { elements, when, value } => {
                    elements.iter().chain(when).chain([value]).for_each(|own| own.signs(&mut signs));
                }
            }
            format!("{}/{} {}", own.section, own.unit, signs.join(" "))
        };
        let own: Vec<String> = all.iter().map(of).collect();
        assert_eq!(
            own[2..4],
            ["7.1/3 wool [ 1 ] [ i ] > 3", "7.1/3 wool [ 1 ] [ i ] lamb [ 1 ] == 0 5"],
            "{own:?}"
        );
        assert!(own.contains(&"7.2/1 wool [ 1 ] [ i ] > 3".to_string()), "{own:?}");
    }

    /// spec 068 FR6, FR21: between which numbers an element stays, and that a sentence about more than that is not taken for one.
    #[test]
    fn elements_have_limits() {
        let what = |source: &str| match says(source) {
            Some(Says::Asked { what, when, .. }) => {
                let signs = |own: &Expr| {
                    let mut signs = Vec::new();
                    own.signs(&mut signs);
                    signs.join(" ")
                };
                when.iter().map(|own| format!("{} -> ", signs(own))).collect::<String>() + &signs(&what)
            }
            _ => "nothing".into(),
        };
        assert_eq!(
            what("The value of wool shall be in the range of 0 to 5, inclusive."),
            "wool >= 0 && wool <= 5"
        );
        assert_eq!(what("wool shall not be equal to 3 or 4."), "! ( wool == 3 || wool == 4 )");
        assert_eq!(what("When Big is equal to 1, wool shall be equal to 2."), "Big == 1 -> wool == 2");
        assert_eq!(what("wool shall be equal to 0 for all other barns."), "nothing");
    }
}
