//! The sentences of processes: what is given a value, what is invoked, and under which condition.

use anyhow::{Result, bail, ensure};

use crate::parse;
use crate::signs::Sign;
use crate::tree::Expr;
use crate::words::cursor::Reader;
use crate::words::phrases::{HEAD, NOTHING, Phrases, REQUIRES, WRITTEN};
use crate::words::{
    Clause, Condition, Input, Invoke, MULTIPLE, Range, Receives, Sentence, Subject, Test, Value, Words,
};

/// The verbs of a sentence that gives a variable a value.
const SETS: &[&str] = &["is|are|should be? both|also? set equal? to", "is defined|given as|by"];

const ADDS: &str = "is incremented|increased by";

/// Where a variable is read from the stream like a syntax element, by its descriptor.
const READS: &str = "is read using the";

/// Words that can stand before the names of a subject.
const BEFORE_NAMES: &[&str] = &[
    "The",
    "the",
    "A",
    "a",
    "An",
    "an",
    "variable",
    "variables",
    "array",
    "arrays",
    "output",
    "motion",
    "clamped",
    "return",
    "vector",
    "candidate",
    "named",
    "input",
    "element",
    "2D",
    "2d",
    "temporary",
    "rounding",
    "step",
    "sizes",
    "initial",
    "location",
    "locations",
    "values",
    "at",
    "even",
    "odd",
    "both",
    "inputs",
    "parameters",
    "additional",
    "of",
    "function",
    "following",
];

/// What begins a remark behind the names of a subject.
const REMARKS: &[&str] = &[
    "(",
    "specifying",
    "representing",
    "estimating",
    "containing",
    "describing",
    "indicating",
    "giving",
    "marking",
    "that",
    "which",
];

/// Comparisons, the longest words first.
const TESTS: &[(&str, &str)] = &[
    ("greater than or equal to", ">="),
    ("less than or equal to", "<="),
    ("equal to one of", "=="),
    ("not equal to", "!="),
    ("strictly? less than", "<"),
    ("strictly? greater than", ">"),
    ("equal to", "=="),
    ("an exact multiple of", MULTIPLE),
];

/// Where a process ends.
const ENDS: &str =
    "this|the|This|The process immediately|now? terminates|exits|returns immediately? at? this? point?";

/// Words that a head may not have: they would say when something is done, or how often.
const CONDITIONS: &[&str] = &[
    "if",
    "If",
    "unless",
    "except",
    "when",
    "When",
    "until",
    "while",
    "While",
    "only",
    "Otherwise",
    "For",
    "every",
];

/// The words before a range behind a clause.
const RANGES: &[&str] = &[",? for|with"];

/// The condition that a paragraph is.
pub fn condition(signs: &[Sign], phrases: &Phrases) -> Result<Condition> {
    let mut reader = Reader { signs, at: 0, phrases };
    let own = reader.condition();
    reader.aside();
    if reader.one_of(&[", or|and", ".|,", ";"]).is_none() && own.as_ref().is_some_and(Condition::is_listed) {
        reader.takes(":");
    }
    match own {
        Some(own) if reader.at == signs.len() => Ok(own),
        _ => bail!("no condition: `{}`", signs.iter().map(|sign| &*sign.text).collect::<Vec<_>>().join(" ")),
    }
}

/// The sentences of a paragraph. They have to give it back.
pub fn sentences(signs: &[Sign], phrases: &Phrases) -> Result<Vec<Sentence>> {
    let mut reader = Reader { signs, at: 0, phrases };
    let mut all: Vec<Sentence> = Vec::new();
    while reader.at < signs.len() {
        let start = reader.at;
        match reader.sentence() {
            Some(own) => all.push(own),
            None => {
                reader.at = start;
                let end = (reader.end(start) + 1).min(signs.len());
                bail!("`{}`", reader.up_to(end).join(" "));
            }
        }
    }
    let mut out = Vec::new();
    all.iter().for_each(|own| own.signs(&mut out));
    ensure!(out.iter().eq(signs.iter().map(|sign| &sign.text)), "it gives back `{}`", out.join(" "));
    Ok(all)
}

impl Reader<'_> {
    fn sentence(&mut self) -> Option<Sentence> {
        // A remark of its own.
        if self.is("(") {
            let end = self.closes()?;
            let words = self.up_to(end);
            return Some(Sentence {
                clause: Clause::Remark(words),
                end: self.takes(".").unwrap_or_default(),
            });
        }
        self.attempt(|own| {
            let clause = own.clause()?;
            let end = match own.next() {
                None => vec![],
                Some(_) => own.takes(".|:|,|;")?,
            };
            // The tree that is named stands below.
            let names_tree =
                matches!(&clause, Clause::Set { to, .. } if to.names[0].1 == Expr::Name("tree".into()));
            (clause.is_head() || names_tree || end != [":"]).then_some(Sentence { clause, end })
        })
    }

    fn clause(&mut self) -> Option<Clause> {
        if let Some(own) = self.attempt(Self::branch) {
            return Some(own);
        }
        if let Some(own) = self.attempt(|own| {
            let words = own.takes("While")?;
            let condition = own.condition()?;
            let then = own.takes(",? the following? applies")?;
            Some(Clause::While { words, condition, then })
        }) {
            return Some(own);
        }
        if let Some(own) = self.attempt(|own| {
            let ranges = own.ranges(&["For|for"])?;
            let then = own.takes(", then?").unwrap_or_default();
            Some(Clause::For { ranges, then, body: Box::new(own.clause()?) })
        }) {
            return Some(own);
        }
        let first = self.simple()?;
        let mut all = vec![(vec![], first)];
        while let Some(next) = self.attempt(|own| {
            let words = own.one_of(&[", and? then?", "and"])?;
            Some((words, own.simple()?))
        }) {
            all.push(next);
        }
        Some(if all.len() == 1 { all.remove(0).1 } else { Clause::Several(all) })
    }

    /// `If …`, `Otherwise …`
    fn branch(&mut self) -> Option<Clause> {
        let start = self.at;
        let is_other = self.takes("Otherwise ,?").is_some();
        let has_condition = if is_other {
            // The condition again, for people.
            if !self.aside().is_empty() {
                self.takes(",");
            }
            self.takes("if").is_some()
        } else {
            self.takes("If|if|When|when")?;
            true
        };
        let words: Words = self.signs[start..self.at].iter().map(|sign| sign.text.clone()).collect();
        let condition = if has_condition { Some(self.condition()?) } else { None };
        let mut then = self.aside();
        then.extend(self.one_of(&[", then?", "then"]).unwrap_or_default());
        // `If a is equal to 0 or …, the process …`: a part of the condition is not read, and is no word of what follows it.
        if matches!(self.next(), Some("or" | "and")) {
            return None;
        }
        // `If a is equal to 1,`, and then nothing: the formula stands below.
        if self.next().is_none() {
            let body = Box::new(Clause::Head { words: vec![], ranges: vec![], after: vec![] });
            return Some(Clause::If { words, is_other, condition, then, body });
        }
        let body = Box::new(self.clause()?);
        Some(Clause::If { words, is_other, condition, then, body })
    }

    pub fn condition(&mut self) -> Option<Condition> {
        let first = self.test()?;
        let mut all = vec![(vec![], first)];
        // `a, b, and c`: a comma goes on only when `and` or `or` comes in the end.
        while let Some(more) = self.attempt(|own| {
            let mut more = Vec::new();
            loop {
                // What stands in parentheses behind a test is for people.
                let mut words = own.aside();
                let join = own.one_of(&[",? and|or", ","])?;
                words.extend(join.iter().cloned());
                more.push((words, own.test()?));
                if join != [","] {
                    return Some(more);
                }
            }
        }) {
            all.extend(more);
        }
        Some(if all.len() == 1 { all.remove(0).1 } else { Condition::Several(all) })
    }

    /// The words of a comparison, and the mark that they mean.
    pub fn comparison(&mut self) -> Option<(Words, &'static str)> {
        TESTS.iter().find_map(|(phrase, mark)| Some((self.takes(phrase)?, *mark)))
    }

    fn test(&mut self) -> Option<Condition> {
        // One condition alone is the formula that stands below.
        let all = ["all|both of the following conditions? are true", "the following condition holds"];
        if let Some(words) = self.one_of(&all) {
            return Some(Condition::All(words));
        }
        if let Some(words) = self.takes("any of the following conditions? are true") {
            return Some(Condition::Any(words));
        }
        if let Some(both) = self.attempt(|own| {
            let mut all = vec![(vec![], own.expression()?)];
            all.push((own.takes("and")?, own.expression()?));
            let mut words = own.takes("are both")?;
            let (more, mark) = own.comparison()?;
            words.extend(more);
            Some(Condition::Both(all, Test { words, mark, with: vec![(vec![], own.compared()?)] }))
        }) {
            return Some(both);
        }
        if let Some(own) = self.attempt(|own| {
            let (words, places, is_all, is) = own.marked()?;
            Some(Condition::There { words, places, is_all, is })
        }) {
            return Some(own);
        }
        self.attempt(|own| {
            let left = own.expression()?;
            if let Some(words) = own.takes("is true") {
                return Some(Condition::Holds(left, words));
            }
            if let Some(words) = own.takes_named(WRITTEN) {
                let is = !words.contains(&"not".to_string());
                return Some(Condition::Written(left, words, is));
            }
            let mut tests = Vec::new();
            let mut start = own.takes("is|are");
            while let Some(mut words) = start.take() {
                let (phrase, mark) = match own.comparison() {
                    Some(known) => known,
                    // `plane is 0`
                    None if tests.is_empty()
                        && own.next().is_some_and(|next| parse::value(next).is_some()) =>
                    {
                        (vec![], "==")
                    }
                    None => return None,
                };
                words.extend(phrase);
                let mut with = vec![(vec![], own.compared()?)];
                // `not equal to a, b, or c` is none of them.
                if mark == "==" || mark == "!=" {
                    with.extend(own.attempt(Self::alternatives).unwrap_or_default());
                }
                tests.push(Test { words, mark, with });
                // `… and less than b`, about the same.
                start = own.attempt(|own| {
                    let words = own.takes(",? and")?;
                    TESTS.iter().any(|(phrase, _)| own.is_at(own.at, phrase)).then_some(words)
                });
            }
            Some(if tests.is_empty() {
                // By itself it has to be one: `w < 8`.
                is_condition(&left).then_some(Condition::Holds(left, vec![]))?
            } else {
                Condition::Compare(left, tests)
            })
        })
    }

    /// Places, each with its ranges, of which it is said that something is there or not: `any samples p[ x ][ 0 ], with x = 0..3, and q are marked as not available`. Gives all of the
    /// words, the places, whether all of them are meant, and whether something is there.
    #[allow(clippy::type_complexity)]
    fn marked(&mut self) -> Option<(Words, Vec<(Expr, Vec<Range>)>, bool, bool)> {
        let start = self.at;
        let kinds = ["all|any|some of? the? neighbouring? samples", "the? samples|sample|variable|variables"];
        let first = self.one_of(&kinds).unwrap_or_default();
        let is_all = first.first().is_none_or(|own| own != "any" && own != "some");
        let mut places = Vec::new();
        loop {
            let place = self.place()?;
            places.push((place, self.ranges(&[",? with"]).unwrap_or_default()));
            let is_more = |own: &mut Self| {
                own.takes(",? and")?;
                own.one_of(&kinds);
                let at = own.at;
                own.place()?;
                own.at = at;
                Some(())
            };
            if self.attempt(is_more).is_none() {
                break;
            }
        }
        self.takes(",");
        let how = self.one_of(&["is|are marked? as? not available", "is|are marked? as? available"])?;
        let is = !how.iter().any(|word| word == "not");
        let words = self.signs[start..self.at].iter().map(|sign| sign.text.clone()).collect();
        Some((words, places, is_all, is))
    }

    /// What something is compared with: `zero` is a number.
    fn compared(&mut self) -> Option<Expr> {
        match self.takes(parse::ZERO) {
            Some(_) => Some(Expr::Number(parse::ZERO.into())),
            None => self.expression(),
        }
    }

    /// `, b, or c`, and nothing that is compared itself.
    fn alternatives(&mut self) -> Option<Vec<(Words, Expr)>> {
        let name = |own: &mut Self| {
            let name = own.expression().filter(|own| matches!(own, Expr::Name(_) | Expr::Number(_)))?;
            (!matches!(own.next(), Some("is" | "are" | "has"))).then_some(name)
        };
        let mut all = Vec::new();
        loop {
            // `a or equal to b` says the same again.
            let words = self.one_of(&[",? or equal to", ",? or", ","])?;
            let is_last = words != [","];
            all.push((words, name(self)?));
            if is_last {
                // `a or b or c`
                while let Some(more) = self.attempt(|own| Some((own.takes("or")?, name(own)?))) {
                    all.push(more);
                }
                return Some(all);
            }
        }
    }

    /// `for i = 0..n-1 and j = 0..m-1`, beginning with one of these words.
    pub fn ranges(&mut self, first: &[&str]) -> Option<Vec<Range>> {
        let mut all = Vec::new();
        while let Some(own) = self.attempt(|own| {
            let more = [",? and? for", ",? and with", ",? and", ","];
            let mut words = own.one_of(if all.is_empty() { first } else { &more })?;
            words.extend(own.one_of(&["the variable", "each value of"]).unwrap_or_default());
            let Expr::Name(name) = own.expression()? else { return None };
            // `x, y = 0..3`: those before the last one have its numbers.
            let mut names = vec![(words, name)];
            while let Some(more) = own.attempt(|own| {
                let words = own.one_of(&[",? and", ","])?;
                let Expr::Name(name) = own.expression()? else { return None };
                own.is_at(own.at, "=|,|and").then_some((words, name))
            }) {
                names.push(more);
            }
            let how = own.one_of(&["=", "taking values from", "from"])?;
            let from = own.expression()?;
            let until = own.takes(if how == ["="] { ".." } else { "to" });
            let to = match until {
                Some(until) => Some((until, own.expression()?)),
                None => None,
            };
            let last = names.len() - 1;
            let range = |(at, (words, name)): (usize, (Words, String))| Range {
                words,
                name,
                how: if at == last { how.clone() } else { vec![] },
                from: from.clone(),
                to: to.clone(),
            };
            Some(names.into_iter().enumerate().map(range).collect::<Vec<_>>())
        }) {
            all.extend(own);
        }
        (!all.is_empty()).then_some(all)
    }

    /// The ranges behind a clause.
    fn over(&mut self) -> Vec<Range> {
        self.ranges(RANGES).unwrap_or_default()
    }

    fn simple(&mut self) -> Option<Clause> {
        self.attempt(|own| {
            Some(Clause::Require { words: own.takes_named(REQUIRES)?, condition: own.condition()? })
        })
        .or_else(|| {
            self.attempt(|own| {
                Some(Clause::Require { words: own.takes("require")?, condition: own.condition()? })
            })
        })
        .or_else(|| self.attempt(Self::one_of_several))
        // What it does not know behind that is about its outputs.
        .or_else(|| {
            self.attempt(|own| {
                let found = own.invokes()?;
                let end = own.end(own.at);
                let is_known = !(own.at..end).any(|at| own.is_at(at, "output|outputs|give"));
                is_known.then_some(found)
            })
        })
        // A function that is called is no process, though its section stands beside it.
        .or_else(|| self.attempt(Self::calls))
        .or_else(|| self.attempt(Self::starts))
        .or_else(|| {
            self.attempt(|own| {
                let (words, places, is_all, is) = own.marked()?;
                is_all.then_some(Clause::Mark { words, places, is })
            })
        })
        .or_else(|| self.attempt(Self::exchanges))
        .or_else(|| self.attempt(Self::ends))
        .or_else(|| self.takes_named(NOTHING).map(Clause::Nothing))
        .or_else(|| self.attempt(Self::repeats))
        .or_else(|| self.attempt(Self::chosen))
        .or_else(|| self.attempt(Self::sets))
        .or_else(|| self.attempt(Self::is_set))
        .or_else(|| self.attempt(Self::formula))
        .or_else(|| self.attempt(Self::head))
    }

    fn exchanges(&mut self) -> Option<Clause> {
        let words = self.takes("The contents of")?;
        let a = self.place()?;
        let between = self.takes("and")?;
        let b = self.place()?;
        Some(Clause::Exchange { words, a, between, b, how: self.takes("are exchanged")? })
    }

    fn ends(&mut self) -> Option<Clause> {
        if let Some(words) = self.takes("return|Return") {
            return Some(Clause::Return { words, value: Some(self.expression()?), aside: self.aside() });
        }
        let mut words = self.takes(ENDS)?;
        let value = match self.takes(",? with the output|outputs set equal? to") {
            Some(more) => {
                words.extend(more);
                Some(self.expression()?)
            }
            None => {
                self.attempt(|own| own.expression().filter(|_| matches!(own.next(), None | Some("." | "("))))
            }
        };
        Some(Clause::Return { words, value, aside: self.aside() })
    }

    /// Steps that are done again, by their numbers.
    fn repeats(&mut self) -> Option<Clause> {
        let number = |own: &mut Self| {
            let number = own.next()?.parse().ok()?;
            own.at += 1;
            Some(number)
        };
        let words = self.takes("steps")?;
        let from = number(self)?;
        // `steps 2 to 5`, or each of them: `steps 2, 3, 4 and 5`.
        let end = (self.at..self.signs.len()).find(|&at| self.is_at(at, "are repeated"))?;
        let is_each = |own: &Sign| matches!(&*own.text, "," | "and") || parse::value(&own.text).is_some();
        let is_known = self.is("to") && end == self.at + 2 || self.signs[self.at..end].iter().all(is_each);
        is_known.then_some(())?;
        let between = self.up_to(end.checked_sub(1)?);
        let to = number(self)?;
        let end = self.end(self.at);
        Some(Clause::Repeat { words, from, between, to, after: self.up_to(end) })
    }

    /// `invoke B( a ) and B( b ) for i = …`, `The function f( a ) is invoked`
    fn calls(&mut self) -> Option<Clause> {
        let call = |own: &mut Self| own.expression().filter(|own| matches!(own, Expr::Call(..)));
        let words = self.one_of(&["invoke|Invoke", "The|the function"])?;
        let is_active = words.len() == 1;
        let mut calls = vec![(vec![], call(self)?)];
        while let Some(more) = self.attempt(|own| Some((own.takes("and")?, call(own)?))) {
            calls.push(more);
        }
        let mut how = Vec::new();
        if !is_active {
            if let Some(more) = self.takes("specified in") {
                how.extend(more);
                self.section()?;
                how.push(self.signs[self.at - 1].text.clone());
                how.extend(self.takes("[]").unwrap_or_default());
            }
            how.extend(self.takes("is invoked")?);
        }
        let ranges = self.over();
        Some(Clause::Call { words, calls, how, ranges, aside: self.aside() })
    }

    /// A process by its title and its section, with what it is given and where its outputs go.
    fn invokes(&mut self) -> Option<Clause> {
        let start = self.at;
        let is_active = self.takes("invoke|Invoke the").is_some();
        if !is_active {
            self.takes("First? The|the")?;
        }
        // The title of the process.
        let is_last = |sign: &Sign| sign.text == "process" || sign.text == "compensation";
        let is_title =
            |sign: &Sign| sign.text == "-" || sign.text.starts_with(|c: char| c.is_ascii_alphanumeric());
        let count = self.signs[self.at..].iter().take(12).position(is_last)?;
        self.signs[self.at..self.at + count].iter().all(is_title).then_some(())?;
        self.at += count + 1;
        self.one_of(&["as? specified|defined in", "in"])?;
        let words: Words = self.signs[start..self.at].iter().map(|sign| sign.text.clone()).collect();
        let section = self.section()?;
        let mut how = vec![self.signs[self.at - 1].text.clone()];
        how.extend(self.takes("[]").unwrap_or_default());
        if !is_active {
            how.extend(self.takes("is|should be? invoked")?);
            // What it is for.
            if self.is_at(self.at, "to prepare")
                && let Some(end) = self.find(&[",? and the output|outputs"])
            {
                how.extend(self.up_to(end));
            }
        }
        let (mut inputs, mut after) = (Vec::new(), Vec::new());
        if let Some(words) = self.takes(",? with") {
            how.extend(words);
            while let Some(own) = self.attempt(|own| own.input(inputs.is_empty())) {
                inputs.push(own);
            }
            if inputs.is_empty() {
                return None;
            }
            after = self.one_of(&["supplied? as the? input|inputs"]).unwrap_or_default();
        }
        let outputs = self.attempt(Self::receives);
        let ranges = self.over();
        let aside = self.aside();
        Some(Clause::Invoke(Box::new(Invoke { words, section, how, inputs, after, outputs, ranges, aside })))
    }

    /// The words that can stand before a name.
    fn before_name(&mut self, words: &mut Words, end: usize) {
        while self.at < end
            && let Some(word) = self.next().filter(|own| BEFORE_NAMES.contains(own)).map(str::to_string)
        {
            words.push(word);
            self.at += 1;
        }
    }

    fn input(&mut self, is_first: bool) -> Option<Input> {
        let mut words = if is_first { vec![] } else { self.one_of(&[",? and", ","])? };
        if self.is_at(self.at, "the output|outputs") {
            return None;
        }
        self.before_name(&mut words, self.signs.len());
        let name = self.attempt(|own| {
            let Expr::Name(name) = own.expression()? else { return None };
            Some((name, own.one_of(&["set? equal to", "set to"])?))
        });
        Some(Input { words, name, value: self.expression()? })
    }

    fn receives(&mut self) -> Option<Receives> {
        let words = self.takes(",? and the output|outputs")?;
        let hows = ["are|is? assigned to", "is merged into", "being assigned to", "being"];
        let (name, how) = match self.one_of(&hows) {
            Some(how) => (None, how),
            None => {
                let Expr::Name(name) = self.expression()? else { return None };
                (Some(name), self.one_of(&hows)?)
            }
        };
        let mut to: Vec<(Words, Expr)> = Vec::new();
        while let Some(own) = self.attempt(|own| {
            let mut words = if to.is_empty() { vec![] } else { own.one_of(&[",? and", ","])? };
            own.before_name(&mut words, own.signs.len());
            Some((words, own.place()?))
        }) {
            to.push(own);
        }
        (!to.is_empty()).then_some(Receives { words, name, how, to })
    }

    /// What a sentence speaks of, all of it up to `end`.
    fn subject(&mut self, end: usize) -> Option<Subject> {
        let mut names: Vec<(Words, Expr)> = Vec::new();
        while self.at < end
            && let Some(own) = self.attempt(|own| {
                let mut words = if names.is_empty() { vec![] } else { own.one_of(&[",? and", ","])? };
                own.before_name(&mut words, end);
                // `The variable a`
                let place = match words.last() {
                    Some(last) if own.at == end && last == "a" => Expr::Name(words.pop()?),
                    _ => own.place()?,
                };
                (own.at <= end).then_some((words, place))
            })
        {
            names.push(own);
        }
        let ranges = self.over();
        if names.is_empty() || self.at > end {
            return None;
        }
        let is_remark = self.at == end || self.next().is_some_and(|own| REMARKS.contains(&own));
        is_remark.then(|| Subject { names, ranges, aside: self.up_to(end) })
    }

    /// What a symbol is read with: `the tree is t`, `the probability is given by p[ c ] where c is computed by:`, or `the return value is v` where nothing is read.
    fn chosen(&mut self) -> Option<Clause> {
        let word = |own: &mut Self| {
            let word = own.next()?.to_string();
            own.at += 1;
            Some(word)
        };
        // Who puts the parts of a symbol together looks for the other element (`trees`).
        if let Some(words) = self.attempt(|own| {
            let mut words = vec![word(own)?];
            for phrase in ["uses the same derivation for the variable", "as for the syntax element"] {
                words.extend(own.takes(phrase)?);
                words.push(word(own)?);
            }
            Some(words)
        }) {
            return Some(Clause::Remark(words));
        }
        let words = self.takes("The|the return?")?;
        let kind = if words.len() > 1 { "value" } else { "tree|probability" };
        self.is_at(self.at, kind).then_some(())?;
        let name = word(self)?;
        let mut aside = self.takes("for").unwrap_or_default();
        if !aside.is_empty() {
            aside.push(word(self)?);
        }
        let how = self.takes("is given? by?")?;
        let value = Value::Is(self.expression()?);
        let to = Subject { names: vec![(words, Expr::Name(name))], ranges: vec![], aside };
        let own = Clause::Set { words: vec![], to, how, value, ranges: vec![], aside: vec![] };
        Some(match self.takes(",? where") {
            Some(words) => Clause::Several(vec![(vec![], own), (words, self.simple()?)]),
            None => own,
        })
    }

    /// `Set x equal to v`
    fn sets(&mut self) -> Option<Clause> {
        let words = self.takes("Set|set")?;
        let end = self.find(&["equal to"])?;
        let to = self.subject(end)?;
        let how = self.takes("equal to")?;
        let value = self.value()?;
        Some(Clause::Set { words, to, how, value, ranges: self.over(), aside: self.aside() })
    }

    /// `x is set equal to v`, `x is increased by v`
    fn is_set(&mut self) -> Option<Clause> {
        let verbs: Vec<&str> = SETS.iter().copied().chain([ADDS, READS]).collect();
        let end = self.find(&verbs)?;
        let to = self.subject(end)?;
        if let Some(how) = self.takes(READS) {
            let value = Value::Is(self.expression()?);
            let aside = self.takes("parsing process")?;
            return Some(Clause::Set { words: vec![], to, how, value, ranges: vec![], aside });
        }
        if let Some(how) = self.takes(ADDS) {
            let value = self.expression()?;
            return Some(Clause::Add { to, how, value, ranges: self.over(), aside: self.aside() });
        }
        let how = self.one_of(SETS)?;
        let value = self.value()?;
        Some(Clause::Set { words: vec![], to, how, value, ranges: self.over(), aside: self.aside() })
    }

    fn value(&mut self) -> Option<Value> {
        if let Some(words) = self.takes("a copy of") {
            return Some(Value::Copy(words, self.place()?));
        }
        if let Some(words) = self.takes("a reference to") {
            return Some(Value::Reference(words, self.place()?));
        }
        self.expression().map(Value::Is)
    }

    /// `x[ i ] = v with i = 0..n`: a formula in a sentence says what it says.
    fn formula(&mut self) -> Option<Clause> {
        let names = vec![(vec![], self.place()?)];
        let how = self.takes("=|+=|-=")?;
        let value = Value::Is(self.expression()?);
        let to = Subject { names, ranges: vec![], aside: vec![] };
        Some(Clause::Set { words: vec![], to, how, value, ranges: self.over(), aside: self.aside() })
    }

    /// Anything before a colon, or before a point with the words of a head: nothing in it may say when something is done but a range.
    fn head(&mut self) -> Option<Clause> {
        let start = self.at;
        let end = self.end(start);
        let last = self.signs.len().checked_sub(1)?;
        // Before a colon it is the last sentence.
        let end = if end >= last && self.signs[last].text == ":" { last } else { end };
        // `x is derived as`, and then nothing: the formula stands below.
        let is_unended = end == self.signs.len()
            && end >= 2
            && self.is_at(end - 2, "derived|computed|specified|obtained|given as|by");
        let is_named = is_unended
            || self.is_at(end, ":")
            || self.behind_named(start, HEAD).is_some()
            || end >= 2 && self.is_at(end - 2, "as follows");
        is_named.then_some(())?;
        let range = (start..end).find_map(|at| {
            self.at = at;
            let ranges = self.ranges(RANGES)?;
            Some((at, ranges, self.at))
        });
        self.at = start;
        let (words, ranges) = match range {
            Some((at, ranges, behind)) => {
                let words = self.up_to(at);
                self.at = behind;
                (words, ranges)
            }
            None => (self.up_to(end), vec![]),
        };
        let after = self.up_to(end);
        (is_free(&words) && is_free(&after)).then_some(Clause::Head { words, ranges, after })
    }
}

/// Whether an expression is a condition: a comparison, or several.
fn is_condition(own: &Expr) -> bool {
    match own {
        Expr::Paren(inside) => is_condition(inside),
        Expr::Between(mark, ..) => ["<", "<=", ">", ">=", "==", "!=", "&&", "||"].contains(&&**mark),
        _ => false,
    }
}

/// Whether words say neither when something is done nor what it is. What is in parentheses is for people.
pub fn is_free(words: &Words) -> bool {
    let mut depth = 0;
    words.iter().all(|word| {
        match &**word {
            "(" => depth += 1,
            ")" => depth -= 1,
            _ => {}
        }
        depth > 0 || !CONDITIONS.contains(&&**word) && word != "="
    })
}
