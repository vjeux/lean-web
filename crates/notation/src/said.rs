//! What the web standards say in words that no definition has: the method of an object by its name (“run _x_'s `next()` method, given _y_”), a
//! callback with what it is given (“invoking _f_ with argument list « _x_ » and callback this value _y_”), and a new object or dictionary with
//! its members (“a new `StorageEstimate` dictionary whose `usage` member is _u_ and `quota` member is _q_”).
//!
//! Each function takes the reader that asks and the place where the words can start, and gives where they end, what they mean and how much of
//! them is said by other phrases.

use notation::prose::{Kind, Mark};

use crate::read::{CLOSED, Open, READINGS, Reader, opened};
use crate::term::Term;
use crate::trace::Cost;
use crate::vocabulary::Meaning;

/// Where some words end, what they mean, what is open at their end, and their cost.
pub type Said = (usize, Term, Open, Cost);

fn call(name: &str, args: Vec<Term>) -> Term {
    Term::node("call", vec![Term::word(name), Term::List(args)])
}

fn string(text: &str) -> Term {
    Term::node("string", vec![Term::word(text)])
}

fn list(items: Vec<Term>) -> Term {
    Term::node("list", vec![Term::List(items)])
}

/// The name of a method in the marks of code, and what it is given there, when each of it is a value: `` `next()` ``,
/// `` `createElement("br")` ``. Of `` `collapse(node, 0)` `` nobody knows what its first word means.
fn method_name(token: Option<&notation::prose::Token>) -> Option<(String, Vec<Term>)> {
    let Some(Kind::Marked(Mark::Code, text)) = token.map(|t| &t.kind) else { return None };
    let (name, rest) = text.split_once('(')?;
    let given = rest.strip_suffix(')')?;
    let is_name = !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    let value = |word: &str| match word.trim() {
        "null" => Some(Term::node("null", vec![])),
        "true" => Some(Term::node("true", vec![])),
        "false" => Some(Term::node("false", vec![])),
        word if !word.is_empty() && word.chars().all(|c| c.is_ascii_digit()) => {
            Some(Term::node("math", vec![Term::word(word)]))
        }
        word => word
            .strip_prefix('"')
            .and_then(|word| word.strip_suffix('"'))
            .filter(|word| !word.contains('"'))
            .map(string),
    };
    let args = if given.trim().is_empty() { Some(vec![]) } else { given.split(',').map(value).collect() };
    args.filter(|_| is_name).map(|args| (name.to_string(), args))
}

impl Reader<'_> {
    /// Several values in a row, up to where the words go on with something else: “_x_”, “_x_ and _y_”, “_x_, _y_, and _z_”.
    fn values(&self, at: usize) -> Vec<(usize, Vec<Term>, Open, Cost)> {
        let mut out = Vec::new();
        self.items("single", crate::phrase::Join::And, at, vec![], Cost::NOTHING, &mut out);
        out
    }

    /// The method that is called: “_x_'s `next()` method, given _y_”, “the `next()` method of _x_ with _y_ and _z_”, “`next()` on _x_”. An
    /// article or a verb is in front of it.
    pub fn method(&self, at: usize) -> Vec<Said> {
        /// Where it ends, the object, the name of the method with the arguments that stand with it, and the cost.
        type Called = (usize, Term, (String, Vec<Term>), Cost);
        let mut found: Vec<Called> = Vec::new();
        // “the `next()` method of _x_”, “`next()` on _x_”
        let named = if self.plain_at(at) == "the" { at + 1 } else { at };
        if let Some(name) = method_name(self.token(named)) {
            let is_said = matches!(self.plain_at(named + 1), "method" | "function");
            let place = named + 1 + usize::from(is_said);
            if self.plain_at(place) == "on" || is_said && self.plain_at(place) == "of" {
                let of = self.readings("single", place + 1, true).into_iter();
                found.extend(of.map(|read| (read.end, read.term, name.clone(), read.cost)));
            }
        } else {
            for of in self.readings("single", at, true) {
                let place = of.end + 1;
                if matches!(self.plain_at(of.end), "'s" | "'")
                    && let Some(name) = method_name(self.token(place))
                {
                    let end =
                        place + 1 + usize::from(matches!(self.plain_at(place + 1), "method" | "function"));
                    found.push((end, of.term, name, of.cost));
                }
            }
        }
        let mut out = Vec::new();
        for (end, of, (name, own), cost) in found {
            // An exception that nothing is said about goes on.
            let give = |args: Vec<Term>| {
                Term::node("try", vec![call("RunTheMethod", vec![of.clone(), string(&name), list(args)])])
            };
            let has_own = !own.is_empty();
            out.push((end, give(own), CLOSED, cost));
            if has_own {
                continue;
            }
            let place = if self.plain_at(end) == "," { end + 1 } else { end };
            let given: [&[&str]; 9] = [
                &["given"],
                &["with", "the", "arguments"],
                &["with", "the", "argument"],
                &["with", "arguments"],
                &["with", "argument"],
                &["with"],
                &["passing"],
                &["on"],
                &["using"],
            ];
            let Some(words) = given
                .iter()
                .find(|words| words.iter().enumerate().all(|(i, word)| self.plain_at(place + i) == *word))
            else {
                continue;
            };
            for (end, args, open, more) in self.values(place + words.len()) {
                // “with _x_ as the argument”
                let ends = [
                    "as its argument",
                    "as the argument",
                    "as argument",
                    "as arguments",
                    "as the arguments",
                    "as its arguments",
                    "as value argument",
                ];
                let more_words = ends.iter().find(|words| {
                    words.split(' ').enumerate().all(|(i, word)| self.plain_at(end + i) == word)
                });
                let end = end + more_words.map_or(0, |words| words.split(' ').count());
                out.push((end, give(args), opened("single", open), cost + more));
            }
        }
        out
    }

    /// What stands behind a link to “invoke” a callback function: “_f_ with argument list « _x_ », exception behavior *"rethrow"*, and callback
    /// this value _y_”, “_f_ with « _x_, _y_ » and *"report"*, and with callback this value set to _z_”, “_f_ with _x_ and _y_”.
    ///
    /// A specification that names no exception behavior says none (`TheExceptionBehaviorWhenNoneIsSaid`): a callback that gives a promise needs none, and for any other one it “should be understood as supplying
    /// *"rethrow"*” (Web IDL §3.12).
    pub fn callback(&self, at: usize) -> Vec<Said> {
        let mut out = Vec::new();
        for f in self.readings("single", at, true) {
            // What is said so far: the arguments, the behavior and the value of `this`.
            type Given = (usize, Option<Term>, Option<Term>, Option<Term>, Open, Cost);
            let mut open: Vec<Given> = vec![(f.end, None, None, None, f.open, f.cost)];
            let mut seen = 0;
            while let Some((at, args, behavior, this, is_open, cost)) = open.pop() {
                seen += 1;
                if seen > READINGS {
                    self.too_many.set(true);
                    break;
                }
                if let Some(args) = &args {
                    let none = || call("TheExceptionBehaviorWhenNoneIsSaid", vec![f.term.clone()]);
                    let mut all = vec![f.term.clone(), args.clone(), behavior.clone().unwrap_or_else(none)];
                    all.extend(this.clone());
                    let reports = behavior.as_ref().is_some_and(|way| *way == string("report"));
                    let invoke = call("InvokeACallbackFunction", all);
                    // What is reported does not go on: the steps return undefined then.
                    let term = Term::node(if reports { "bang" } else { "try" }, vec![invoke]);
                    out.push((at, term, is_open, cost));
                }
                let mut place = at;
                while matches!(self.plain_at(place), "," | "and" | "with") {
                    place += 1;
                }
                let is = |words: &str, at: usize| {
                    words.split(' ').enumerate().all(|(i, word)| self.plain_at(at + i) == word)
                };
                let after = |ways: &[&str]| {
                    ways.iter().find(|words| is(words, place)).map(|words| place + words.split(' ').count())
                };
                if place == at {
                    continue;
                }
                if let Some(next) =
                    after(&["callback this value set to", "callback this value"]).filter(|_| this.is_none())
                {
                    for read in self.readings("single", next, true) {
                        open.push((
                            read.end,
                            args.clone(),
                            behavior.clone(),
                            Some(read.term),
                            opened("single", read.open),
                            cost + read.cost,
                        ));
                    }
                    continue;
                }
                if let Some(next) = after(&["exception behavior"])
                    .or(args.is_some().then_some(place))
                    .filter(|_| behavior.is_none())
                    && let Some(Kind::Marked(Mark::Str, way)) = self.token(next).map(|t| &t.kind)
                    && matches!(way.as_str(), "rethrow" | "report")
                {
                    open.push((next + 1, args.clone(), Some(string(way)), this.clone(), CLOSED, cost));
                    continue;
                }
                // “with _instance_ as the callback this value” (CSS Animation Worklet §4.2)
                for read in self.readings("single", place, true) {
                    if this.is_none()
                        && let Some(words) = ["as the callback this value", "as callback this value"]
                            .iter()
                            .find(|words| is(words, read.end))
                    {
                        let end = read.end + words.split(' ').count();
                        open.push((
                            end,
                            args.clone(),
                            behavior.clone(),
                            Some(read.term),
                            CLOSED,
                            cost + read.cost,
                        ));
                    }
                }
                // “with _queue_ as the first argument, _observer_ as the second argument” (Intersection Observer §3.2.5)
                let so_far = args.as_ref().map_or(vec![], |args| args.parts()[0].parts().to_vec());
                if let Some(nth) = ["first", "second", "third", "fourth"].get(so_far.len()) {
                    let words = format!("as the {nth} argument");
                    for read in
                        self.readings("single", place, true).into_iter().filter(|read| is(&words, read.end))
                    {
                        let all = so_far.iter().cloned().chain([read.term]).collect();
                        open.push((
                            read.end + 4,
                            Some(list(all)),
                            behavior.clone(),
                            this.clone(),
                            CLOSED,
                            cost + read.cost,
                        ));
                    }
                }
                if args.is_some() {
                    continue;
                }
                if let Some(next) =
                    after(&["an empty arguments list", "an empty argument list", "no arguments"])
                {
                    open.push((next, Some(list(vec![])), behavior.clone(), this.clone(), CLOSED, cost));
                    continue;
                }
                let next = after(&["argument list", "arguments", "the arguments", "args"]).unwrap_or(place);
                for read in
                    self.readings("single", next, true).into_iter().filter(|read| read.term.is("list"))
                {
                    open.push((
                        read.end,
                        Some(read.term),
                        behavior.clone(),
                        this.clone(),
                        opened("single", read.open),
                        cost + read.cost,
                    ));
                }
                // “with _x_ and _y_”: each is an argument.
                for (end, args, is_open, more) in self.values(next) {
                    let is_a_way =
                        args.last().is_some_and(|last| [string("report"), string("rethrow")].contains(last));
                    if !args.iter().any(|arg| arg.is("list")) && !is_a_way {
                        open.push((
                            end,
                            Some(list(args)),
                            behavior.clone(),
                            this.clone(),
                            opened("single", is_open),
                            cost + more,
                        ));
                    }
                }
            }
        }
        out
    }

    /// A map with its entries, however many: “«[ ⟦"value"⟧ → _chunk_, ⟦"done"⟧ → false ]»”. When every key leads to a member of one dictionary, it is a
    /// value of that dictionary; of any other nobody can say here whether it is one, or a map of its text's own.
    pub fn map(&self, at: usize) -> Vec<Said> {
        if self.plain_at(at) != "«" || self.plain_at(at + 1) != "[" {
            return vec![];
        }
        let mut out = Vec::new();
        // The entries up to here, and the dictionary that all of them are members of.
        type Entries = (usize, Vec<Term>, Option<Option<String>>, Cost);
        let mut open: Vec<Entries> = vec![(at + 2, vec![], None, Cost::NOTHING)];
        let mut seen = 0;
        while let Some((place, entries, of, cost)) = open.pop() {
            seen += 1;
            if seen > READINGS {
                self.too_many.set(true);
                break;
            }
            let of = match (self.dictionary_of_the_member_at(place), of) {
                (one, None) => one,
                (Some(one), Some(Some(other))) if one == other => Some(one),
                _ => None,
            };
            for key in self.readings("single", place, true) {
                if self.plain_at(key.end) != "→" {
                    continue;
                }
                for value in self.readings("expr", key.end + 1, true) {
                    let mut entries = entries.clone();
                    entries.push(list(vec![key.term.clone(), value.term]));
                    let cost = cost + key.cost + value.cost;
                    match self.plain_at(value.end) {
                        "," => open.push((value.end + 1, entries, Some(of.clone()), cost)),
                        "]" if self.plain_at(value.end + 1) == "»" => {
                            let map = call("MapOf", entries);
                            let term = match &of {
                                Some(name) => call("NewDictionary", vec![string(name), map]),
                                None => map,
                            };
                            out.push((value.end + 2, term, CLOSED, cost));
                        }
                        _ => {}
                    }
                }
            }
        }
        out
    }

    /// A new object or dictionary with what it gets: “a new `StorageEstimate` dictionary whose `usage` member is _u_” (Storage §8), and also a
    /// new `X` in _realm_ with its ⟦y⟧ set to _z_, or whose ⟦callback⟧ is an algorithm that is written out behind it.
    pub fn made(&self, at: usize) -> Vec<Said> {
        let is = |words: &str, at: usize| {
            words.split(' ').enumerate().all(|(i, word)| self.plain_at(at + i) == word)
        };
        let starts = [
            "a new instance of an",
            "a new instance of a",
            "a new instance of",
            "a newly created",
            "a newly-created",
            "a new",
            "a",
            "an",
        ];
        let Some(start) = starts.iter().find(|words| is(words, at)) else { return vec![] };
        let is_new = start.contains("new");
        let place = at + start.split(' ').count();
        let Some(Kind::Marked(Mark::Code, name)) = self.token(place).map(|t| &t.kind) else { return vec![] };
        let is_name = name.starts_with(|c: char| c.is_ascii_uppercase())
            && name.chars().all(|c| c.is_ascii_alphanumeric());
        let next = place + 1;
        let is_dictionary = self.is_a_dictionary(name) || self.plain_at(next) == "dictionary";
        if !is_name || !is_new && !is_dictionary {
            return vec![];
        }
        let next = next + usize::from(matches!(self.plain_at(next), "dictionary" | "object" | "instance"));
        let mut out = Vec::new();
        // Where it is made, and what it has.
        let mut places: Vec<(usize, Option<Term>, Cost)> = vec![(next, None, Cost::NOTHING)];
        if let Some(words) = ["created in", "in"].iter().find(|words| !is_dictionary && is(words, next)) {
            for realm in self.readings("single", next + words.split(' ').count(), true) {
                places.push((realm.end, Some(realm.term), realm.cost));
            }
        }
        for (end, realm, cost) in places {
            for (end, fields, more) in self.members(end) {
                let term = match is_dictionary {
                    // Its members are the entries of an ordered map.
                    true => {
                        let entry = |field: &Term| {
                            list(vec![string(field.parts()[0].text()), field.parts()[1].clone()])
                        };
                        call(
                            "NewDictionary",
                            vec![string(name), call("MapOf", fields.iter().map(entry).collect())],
                        )
                    }
                    false => {
                        let record = Term::node("record", vec![Term::word("Record"), Term::List(fields)]);
                        let interface = call("TheInterface", vec![string(name)]);
                        call("NewObjectWith", [interface, record].into_iter().chain(realm.clone()).collect())
                    }
                };
                out.push((end, term, CLOSED, cost + more));
            }
        }
        out
    }

    /// What a new object or dictionary gets, behind its name: “whose `usage` member is _u_ and `quota` member is _q_”, “with its `type` set to
    /// _t_, `target` set to _x_”, “whose `x` and `y` internal slots are set to _a_ and _b_, respectively”.
    pub fn members(&self, at: usize) -> Vec<(usize, Vec<Term>, Cost)> {
        let mut out = Vec::new();
        let start = if self.plain_at(at) == "," { at + 1 } else { at };
        if !matches!(self.plain_at(start), "whose" | "with") {
            return out;
        }
        let mut found: Vec<(usize, Vec<Term>, Cost)> = vec![(start + 1, vec![], Cost::NOTHING)];
        while let Some((at, fields, cost)) = found.pop() {
            let mut place = at;
            while matches!(self.plain_at(place), "and" | "its" | "the" | "whose" | "with" | "their") {
                place += 1;
            }
            // The names in front of one “is”: “`x`, `y`, and `z`”.
            let mut names: Vec<String> = Vec::new();
            loop {
                // By its name, or by words with a link: “whose ⟦state⟧ is *"created"*”.
                let named = |at: usize| match self.token(at).map(|t| &t.kind) {
                    Some(Kind::Marked(Mark::Code | Mark::Field, name))
                        if name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') =>
                    {
                        Some((name.clone(), at + 1))
                    }
                    _ => match self.link(at) {
                        Some((Meaning::Member(name) | Meaning::Entry(name), end)) => {
                            Some((name.clone(), end))
                        }
                        _ => None,
                    },
                };
                let Some((name, end)) = named(place) else { break };
                names.push(name);
                place = end;
                let next = (place..place + 2)
                    .find(|at| !matches!(self.plain_at(*at), "," | "and"))
                    .unwrap_or(place + 2);
                if next == place || named(next).is_none() {
                    break;
                }
                place = next;
            }
            if names.is_empty() {
                continue;
            }
            for word in [
                "internal",
                "attribute",
                "attributes",
                "member",
                "members",
                "slot",
                "slots",
                "field",
                "fields",
                "property",
                "properties",
            ] {
                place += usize::from(self.plain_at(place) == word);
            }
            let says = [
                "is set to",
                "are set to",
                "is initialized to",
                "are initialized to",
                "initialized to",
                "set to",
                "is",
                "are",
                "to",
            ];
            let is =
                |words: &str| words.split(' ').enumerate().all(|(i, word)| self.plain_at(place + i) == word);
            let Some(words) = says.iter().find(|words| is(words)) else { continue };
            // “to” alone goes on with a “set” in front of the one before.
            if *words == "to" && fields.is_empty() {
                continue;
            }
            place += words.split(' ').count();
            let give = |values: Vec<Term>| {
                let new = names
                    .iter()
                    .zip(values)
                    .map(|(name, value)| Term::node("init", vec![Term::word(name.clone()), value]));
                fields.iter().cloned().chain(new).collect::<Vec<Term>>()
            };
            let mut next: Vec<(usize, Vec<Term>, Cost)> = Vec::new();
            for read in self.readings("expr", place, true) {
                next.push((read.end, give(vec![read.term; names.len()]), cost + read.cost));
            }
            if names.len() > 1 {
                for (end, values, _, more) in self.values(place) {
                    let is_each = self.plain_at(end) == "," && self.plain_at(end + 1) == "respectively";
                    if is_each && values.len() == names.len() {
                        next.push((end + 2, give(values), cost + more));
                    }
                }
            }
            for (end, fields, cost) in next {
                if matches!(self.plain_at(end), "," | "and") {
                    found.push((end + 1, fields.clone(), cost));
                }
                out.push((end, fields, cost));
            }
            if out.len() + found.len() > READINGS {
                self.too_many.set(true);
                break;
            }
        }
        out
    }
}
