//! Whether the calls in the steps of the web's texts fit what they call (spec 020 FR1, spec 004 FR25).
//!
//! ECMA-262 names the parameters of its operations, and its calls have the arguments in the same order. A text of the web says them in words, “a
//! ⟦promise resolved with⟧ _x_”, and a wording that leaves one out reads well: a run stops there. So every call is held against the header of what it
//! calls:
//!
//! - It gives as many arguments as that takes.
//! - What returns a Completion Record is called with `?` or `!`, or something looks at the completion: “If _nextResult_ is an abrupt completion”, or
//!   an operation that takes one: “FinishLoadingImportedModule(…, ThrowCompletion(_error_))”. Without that, a record stands where a value is meant.
//! - `?` and `!` stand in front of nothing else.
//! - A List has no item at a Number: _index_ of “Let _index_ be ! ToUint32(_P_)” is one, and the items of a List are counted by mathematical values.
//! - A primitive is one that there is, and stands where it can: `#isEmpty(xs)` is true or false and `#append(x, xs)` is a step, so neither is a value.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result};

use crate::file::Header;
use crate::term::{Line, NOT_GIVEN, Term};
use crate::{before, constants, edition, print, program};

/// The headers of everything that steps can call, by name.
pub type Headers<'a> = BTreeMap<&'a str, &'a Header>;

/// The operations of ECMA-262 that return a Number for any value.
const NUMBERS: &[&str] =
    &["ToNumber", "ToInt32", "ToUint32", "ToInt16", "ToUint16", "ToInt8", "ToUint8", "ToUint8Clamp"];

/// What the notation has for values, for conditions and for steps, by the names of `lean/Ecma/Notation/Prim.lean`.
pub struct Primitives([BTreeSet<String>; 3]);

impl Primitives {
    /// Those of a checkout, read when the program runs: it is known by what its own crates have (spec 003 FR8).
    pub fn of(root: &Path) -> Result<Primitives> {
        let text = edition::read(&root.join("lean/Ecma/Notation/Prim.lean"))?;
        let of = |kind: &str| {
            let start = text.find(&format!("inductive {kind} where"));
            let start = start.with_context(|| format!("no `{kind}` in Prim.lean"))?;
            let lines = text[start..].lines().take_while(|line| !line.starts_with("deriving"));
            anyhow::Ok(lines.filter_map(|line| Some(line.strip_prefix("  | ")?.trim().to_string())).collect())
        };
        Ok(Primitives([of("Prim")?, of("Pred")?, of("Action")?]))
    }
}

/// The primitives that the generator writes as something else, by how many arguments they have or for what the steps are about, and those for
/// the rows of a table, which are a List before there is Lean (`constants`).
const WRITTEN_OTHERWISE: &[&str] =
    &["substringFrom", "toNumber", "not", "neg", "tableRows", "tableColumn", "recordOfColumn"];

/// What is wrong with the calls in the steps of an algorithm, each once.
pub fn wrong(steps: &[Line], headers: &Headers, primitives: &Primitives) -> Vec<String> {
    let mut checker = Checker {
        headers,
        primitives,
        asked: BTreeSet::new(),
        numbers: BTreeSet::new(),
        others: BTreeSet::new(),
        wrong: BTreeSet::new(),
    };
    checker.note(steps);
    checker.steps(steps);
    checker.wrong.into_iter().collect()
}

struct Checker<'a> {
    headers: &'a Headers<'a>,
    primitives: &'a Primitives,
    /// The aliases whose completion some step looks at.
    asked: BTreeSet<&'a str>,
    /// Those that a step gives a Number, and those that one gives something else.
    numbers: BTreeSet<&'a str>,
    others: BTreeSet<&'a str>,
    wrong: BTreeSet<String>,
}

fn alias(term: &Term) -> Option<&str> {
    match term {
        Term::Node("var", parts) => Some(parts[0].text()),
        _ => None,
    }
}

fn is_call_of(term: &Term, name: &str) -> bool {
    matches!(term, Term::Node("call", parts) if parts[0].text() == name)
}

fn is_number(term: &Term) -> bool {
    match term {
        Term::Node("try" | "bang", parts) => is_number(&parts[0]),
        Term::Node("call", parts) => NUMBERS.contains(&parts[0].text()),
        _ => false,
    }
}

impl<'a> Checker<'a> {
    fn note(&mut self, steps: &'a [Line]) {
        for line in steps {
            self.note_in(&line.step);
            self.note(&line.body);
        }
    }

    fn note_in(&mut self, term: &'a Term) {
        match term {
            Term::Node("isa", parts) if parts[1].is("tcompletion") => self.asked.extend(alias(&parts[0])),
            Term::Node("return" | "try" | "bang", parts) => self.asked.extend(alias(&parts[0])),
            // `catch e of x`
            Term::Node("catch", parts) => drop(self.asked.insert(parts[1].text())),
            Term::Node("field", parts) if matches!(parts[1].text(), "Value" | "Type" | "Target") => {
                self.asked.extend(alias(&parts[0]));
            }
            Term::Node("call", parts) if parts[0].text() == "Completion" => {
                self.asked.extend(parts[1].parts().iter().filter_map(alias));
            }
            // An operation that takes a completion looks at the one that an alias has.
            Term::Node("call", parts) => {
                let takes = self.takes_completions(parts[0].text());
                let given = parts[1].parts().iter().zip(takes).filter(|(_, takes)| *takes);
                self.asked.extend(given.filter_map(|(argument, _)| alias(argument)));
            }
            Term::Node("let", parts) => self.gives(parts[0].text(), &parts[1]),
            Term::Node("set", parts) => {
                if let Some(name) = alias(&parts[0]) {
                    self.gives(name, &parts[1]);
                }
            }
            _ => {}
        }
        term.parts().iter().for_each(|part| self.note_in(part));
    }

    fn gives(&mut self, name: &'a str, value: &Term) {
        match is_number(value) {
            true => self.numbers.insert(name),
            false => self.others.insert(name),
        };
    }

    fn steps(&mut self, steps: &'a [Line]) {
        for line in steps {
            self.term(&line.step, false);
            self.steps(&line.body);
        }
    }

    /// `is_looked_at`: whether something looks at the completion that the term can give.
    fn term(&mut self, term: &'a Term, is_looked_at: bool) {
        match term {
            Term::Node(kind @ ("prim" | "pred" | "act"), parts) => self.primitive(kind, parts[0].text()),
            Term::Node("call", parts) => self.call(term, parts[0].text(), parts[1].parts(), is_looked_at),
            Term::Node("index", parts)
                if alias(&parts[1])
                    .is_some_and(|name| self.numbers.contains(name) && !self.others.contains(name)) =>
            {
                self.wrong.insert(format!("`{}`: a List has no item at a Number", print::expr(term)));
            }
            _ => {}
        }
        let looks = |at: usize| match term {
            Term::Node("try" | "bang" | "return", _) => at == 0,
            Term::Node("let", parts) => at == 1 && self.asked.contains(parts[0].text()),
            Term::Node("set", parts) => {
                at == 1 && alias(&parts[0]).is_some_and(|name| self.asked.contains(name))
            }
            Term::Node("isa", parts) => at == 0 && parts[1].is("tcompletion"),
            // `let x = e or jump to "l" with c`
            Term::Node("letorjump", _) => at == 1,
            // `if f(x) throws e then`
            Term::Node("ifthrows", _) => at == 0,
            // `perform Completion(f(x))`: the text calls it and goes on, whatever comes of it
            Term::Node("perform", parts) => at == 0 && is_call_of(&parts[0], "Completion"),
            _ => false,
        };
        let looks: Vec<bool> = (0..term.parts().len()).map(looks).collect();
        let takes = match term {
            Term::Node("call", parts) => self.takes_completions(parts[0].text()),
            _ => Vec::new(),
        };
        let is_completion = is_call_of(term, "Completion");
        for (part, looks) in term.parts().iter().zip(looks) {
            match part {
                Term::List(items) => items.iter().enumerate().for_each(|(at, item)| {
                    self.term(item, is_completion || takes.get(at).copied().unwrap_or(false));
                }),
                part => self.term(part, looks),
            }
        }
        if let Term::Node("try" | "bang", parts) = term
            && let Term::Node("call", called) = &parts[0]
            && let Some(header) = self.headers.get(called[0].text())
            && !program::returns_completion(header)
        {
            let mark = if term.is("try") { '?' } else { '!' };
            self.wrong.insert(format!("`{mark} {}(…)`: it returns no Completion Record", called[0].text()));
        }
    }

    /// Which of its parameters an operation says that they are Completion Records: `result: normal(Module Record) | throw`.
    fn takes_completions(&self, name: &str) -> Vec<bool> {
        let Some(header) = self.headers.get(name) else { return Vec::new() };
        header.params.iter().map(|param| program::is_completion(&param.parts()[2])).collect()
    }

    fn primitive(&mut self, kind: &str, name: &str) {
        let at = match kind {
            "prim" => 0,
            "pred" => 1,
            _ => 2,
        };
        // `#threw()` and `#following()` are words for what stands before or behind them, which are gone before there is Lean.
        // Nor is there one for `#tableRows(~table-x~)`: its value is written out when the Lean is made.
        let is_a_word = before::WORDS.contains(&name)
            || WRITTEN_OTHERWISE.contains(&name)
            || constants::WRITTEN_OUT.contains(&name);
        if self.primitives.0[at].contains(name) || is_a_word {
            return;
        }
        let kinds = ["is a value", "is true or false", "is a step"];
        let what = match self.primitives.0.iter().position(|names| names.contains(name)) {
            Some(own) => format!("it {}, and stands where something {}", kinds[own], kinds[at]),
            None => "there is no such primitive".to_string(),
        };
        self.wrong.insert(format!("`#{name}(…)`: {what}"));
    }

    fn call(&mut self, term: &Term, name: &str, given: &[Term], is_looked_at: bool) {
        let Some(header) = self.headers.get(name) else { return };
        let mode = |param: &Term| param.parts()[0].text().to_string();
        let is_left_out =
            |term: &Term| matches!(term, Term::Node("enum", parts) if parts[0].text() == NOT_GIVEN);
        let modes: Vec<String> = header.params.iter().map(mode).collect();
        let least = modes.iter().filter(|mode| *mode == "required").count();
        let has_rest = modes.iter().any(|mode| mode == "rest");
        let leaves_out = given.iter().zip(&modes).any(|(term, mode)| is_left_out(term) && mode == "required");
        if given.len() < least || given.len() > modes.len() && !has_rest || leaves_out {
            let names: Vec<&str> = header.params.iter().map(|param| param.parts()[1].text()).collect();
            self.wrong.insert(format!("`{}`: it takes ({})", print::expr(term), names.join(", ")));
        }
        if program::returns_completion(header) && !is_looked_at {
            self.wrong.insert(format!(
                "`{}`: it returns a Completion Record, and nothing looks at it",
                print::expr(term)
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file::{self, Item};

    /// spec 020 FR1: a primitive stands where it can, and there is one of its name.
    #[test]
    fn a_primitive_stands_where_it_can() {
        assert_eq!(found("    if #isEmpty(list) then return #first(list)\n    #append(P, list)\n"), [""; 0]);
        assert_eq!(
            found("    return #isEmpty(list)\n"),
            ["`#isEmpty(…)`: it is true or false, and stands where something is a value"]
        );
        // Words that stand for something else, which `before::settle` knows.
        assert_eq!(found("    perform ? Throws(P)\n    if #threw(e) then return e\n"), [""; 0]);
        for step in ["#goTo(1)", "#goBack()", "#asInCase(1)", "#anythingElse()"] {
            assert_eq!(found(&format!("    #append(P, list)\n    {step}\n")), [""; 0]);
        }
        assert_eq!(
            found("    return #surroundings(list)\n"),
            ["`#surroundings(…)`: there is no such primitive"]
        );
        // The generator writes out what these stand for (`constants::WRITTEN_OUT`).
        assert_eq!(found("    for each row in #tableRows(~table-x~)\n      #append(row, list)\n"), [""; 0]);
        assert_eq!(
            found("    let x = #append(P, list)\n"),
            ["`#append(…)`: it is a step, and stands where something is a value"]
        );
    }

    /// What is wrong with the steps of the last algorithm.
    fn found(text: &str) -> Vec<String> {
        let headers = "clause a\n\n  operation Two(x, optional y)\n    return x\n\n  operation Throws(x): normal(anything) | throw\n    return x\n\n  operation Finish(x, result: normal(anything) | throw)\n    return x\n\n";
        let clauses =
            file::parse(&format!("{headers}  operation Last(P, list)\n{text}")).expect("the notation reads");
        let items: Vec<&Item> = clauses.iter().flat_map(|clause| &clause.items).collect();
        let headers: Headers = items
            .iter()
            .filter_map(|item| match item {
                Item::Algorithm(header, _) => Some((header.name.as_str(), header)),
                _ => None,
            })
            .collect();
        let Some(Item::Algorithm(_, steps)) = items.last() else { panic!("an algorithm") };
        let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
        wrong(steps, &headers, &Primitives::of(Path::new(root)).expect("the primitives are there"))
    }

    /// spec 020 FR1: a call with another number of arguments than its header has is found, also where an argument that has to be there is said to
    /// be left out.
    #[test]
    fn a_call_has_the_arguments_of_its_header() {
        assert!(found("    return Two(P)\n").is_empty());
        assert!(found("    return Two(P, list)\n").is_empty());
        assert_eq!(found("    return Two()\n"), ["`Two()`: it takes (x, y)"]);
        assert_eq!(found("    return Two(P, list, 1)\n"), ["`Two(P, list, 1)`: it takes (x, y)"]);
        assert_eq!(found("    return Two(~not given~, 1)\n"), ["`Two(~not given~, 1)`: it takes (x, y)"]);
    }

    /// spec 020 FR1: a Completion Record is no value: something has to look at it, in whichever of the ways that the notation has.
    #[test]
    fn something_looks_at_a_completion() {
        for steps in [
            "    return ? Throws(P)\n",
            "    return Throws(P)\n",
            "    let x = ! Throws(P)\n    return x\n",
            "    let x = Throws(P)\n    if x is a throw then return x\n    return x.[[Value]]\n",
            "    let x = Completion(Throws(P))\n    return Two(1)\n",
            "    perform Completion(Throws(P))\n",
        ] {
            assert!(found(steps).is_empty(), "{steps}");
        }
        let is_lost = ["`Throws(P)`: it returns a Completion Record, and nothing looks at it"];
        assert_eq!(found("    let x = Throws(P)\n    return Two(x)\n"), is_lost);
        assert_eq!(found("    perform Throws(P)\n"), is_lost);
        assert_eq!(found("    return Two(Throws(P))\n"), is_lost);
        assert_eq!(found("    return ? Two(P)\n"), ["`? Two(…)`: it returns no Completion Record"]);
    }

    /// spec 020 FR1: an operation whose parameter is a Completion Record looks at the one that it is given, and at no other argument.
    #[test]
    fn an_operation_looks_at_the_completion_that_it_takes() {
        assert_eq!(found("    perform Finish(P, Throws(P))\n"), [""; 0]);
        assert_eq!(found("    let x = Throws(P)\n    perform Finish(P, x)\n"), [""; 0]);
        let is_lost = ["`Throws(P)`: it returns a Completion Record, and nothing looks at it"];
        assert_eq!(found("    perform Finish(Throws(P), Throws(P))\n"), is_lost);
    }

    /// spec 020 FR1: the items of a List are counted by mathematical values, and ToUint32 returns a Number.
    #[test]
    fn a_list_has_no_item_at_a_number() {
        let number = "    let index = ! ToUint32(P)\n    return list[index]\n";
        assert_eq!(found(number), ["`list[index]`: a List has no item at a Number"]);
        assert!(found("    let index = #toMath(! ToUint32(P))\n    return list[index]\n").is_empty());
    }
}
