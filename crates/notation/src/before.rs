//! What a step says of the one before it (“If this throws an exception, …”, “If it returns false, …”, “… and return the result.”), and of those
//! after it (“Return _p_ and perform the remaining steps in parallel.”).
//!
//! The notation has these words as they are: `#threw()`, or `#threw(e)` with a name for the exception, `#exception()`,
//! `#result()`, `#target()`, `#aborted()` and `rest()`.
//! The machine has none of them. Before an algorithm is generated, [`settle`] puts in what they stand for:
//!
//! - The step that `#threw()` is about keeps its completion in an alias: `let x = ? Op(y)` becomes `let it = Completion(Op(y))`, and `x` gets the
//!   value when
//!   it is no exception.
//! - `#target()` is what the last step in front of it sets: “If _c_, set _x_ to 1. Otherwise, set it to 0.”
//! - `#result()` is the alias that the step before gives a value to, or a new one when it is only performed.
//! - `rest()` is a closure with the steps after its line, which keep their numbers. One behind a condition has a copy of them, since they also run
//!   where the condition is false, and it has those after the whole “if” too. Such a line has to end its own case (“return _p_ and …”), or they
//!   would run twice there.
//! - `#aborted()` says that the condition of the `abort when` in front of the line ended its steps.
//! - `#following()` is the closure that the next step behind it makes: “Call the following procedure with the 'text' element node.” (SVG 2 §11.5)
//!   The closure is made right before the call then, under the number that its step has.
//! - `#anythingElse()` is what the last case of the algorithm does: “act as described in the *"anything else"* entry below” (HTML §13.2.6.4), and
//!   `#asInCase(9)` what is under its step 9. The step gets a copy of those steps, which keep their numbers.
//! - `#goTo(2)` is “return to step 2”, a step of the whole algorithm, `#goTo(5, 10)` one inside of its step 5, and `#goBack()` “return to the previous step” of the same list. That step gets a
//!   label, and they become a `jump`.
//! - `restFrom("fetch")` is a closure with the steps from the one with this label on: “the rest of this algorithm starting with the step labeled
//!   _Fetch_” (HTML §4.8.8). A step that runs later, in the closure of a `rest()`, can also jump to a label in front of it (HTML §4.8.11.5).
//! - `stepsOf(7)` is the closure that step 7 makes, or one with the steps under it, for a step that names them and is not behind it: “run the first
//!   appropriate steps from the media data processing steps list below” (HTML §4.8.11.5). `restFrom(3, 6)` names a step by its place too.
//! - `earlier set x = Op(x)` is what a paragraph behind some steps says of a value that one of them gave: “User agents may limit values of _σ_ to
//!   an implementation-specific maximum value” (HTML §4.12.5.1.19), behind the step that uses _σ_. It is done right after _x_ has its value.
//!
//! The step before is the one in front of it in the same list, and has to call something. Where that is not so, the words mean something else, and
//! the steps are refused.

use std::collections::BTreeSet;

use anyhow::{Context, Result, bail, ensure};

use crate::given::given_by;
use crate::term::{BEFORE, Line, SEVERAL, Term};

/// The words of the notation that `settle` puts something else in for, beside `rest()`, which stands where a call does. No primitive of the machine has such a name.
pub const WORDS: &[&str] = &[
    "threw",
    "exception",
    "result",
    "target",
    "aborted",
    "following",
    "anythingElse",
    "asInCase",
    "goTo",
    "goBack",
];

/// The steps after a line with `rest()`, which have their numbers in the list that they are in: the place of that list in the algorithm and the
/// number of the first of them are its parts.
pub const FOLLOWING: &str = "following";

/// Some steps that keep the numbers that they have in the list at a place.
fn following(place: &[usize], first: usize, body: Vec<Line>) -> Line {
    let place = place.iter().map(|n| Term::word(n.to_string())).collect();
    Line {
        label: None,
        step: Term::node(FOLLOWING, vec![Term::List(place), Term::word(first.to_string())]),
        body,
    }
}

/// The place of the list that such steps are in, and the number of the first.
pub fn place_of(parts: &[Term]) -> Option<(Vec<usize>, usize)> {
    let [place, first] = parts else { return None };
    let number = |term: &Term| term.text().parse().ok();
    Some((place.parts().iter().map(number).collect::<Option<_>>()?, number(first)?))
}

/// What “this throws”, “that exception” and “the result” are about at some place.
#[derive(Clone, Default)]
struct About {
    /// The alias with the completion of the step.
    completion: Option<Term>,
    /// What it gave.
    result: Option<Term>,
    /// What the last step set that sets something: “Otherwise, set it to null.”
    target: Option<Term>,
    /// The alias that says whether the steps in front of the line were aborted.
    aborted: Option<Term>,
}

/// Where a step is in a list: its line, the one inside it (`in one step`), whether it is behind a condition, and which it is of several on the line.
/// The condition of a line has the place of the line. `branch` is the part of an “if” with its “else” on one line that the words after it are about.
#[derive(Clone, Copy, PartialEq)]
struct At {
    line: usize,
    inner: Option<usize>,
    behind: bool,
    nth: Option<usize>,
    branch: Option<usize>,
}

/// What a step asks for.
#[derive(Default)]
struct Asked {
    threw: bool,
    exception: bool,
    result: bool,
    target: bool,
    aborted: bool,
    /// The name that it gives to the exception.
    name: Option<String>,
}

impl Asked {
    fn any(&self) -> bool {
        self.threw || self.exception || self.result || self.target || self.aborted
    }

    fn of(term: &Term, out: &mut Asked) {
        // The steps under the line are asked by themselves.
        if let Term::Node("pred" | "prim", parts) = term {
            match parts[0].text() {
                "threw" => {
                    out.threw = true;
                    out.name = parts[1].parts().first().map(|name| name.parts()[0].text().to_string());
                }
                "exception" => out.exception = true,
                "result" => out.result = true,
                "target" => out.target = true,
                "aborted" => out.aborted = true,
                _ => {}
            }
        }
        term.parts().iter().for_each(|part| Asked::of(part, out));
    }
}

/// The part of a step on one line with its condition that is the step.
fn behind(step: &Term) -> Option<usize> {
    match step {
        Term::Node("ifthen" | "elseifthen" | "ifgoeson" | "elseifgoeson", _) => Some(1),
        Term::Node("elsedo" | "goeson", _) => Some(0),
        Term::Node("foreachdo", _) => Some(2),
        _ => None,
    }
}

fn is_else(step: &Term) -> bool {
    matches!(step, Term::Node("elseif" | "elseifthen" | "elseifgoeson" | "else" | "elsedo", _))
}

fn part_of(term: &mut Term, i: usize) -> &mut Term {
    match term {
        Term::Node(_, parts) | Term::List(parts) => &mut parts[i],
        other => panic!("no parts: {other:?}"),
    }
}

/// The places of a list in the order in which they are read: the condition of a line, and then its steps.
fn places(lines: &[Line]) -> Vec<At> {
    fn of(line: &Line, at: At, out: &mut Vec<At>) {
        let (step, at) = match behind(&line.step) {
            Some(i) => {
                out.push(at);
                (&line.step.parts()[i], At { behind: true, ..at })
            }
            None => (&line.step, at),
        };
        match step {
            Term::Node("steps", parts) => {
                out.extend((0..parts[0].parts().len()).map(|n| At { nth: Some(n), ..at }))
            }
            _ => out.push(at),
        }
    }
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let at = At { line: i, inner: None, behind: false, nth: None, branch: None };
        match line.step.is(SEVERAL) {
            true => line
                .body
                .iter()
                .enumerate()
                .for_each(|(n, inner)| of(inner, At { inner: Some(n), ..at }, &mut out)),
            false => of(line, at, &mut out),
        }
    }
    out
}

fn line_at(lines: &mut [Line], at: At) -> &mut Line {
    let line = &mut lines[at.line];
    match at.inner {
        Some(n) => &mut line.body[n],
        None => line,
    }
}

fn step_at(lines: &mut [Line], at: At) -> &mut Term {
    let mut term = &mut line_at(lines, at).step;
    if at.behind {
        let i = behind(term).expect("a step behind a condition");
        term = part_of(term, i);
    }
    let term = match at.nth {
        Some(n) => part_of(part_of(term, 0), n),
        None => term,
    };
    match at.branch {
        Some(n) => part_of(term, n),
        None => term,
    }
}

/// The place of what a step computes, for the words after it. “Let _x_ be the result of running _steps_, if _steps_ was given, or null otherwise. If this throws an exception, …” is about the one branch that
/// computes something; when both do, nobody can say which is meant.
fn computing(lines: &mut [Line], at: At) -> Option<At> {
    let at = match step_at(lines, at) {
        Term::Node("ifthenelse", parts) => {
            let mut branches = (1..=2).filter(|&n| computed(&parts[n]).is_some());
            let branch = branches.next().filter(|_| branches.next().is_none())?;
            At { branch: Some(branch), ..at }
        }
        _ => at,
    };
    computed(step_at(lines, at)).is_some().then_some(at)
}

fn var(name: &str) -> Term {
    Term::node("var", vec![Term::word(name)])
}

fn call(name: &str, args: Vec<Term>) -> Term {
    Term::node("call", vec![Term::word(name), Term::List(args)])
}

fn value_of(completion: &Term) -> Term {
    Term::node("field", vec![completion.clone(), Term::word("Value")])
}

fn is_a_throw(completion: &Term) -> Term {
    Term::node(
        "isa",
        vec![
            completion.clone(),
            Term::node("tcompletion", vec![Term::word("throw"), Term::node("tany", vec![])]),
        ],
    )
}

fn steps(all: Vec<Term>) -> Term {
    Term::node("steps", vec![Term::List(all)])
}

fn has(term: &Term, heads: &[&str]) -> bool {
    matches!(term, Term::Node(head, _) if heads.contains(head))
        || term.parts().iter().any(|part| has(part, heads))
}

/// Whether a step asks whether the steps in front of it were aborted.
fn has_aborted(term: &Term) -> bool {
    matches!(term, Term::Node("pred", parts) if parts[0].text() == "aborted")
        || term.parts().iter().any(has_aborted)
}

/// The value that a step computes, if it does: “set _x_ to 0” has no result to speak of.
fn computed(step: &Term) -> Option<&Term> {
    let value = match step {
        Term::Node("let" | "set" | "lets", parts) => &parts[1],
        Term::Node("perform", parts) => &parts[0],
        _ => return None,
    };
    has(value, &["call", "apply", "sdo", "prim"]).then_some(value)
}

/// The completion of a value: what a `?` in it returns stays in it.
fn completion_of(value: &Term) -> Result<Term> {
    let plain = match value {
        Term::Node("try" | "bang", parts) => &parts[0],
        other => other,
    };
    if matches!(plain, Term::Node("call" | "apply", _)) && !has(plain, &["try"]) {
        return Ok(call("Completion", vec![plain.clone()]));
    }
    ensure!(
        !has(value, &["closure"]),
        "something else in the step before can throw than what has the steps under it"
    );
    let inline =
        crate::parse::inline(Term::List(vec![Term::node("return", vec![value.clone()])]), Term::List(vec![]));
    Ok(call("Completion", vec![call(crate::lean::RUN_STEPS, vec![inline])]))
}

/// What a term says, with what it is about put in.
fn answered(term: &Term, about: &About) -> Term {
    match term {
        Term::Node("pred" | "prim", parts) if parts[0].text() == "threw" => {
            is_a_throw(about.completion.as_ref().expect("asked for"))
        }
        Term::Node("prim" | "pred", parts) if parts[0].text() == "exception" => {
            value_of(about.completion.as_ref().expect("asked for"))
        }
        Term::Node("prim" | "pred", parts) if parts[0].text() == "result" => {
            about.result.clone().expect("asked for")
        }
        Term::Node("prim" | "pred", parts) if parts[0].text() == "target" => {
            about.target.clone().expect("asked for")
        }
        Term::Node("pred", parts) if parts[0].text() == "aborted" => {
            Term::node("is", vec![about.aborted.clone().expect("asked for"), Term::node("true", vec![])])
        }
        Term::Node(head, parts) => Term::Node(head, parts.iter().map(|part| answered(part, about)).collect()),
        Term::List(parts) => Term::List(parts.iter().map(|part| answered(part, about)).collect()),
        other => other.clone(),
    }
}

/// Steps that run before a list, which the others do not count.
fn in_front(lines: &mut Vec<Line>, step: Term) {
    match lines.last_mut() {
        Some(last) if last.step.is(BEFORE) => last.body.push(Line::of(step)),
        _ => lines.push(Line { label: None, step: Term::node(BEFORE, vec![]), body: vec![Line::of(step)] }),
    }
}

/// Goes over an algorithm.
struct Settling {
    /// The aliases that it has made.
    made: BTreeSet<String>,
    /// The lines that say something of a step that is not there, by their places, when they are only looked for.
    wrong: Option<Vec<Vec<usize>>>,
}

impl Settling {
    fn alias(&mut self, place: &str) -> Term {
        let name = (1..).map(|n| {
            if n == 1 { format!("what step {place} gives") } else { format!("what step {place} gives, {n}") }
        });
        let name = name.into_iter().find(|name| self.made.insert(name.clone())).expect("numbers do not end");
        var(&name)
    }

    /// What a step at `at` asks about: the step before, which changes for it, or what the one before it asked about.
    fn about(
        &mut self,
        lines: &mut Vec<Line>,
        asked: &Asked,
        before: Option<At>,
        known: &About,
        (path, first): (&[usize], usize),
    ) -> Result<About> {
        let one = before.and_then(|at| computing(lines, at));
        ensure!(!asked.target || known.target.is_some(), "nothing before it sets something");
        ensure!(!asked.aborted || known.aborted.is_some(), "no steps in front of it can be aborted");
        if let Some(at) = one
            && (asked.threw || asked.result)
        {
            let place = path
                .iter()
                .copied()
                .chain([first + at.line])
                .map(|n| n.to_string())
                .collect::<Vec<_>>()
                .join(".");
            let is_sure = !at.behind && at.branch.is_none() && !is_else(&line_at(lines, at).step);
            let step = step_at(lines, at);
            let (about, made) = match (&*step, asked.threw) {
                (Term::Node(head, parts), true) => {
                    let it = self.alias(&place);
                    let first = Term::node(
                        "let",
                        vec![
                            Term::word(it.parts()[0].text()),
                            completion_of(computed(step).expect("just seen"))?,
                        ],
                    );
                    let mut all = vec![first];
                    if *head != "perform" {
                        let gets = Term::Node(head, vec![parts[0].clone(), value_of(&it)]);
                        all.push(Term::node("ifthen", vec![Term::node("not", vec![is_a_throw(&it)]), gets]));
                    }
                    (
                        About {
                            result: Some(value_of(&it)),
                            completion: Some(it.clone()),
                            target: known.target.clone(),
                            aborted: known.aborted.clone(),
                        },
                        Some((it, steps(all))),
                    )
                }
                (Term::Node("perform", parts), false) => {
                    let it = self.alias(&place);
                    let step = Term::node("let", vec![Term::word(it.parts()[0].text()), parts[0].clone()]);
                    (
                        About {
                            completion: None,
                            result: Some(it.clone()),
                            target: known.target.clone(),
                            aborted: known.aborted.clone(),
                        },
                        Some((it, step)),
                    )
                }
                (Term::Node("let", parts), false) => (
                    About {
                        completion: None,
                        result: Some(var(parts[0].text())),
                        target: known.target.clone(),
                        aborted: known.aborted.clone(),
                    },
                    None,
                ),
                (Term::Node("set", parts), false) => (
                    About {
                        completion: None,
                        result: Some(parts[0].clone()),
                        target: known.target.clone(),
                        aborted: known.aborted.clone(),
                    },
                    None,
                ),
                // “Let _a_ and _b_ be the result of …. If this returns failure, …”: they are what is in a list.
                (Term::Node("lets", parts), false) => {
                    let it = self.alias(&place);
                    let first = Term::node("let", vec![Term::word(it.parts()[0].text()), parts[1].clone()]);
                    let is_a_list =
                        Term::node("isa", vec![it.clone(), Term::node("tname", vec![Term::word("List")])]);
                    let gets = Term::node(
                        "ifthen",
                        vec![is_a_list, Term::node("lets", vec![parts[0].clone(), it.clone()])],
                    );
                    (
                        About {
                            completion: None,
                            result: Some(it.clone()),
                            target: known.target.clone(),
                            aborted: known.aborted.clone(),
                        },
                        Some((it, steps(vec![first, gets]))),
                    )
                }
                _ => bail!("the step before computes nothing"),
            };
            if let Some((it, changed)) = made {
                *step = changed;
                if !is_sure {
                    in_front(
                        lines,
                        Term::node(
                            "let",
                            vec![
                                Term::word(it.parts()[0].text()),
                                Term::node("enum", vec![Term::word("unused")]),
                            ],
                        ),
                    );
                }
            }
            return Ok(about);
        }
        ensure!(
            !(asked.threw || asked.exception) || known.completion.is_some(),
            "nothing before it says what throws"
        );
        ensure!(!asked.result || known.result.is_some(), "nothing before it has a result");
        ensure!(!asked.target || known.target.is_some(), "nothing before it sets something");
        Ok(known.clone())
    }

    /// Goes over a list of steps, the first of which is the step `first` at `path`.
    fn list(&mut self, lines: &mut Vec<Line>, outer: &About, path: &[usize], first: usize) -> Result<()> {
        let mut known = outer.clone();
        // Every series that can be aborted has an alias for whether it was.
        for (i, line) in lines.iter_mut().enumerate() {
            if let Term::Node("abortwhen", parts) = &mut line.step
                && parts.len() == 1
            {
                let place = path
                    .iter()
                    .copied()
                    .chain([first + i])
                    .map(|n| n.to_string())
                    .collect::<Vec<_>>()
                    .join(".");
                let alias = format!("whether step {place} was aborted");
                self.made.insert(alias.clone());
                parts.push(Term::word(alias));
            }
        }
        let mut before: Option<At> = None;
        // The step before an “if”, for the “otherwise” after it.
        let mut chain: (Option<At>, About) = (None, outer.clone());
        let mut names: Vec<(At, String, Term)> = Vec::new();
        // The line whose condition is about the step before it.
        let mut about_before = None;
        let all = places(lines);
        for (i, &at) in all.iter().enumerate() {
            let is_first = i == 0 || (all[i - 1].line, all[i - 1].inner) != (at.line, at.inner);
            let step = line_at(lines, at).step.clone();
            let is_condition =
                !at.behind && behind(&step).is_some() || matches!(step, Term::Node("if" | "elseif", _));
            if is_first {
                // “the subsequent step can be annotated to run if aborted”
                let one_before = at
                    .line
                    .checked_sub(1)
                    .filter(|_| at.inner.is_none_or(|n| n == 0))
                    .map(|line| &lines[line].step);
                known.aborted = match one_before {
                    Some(Term::Node("abortwhen", parts)) => Some(var(parts[1].text())),
                    Some(before) if is_else(&step) || has_aborted(before) => {
                        known.aborted.take().or(chain.1.aborted.clone())
                    }
                    _ => None,
                };
                chain.1.aborted.clone_from(&known.aborted);
                match is_else(&step) {
                    true => (before, known) = chain.clone(),
                    false => chain = (before, known.clone()),
                }
            }
            let mut asked = Asked::default();
            match behind(&step) {
                Some(n) if !at.behind => step
                    .parts()
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != n)
                    .for_each(|(_, part)| Asked::of(part, &mut asked)),
                _ => Asked::of(step_at(lines, at), &mut asked),
            }
            if asked.any() {
                // “If the value of _x_ is not null, set _y_ to that value.” is about the value in the condition, and not about the step before.
                let condition = behind(&step).filter(|_| at.behind).map(|n| {
                    step.parts()
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| *i != n)
                        .any(|(_, part)| has(part, &["call"]))
                });
                let is_ambiguous = asked.result
                    && condition == Some(true)
                    && before.is_none_or(|before| before.line != at.line || !before.behind)
                    && !{
                        let mut of_condition = Asked::default();
                        let n = behind(&step).expect("it is behind one");
                        step.parts()
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| *i != n)
                            .for_each(|(_, part)| Asked::of(part, &mut of_condition));
                        of_condition.any()
                    };
                let about = if is_ambiguous {
                    Err(anyhow::anyhow!("its condition computes something as well"))
                } else {
                    self.about(lines, &asked, before, &known, (path, first))
                };
                match about {
                    Ok(about) => known = about,
                    Err(why) => {
                        let place: Vec<usize> = path.iter().copied().chain([first + at.line]).collect();
                        match &mut self.wrong {
                            Some(wrong) => wrong.push(place),
                            None => bail!(
                                "step {}: {why}",
                                place.iter().map(usize::to_string).collect::<Vec<_>>().join(".")
                            ),
                        }
                        continue;
                    }
                }
                // What stands behind the condition is asked by itself.
                match behind(&step).filter(|_| !at.behind) {
                    Some(n) => {
                        let term = &mut line_at(lines, at).step;
                        for i in (0..term.parts().len()).filter(|i| *i != n) {
                            let part = part_of(term, i);
                            *part = answered(part, &known);
                        }
                    }
                    None => {
                        let term = step_at(lines, at);
                        *term = answered(term, &known);
                    }
                }
                if let Some(name) = asked.name.clone() {
                    names.push((at, name, value_of(known.completion.as_ref().expect("it was asked for"))));
                }
            }
            // What it sets, for “set it to” in the next one, also in an “otherwise”.
            let sets = match step_at(lines, at) {
                Term::Node("set", parts) => Some(parts[0].clone()),
                Term::Node("let", parts) => Some(var(parts[0].text())),
                _ => None,
            };
            if let Some(target) = sets {
                known.target = Some(target.clone());
                chain.1.target = Some(target);
            }
            if is_condition {
                chain.1 = known.clone();
                about_before = asked.any().then_some((at.line, at.inner));
            } else {
                before = Some(at);
            }
            // The steps under the line, and what the next line can still ask for.
            let is_last = all.get(i + 1).is_none_or(|next| (next.line, next.inner) != (at.line, at.inner));
            if is_last {
                let mut asked = Asked::default();
                Asked::of(&step, &mut asked);
                if !asked.any() && !is_else(&step) {
                    known = About { target: known.target.clone(), ..outer.clone() };
                }
                // “For each _x_ of _xs_, do it. If this throws an exception, …”: what a loop on the line does is done many times, and no step
                // after it can be about one of them.
                if has(&step, &["foreachdo"]) {
                    (before, known) = (None, outer.clone());
                    chain = (None, outer.clone());
                }
                // “If this throws an exception, report it. If it returned false, …” is about the same step twice.
                if about_before == Some((at.line, at.inner)) {
                    before = None;
                }
                let path: Vec<usize> = path.iter().copied().chain([first + at.line]).collect();
                let line = line_at(lines, at);
                let mut body = std::mem::take(&mut line.body);
                let (path, first) = match &line.step {
                    Term::Node(FOLLOWING, parts) => place_of(parts).context("the place of some steps")?,
                    _ => (path, 1),
                };
                self.list(&mut body, &known, &path, first)?;
                line_at(lines, at).body = body;
            }
        }
        for (at, name, value) in names {
            let line = line_at(lines, at);
            let first = Term::node("let", vec![Term::word(name), value]);
            match behind(&line.step) {
                Some(n) => {
                    let step = part_of(&mut line.step, n);
                    *step = steps(vec![first, step.clone()]);
                }
                None => in_front(&mut line.body, first),
            }
        }
        Ok(())
    }
}

/// Whether some steps, or those under them, have `rest()`.
fn has_the_rest(lines: &[Line]) -> bool {
    lines.iter().any(|line| has(&line.step, &["rest"]) || has_the_rest(&line.body))
}

/// Whether nothing runs after a step, as after “Return _x_.”
fn ends_all(step: &Term) -> bool {
    match step {
        Term::Node("steps", parts) => parts[0].parts().last().is_some_and(ends_all),
        step => step.is("return") || step.is("throw"),
    }
}

/// Whether some `rest()` is in a part of a step with one of these heads.
fn has_the_rest_in(step: &Term, heads: &[&str]) -> bool {
    matches!(step, Term::Node(head, _) if heads.contains(head)) && has(step, &["rest"])
        || step.parts().iter().any(|part| has_the_rest_in(part, heads))
}

/// Give each `rest()` the steps after its line: a closure with them.
///
/// `after` are the steps that run when the list is done, if there is nothing else that it is in: “If _c_, then: Return _p_ and perform the
/// remaining steps in parallel.” is about those after the whole “if” too. They stay where they are, for the other case, and the closure has a
/// copy of them. The first of the lines is the step `first` of the list at `path`.
fn take_the_rest(lines: &mut Vec<Line>, after: Option<&[Line]>, path: &[usize], first: usize) -> Result<()> {
    fn closure(term: &mut Term, found: &mut usize) {
        if let Term::Node("rest", params) = term {
            *found += 1;
            *term = Term::node("closure", vec![params[0].clone(), Term::List(vec![])]);
            return;
        }
        if let Term::Node(_, parts) | Term::List(parts) = term {
            parts.iter_mut().for_each(|part| closure(part, found));
        }
    }
    // The steps from a line on, as they are in the text, and those after the list.
    let rest_from = |lines: &[Line], from: usize| -> Vec<Line> {
        let own = &lines[from..];
        let own = (!own.is_empty()).then(|| following(path, first + from, own.to_vec()));
        own.into_iter().chain(after.unwrap_or_default().iter().cloned()).collect()
    };
    let mut i = 0;
    while i < lines.len() {
        // What follows an “if” is behind its last “otherwise”.
        let next = (i + 1..lines.len()).find(|&n| !is_else(&lines[n].step)).unwrap_or(lines.len());
        if has(&lines[i].step, &["rest"]) {
            ensure!(
                after.is_some(),
                "`rest()` is for the steps after a line of the whole algorithm, and not of a list inside"
            );
            ensure!(lines[i].body.is_empty(), "`rest()` and steps under its line");
            ensure!(
                !has_the_rest_in(&lines[i].step, &["foreachdo", "whiledo"]),
                "`rest()` in a loop on its line"
            );
            ensure!(
                !has_the_rest_in(&lines[i].step, &["ifthenelse"]),
                "`rest()` in an “if” with its “else” on one line"
            );
            let does = behind(&lines[i].step);
            let is_behind = does.is_some();
            let rest = rest_from(lines, if is_behind { next } else { i + 1 });
            // Behind a condition nobody else runs the steps after it only when the case ends here.
            let goes_on = if is_behind { !rest.is_empty() } else { !after.unwrap_or_default().is_empty() };
            let step = does.map_or(&lines[i].step, |n| &lines[i].step.parts()[n]);
            ensure!(
                !goes_on || ends_all(step),
                "`rest()` behind a condition, and then the same steps again: no “return” ends the case"
            );
            let mut body = with_their_rest(&rest)?;
            if body.is_empty() {
                body.push(Line::of(Term::node(
                    "return",
                    vec![Term::node("enum", vec![Term::word("unused")])],
                )));
            }
            let mut found = 0;
            closure(&mut lines[i].step, &mut found);
            ensure!(found == 1, "two times `rest()` in a step");
            lines[i].body = body;
            // Without a condition nothing else runs them.
            if !is_behind {
                lines.truncate(i + 1);
                return Ok(());
            }
            i += 1;
            continue;
        }
        // The sentences of a step are in the list around it.
        ensure!(
            !lines[i].step.is(SEVERAL) || lines[i].body.iter().all(|inner| !has(&inner.step, &["rest"])),
            "`rest()` in one of several sentences"
        );
        if has_the_rest(&lines[i].body) {
            let is_block = matches!(lines[i].step, Term::Node("if" | "elseif" | "else" | "goeson", _))
                && after.is_some();
            let inner = match has(&lines[i].step, &["closure"]) {
                true => Some(vec![]),
                false => is_block.then(|| rest_from(lines, next)),
            };
            let here: Vec<usize> = path.iter().copied().chain([first + i]).collect();
            take_the_rest(&mut lines[i].body, inner.as_deref(), &here, 1)?;
        }
        i += 1;
    }
    Ok(())
}

/// Steps that keep the places that they have in the text, as those of a closure: they can have a `rest()` of their own, which is about all that comes after
/// it. Nothing comes after a “return”.
fn with_their_rest(rest: &[Line]) -> Result<Vec<Line>> {
    let mut body = Vec::new();
    for (n, mut one) in rest.iter().cloned().enumerate() {
        let Term::Node(FOLLOWING, parts) = &one.step else { unreachable!("they are made here") };
        let (place, first) = place_of(parts).context("the place of the steps")?;
        let is_the_end = one.body.last().is_some_and(|line| ends_all(&line.step));
        take_the_rest(&mut one.body, Some(&rest[n + 1..]), &place, first)?;
        body.push(one);
        if is_the_end {
            break;
        }
    }
    Ok(body)
}

/// The lines with `rest()` where the steps after them are not those of a whole algorithm or closure.
fn rest_elsewhere(lines: &[Line], is_whole: bool, path: &[usize], out: &mut Vec<Vec<usize>>) {
    for (i, line) in lines.iter().enumerate() {
        let path: Vec<usize> = path.iter().copied().chain([i + 1]).collect();
        let is_in_several =
            line.step.is(SEVERAL) && line.body.iter().any(|inner| has(&inner.step, &["rest"]));
        if is_in_several || has(&line.step, &["rest"]) && (!is_whole || !line.body.is_empty()) {
            out.push(path);
        } else {
            // What stands under “and then” goes on with the line, and the steps behind the line with both.
            let goes_on = is_whole && matches!(line.step, Term::Node("if" | "elseif" | "else" | "goeson", _));
            rest_elsewhere(&line.body, goes_on || has(&line.step, &["closure"]), &path, out);
        }
    }
}

/// `earlier set x = e` belongs to the last step in front of it that gives _x_ a value. Its own line says nothing more. That step has to be in the
/// same list: behind one that is under a condition or in a loop, _x_ can still have the value of another step, which would stay as it is. The
/// places of those for which there is no such step.
fn say_earlier(lines: &mut [Line], path: &[usize], wrong: &mut Vec<Vec<usize>>) {
    for i in 0..lines.len() {
        let place: Vec<usize> = path.iter().copied().chain([i + 1]).collect();
        say_earlier(&mut lines[i].body, &place, wrong);
        let Term::Node("earlier", parts) = &lines[i].step else { continue };
        let set = parts[0].clone();
        let gives = |line: &Line| match (&line.step, &set) {
            (Term::Node("let", own), Term::Node("set", parts)) => parts[0] == var(own[0].text()),
            (Term::Node("set", own), Term::Node("set", parts)) => parts[0] == own[0],
            _ => false,
        };
        let name = &set.parts()[0];
        match lines[..i].iter().rposition(|line| may_give(line, name)).filter(|at| gives(&lines[*at])) {
            Some(at) => {
                lines[at].step = steps(vec![lines[at].step.clone(), set]);
                lines[i].step = Term::node("note", vec![Term::word("It is said of an earlier step.")]);
            }
            None => wrong.push(place),
        }
    }
}

/// Whether a line, or a step under it, can give a name a value.
fn may_give(line: &Line, name: &Term) -> bool {
    given_by(&line.step).iter().any(|given| *name == var(given))
        || line.body.iter().any(|inner| may_give(inner, name))
}

/// The steps with `#following()`, each with the place of the next one that makes a closure and gives it a name. Those that have none go to `wrong`.
fn procedures(
    all: &[Line],
    lines: &[Line],
    path: &[usize],
    waiting: &mut Vec<Vec<usize>>,
    out: &mut Vec<Procedure>,
    wrong: &mut Vec<Vec<usize>>,
) {
    for (i, line) in lines.iter().enumerate() {
        let place: Vec<usize> = path.iter().copied().chain([i + 1]).collect();
        let is_one = |line: &Line| has_prim(&line.step, "following");
        if is_one(line) {
            waiting.push(place.clone());
        } else if let Term::Node("let", parts) = &line.step
            && parts[1].is("closure")
            && !waiting.is_empty()
        {
            let name = parts[0].text().to_string();
            // The steps behind a condition or in a loop do not always run, and the closure would not always be there.
            let is_always = |call: &Vec<usize>| {
                let same = call.iter().zip(&place).take_while(|(a, b)| a == b).count();
                (same + 1..call.len()).all(|end| found_at(all, &call[..end]).step.is("parts"))
            };
            let (calls, others) = std::mem::take(waiting).into_iter().partition(is_always);
            out.push(Procedure { calls, at: place.clone(), name });
            wrong.extend(others);
        }
        if has(&line.step, &["closure"]) {
            // The steps of a closure run at another time.
            let mut own = Vec::new();
            procedures(all, &line.body, &place, &mut own, out, wrong);
            wrong.append(&mut own);
        } else if line.step.is(SEVERAL) && line.body.iter().any(is_one) {
            wrong.push(place);
        } else {
            procedures(all, &line.body, &place, waiting, out, wrong);
        }
    }
}

/// A closure that steps in front of it call: the places of the calls, that of the closure, and its name.
struct Procedure {
    calls: Vec<Vec<usize>>,
    at: Vec<usize>,
    name: String,
}

fn has_prim(term: &Term, name: &str) -> bool {
    matches!(term, Term::Node("prim", parts) if parts[0].text() == name)
        || term.parts().iter().any(|part| has_prim(part, name))
}

fn with_prim(term: &Term, name: &str, value: &Term) -> Term {
    match term {
        Term::Node("prim", parts) if parts[0].text() == name => value.clone(),
        Term::Node(head, parts) => {
            Term::Node(head, parts.iter().map(|part| with_prim(part, name, value)).collect())
        }
        Term::List(parts) => Term::List(parts.iter().map(|part| with_prim(part, name, value)).collect()),
        other => other.clone(),
    }
}

/// The line at a place, which is there.
fn found_at<'l>(lines: &'l [Line], place: &[usize]) -> &'l Line {
    let (first, rest) = place.split_first().expect("a place has a number");
    if rest.is_empty() { &lines[first - 1] } else { found_at(&lines[first - 1].body, rest) }
}

/// The same, to change it.
fn at_place<'l>(lines: &'l mut [Line], place: &[usize]) -> &'l mut Line {
    let (first, rest) = place.split_first().expect("a place has a number");
    let line = &mut lines[first - 1];
    if rest.is_empty() { line } else { at_place(&mut line.body, rest) }
}

/// Make each closure that the steps before it call where the first of them does. The places of those that nothing follows.
fn say_procedures(lines: &mut [Line]) -> Vec<Vec<usize>> {
    let (mut waiting, mut found, mut wrong) = (Vec::new(), Vec::new(), Vec::new());
    procedures(lines, lines, &[], &mut waiting, &mut found, &mut wrong);
    wrong.append(&mut waiting);
    for Procedure { calls, at, name } in found.into_iter().filter(|found| !found.calls.is_empty()) {
        let said = Line::of(Term::node("note", vec![Term::word("It is said for an earlier step.")]));
        let made = std::mem::replace(at_place(lines, &at), said);
        let (last, list) = at.split_last().expect("a place has a number");
        for call in &calls {
            let line = at_place(lines, call);
            line.step = with_prim(&line.step, "following", &var(&name));
        }
        let first = at_place(lines, &calls[0]);
        let own = Line { label: None, step: first.step.clone(), body: std::mem::take(&mut first.body) };
        first.step = Term::node(SEVERAL, vec![]);
        first.body = vec![following(list, *last, vec![made]), own];
    }
    wrong
}

/// Which case of the algorithm a step says to do as: “act as described in the *"anything else"* entry below”. The number of its step, and 0 for the last.
fn case_of(step: &Term) -> Option<usize> {
    let Term::Node("act", parts) = step else { return None };
    match (parts[0].text(), parts[1].parts()) {
        ("anythingElse", []) => Some(0),
        ("asInCase", [Term::Node("math", n)]) => n[0].text().parse().ok(),
        _ => None,
    }
}

/// Whether some step says so, or one on the same line or under it.
fn names_a_case(line: &Line) -> bool {
    fn in_term(term: &Term) -> bool {
        case_of(term).is_some() || term.parts().iter().any(in_term)
    }
    in_term(&line.step) || line.body.iter().any(names_a_case)
}

/// Give each step that says to do as in another case of the algorithm a copy of the steps of that one.
fn say_cases(lines: &mut [Line]) -> Result<()> {
    /// The steps of a line, one for each, those of the cases in the places of the words for them.
    fn does(step: &Term, all: &[Line]) -> Result<Vec<Line>> {
        if let Term::Node("steps", parts) = step {
            return Ok(parts[0]
                .parts()
                .iter()
                .map(|one| does(one, all))
                .collect::<Result<Vec<_>>>()?
                .concat());
        }
        // “If _c_, then do this. Otherwise, treat it as per the *"anything else"* entry below.” (HTML §13.2.5.11)
        if let Term::Node("ifthenelse", parts) = step
            && names_a_case(&Line::of(step.clone()))
        {
            let part = |head: Term, step: &Term| -> Result<Line> {
                Ok(Line { body: does(step, all)?, ..Line::of(head) })
            };
            return Ok(vec![
                part(Term::node("if", vec![parts[0].clone()]), &parts[1])?,
                part(Term::node("else", vec![]), &parts[2])?,
            ]);
        }
        let Some(asked) = case_of(step) else { return Ok(vec![Line::of(step.clone())]) };
        let number = if asked == 0 { all.len() } else { asked };
        let case = number.checked_sub(1).and_then(|at| all.get(at));
        let case = case.with_context(|| format!("no step {number}, whose case another step names"))?;
        let body = match &case.step {
            Term::Node("else" | "if" | "elseif", _) if asked != 0 || case.step.is("else") => {
                case.body.clone()
            }
            Term::Node("elsedo", parts) => does(&parts[0], &[])?,
            Term::Node("ifthen" | "elseifthen", parts) if asked != 0 => does(&parts[1], &[])?,
            _ => bail!("step {number} is no case that another step could name"),
        };
        ensure!(
            !body.iter().any(names_a_case),
            "step {number}, whose case another step names, names one itself"
        );
        Ok(vec![following(&[number], 1, body)])
    }
    fn go(lines: &mut [Line], all: &[Line]) -> Result<()> {
        for line in lines {
            go(&mut line.body, all)?;
            if !names_a_case(&Line { body: vec![], ..line.clone() }) {
                continue;
            }
            let (head, then) = match &line.step {
                Term::Node("elsedo", parts) => (Term::node("else", vec![]), parts[0].clone()),
                Term::Node("ifthen", parts) => (Term::node("if", vec![parts[0].clone()]), parts[1].clone()),
                Term::Node("elseifthen", parts) => {
                    (Term::node("elseif", vec![parts[0].clone()]), parts[1].clone())
                }
                step => (Term::node(SEVERAL, vec![]), step.clone()),
            };
            ensure!(line.body.is_empty(), "steps under a line that names a case");
            line.body = does(&then, all)?;
            line.step = head;
        }
        Ok(())
    }
    let all = lines.to_vec();
    go(lines, &all)
}

/// Make “return to step 2” and “return to the previous step” jumps to a step that has a label.
fn say_numbers(lines: &mut [Line]) -> Result<()> {
    /// The places of the steps that some say to go to, by their list and number, and the words changed to a jump.
    fn go(step: &mut Term, own: &[usize], found: &mut BTreeSet<Vec<usize>>) -> Result<()> {
        let numbers = |parts: &[Term]| {
            let number = |part: &Term| part.parts().first().and_then(|n| n.text().parse().ok());
            parts.iter().map(number).collect::<Option<Vec<usize>>>().context("the place of a step is numbers")
        };
        if let Term::Node("restfrom" | "stepsof", parts) = step
            && let [Term::Node("math", _), ..] = parts[0].parts()
        {
            let to = numbers(parts[0].parts())?;
            parts[0] = Term::List(vec![Term::node("string", vec![Term::word(label_at(&to))])]);
            found.insert(to);
            return Ok(());
        }
        if let Term::Node("act", parts) = step {
            let to = match (parts[0].text(), parts[1].parts()) {
                ("goTo", [Term::Node("math", _), ..]) => numbers(parts[1].parts())?,
                ("goBack", []) => {
                    let (last, list) = own.split_last().expect("a step has a place");
                    ensure!(*last > 1, "no step before the first one of a list");
                    [list, &[last - 1]].concat()
                }
                _ => return Ok(()),
            };
            *step = Term::node("jumpto", vec![Term::word(label_at(&to))]);
            found.insert(to);
            return Ok(());
        }
        if let Term::Node(_, parts) | Term::List(parts) = step {
            for part in parts {
                go(part, own, found)?;
            }
        }
        Ok(())
    }
    fn label_at(place: &[usize]) -> String {
        format!("step {}", place.iter().map(usize::to_string).collect::<Vec<_>>().join("."))
    }
    fn all(lines: &mut [Line], path: &[usize], found: &mut BTreeSet<Vec<usize>>) -> Result<()> {
        for (i, line) in lines.iter_mut().enumerate() {
            let place: Vec<usize> = path.iter().copied().chain([i + 1]).collect();
            go(&mut line.step, &place, found)?;
            all(&mut line.body, &place, found)?;
        }
        Ok(())
    }
    let mut found = BTreeSet::new();
    all(lines, &[], &mut found)?;
    let mut others: Vec<(String, String)> = Vec::new();
    for place in found {
        let (last, list) = place.split_last().expect("a step has a place");
        let own = list.iter().try_fold(&mut *lines, |lines, n| Some(&mut lines.get_mut(n - 1)?.body[..]));
        let line = own.and_then(|own| own.get_mut(last - 1));
        let line = line.with_context(|| format!("no {}, which another step goes to", label_at(&place)))?;
        match &line.label {
            // One that others jump to by its name keeps it.
            Some(name) => others.push((label_at(&place), name.clone())),
            None => line.label = Some(label_at(&place)),
        }
    }
    fn renamed(lines: &mut [Line], others: &[(String, String)]) {
        for line in lines {
            line.step = line.step.map_words(&|word| {
                others.iter().find(|(old, _)| old == word).map_or(word, |(_, name)| name).to_string()
            });
            renamed(&mut line.body, others);
        }
    }
    if !others.is_empty() {
        renamed(lines, &others);
    }
    Ok(())
}

/// Steps that go on at a step with a label from somewhere else: “Set _x_'s lazy load resumption steps to the rest of this algorithm starting with the step
/// labeled _Fetch_.” (HTML §4.8.8) is `restFrom("fetch")`, and one that runs at another time, such as those of a `rest()`, can say “jump back to the search
/// loop step” (HTML §4.8.11.5), which is in front of it.
///
/// Each such step gets a closure with all steps from there on, which is made before the first step. The aliases that it needs from the steps in front of
/// that one are there from the start too, and every `let` of theirs sets them: they are the same ones, whichever of the steps run.
mod restarts {
    use super::*;

    fn parts_of(list: Term) -> Vec<Term> {
        if let Term::List(parts) = list { parts } else { vec![list] }
    }

    /// The place of the step with a label.
    fn place_with(lines: &[Line], label: &str, path: &[usize]) -> Option<Vec<usize>> {
        lines.iter().enumerate().find_map(|(i, line)| {
            let place = [path, &[i + 1]].concat();
            match line.label.as_deref() == Some(label) {
                true => Some(place),
                false => place_with(&line.body, label, &place),
            }
        })
    }

    /// The steps from a place on: those of its list, and those after each list that it is in.
    fn from_place(all: &[Line], place: &[usize]) -> Result<Vec<Line>> {
        let list_at = |list: &[usize]| if list.is_empty() { all } else { &found_at(all, list).body[..] };
        let (last, list) = place.split_last().expect("a place has a number");
        let mut out = vec![following(list, *last, list_at(list)[last - 1..].to_vec())];
        for depth in (1..place.len()).rev() {
            let step = &found_at(all, &place[..depth]).step;
            let goes_on = matches!(step, Term::Node("if" | "elseif" | "else" | "parts", _));
            ensure!(goes_on, "steps that others go on at are in a loop or a closure");
            let (at, list) = (place[depth - 1], &place[..depth - 1]);
            let lines = list_at(list);
            let next = (at..lines.len()).find(|&n| !is_else(&lines[n].step)).unwrap_or(lines.len());
            if next < lines.len() {
                out.push(following(list, next + 1, lines[next..].to_vec()));
            }
        }
        Ok(out)
    }

    /// What some steps ask for: the steps from one on, or those of one.
    #[derive(Clone, PartialEq)]
    struct Wanted {
        label: String,
        is_from: bool,
    }

    impl Wanted {
        /// What `restFrom("fetch")` and `stepsOf("step 7")` name.
        fn by(term: &Term) -> Option<Wanted> {
            let Term::Node(head @ ("restfrom" | "stepsof"), parts) = term else { return None };
            let [Term::Node("string", label)] = parts[0].parts() else { return None };
            Some(Wanted { label: label[0].text().to_string(), is_from: *head == "restfrom" })
        }

        fn alias(&self) -> Term {
            var(&format!("the steps {} {}", if self.is_from { "from" } else { "of" }, self.label))
        }

        /// The parameters of the closure, and its steps with their places.
        fn steps(&self, all: &[Line]) -> Result<(Term, Vec<Line>)> {
            let label = &self.label;
            let place =
                place_with(all, label, &[]).with_context(|| format!("no step has the label `{label}`"))?;
            if self.is_from {
                return Ok((Term::List(vec![]), from_place(all, &place)?));
            }
            let line = found_at(all, &place);
            let made = crate::aliases::closures(&line.step);
            let params = made.first().map_or(Term::List(vec![]), |closure| closure.parts()[0].clone());
            // The steps under a line with several sentences are under the last of them.
            let line =
                if line.step.is(SEVERAL) { line.body.last().context("a line with sentences")? } else { line };
            ensure!(!line.body.is_empty(), "no steps are under the step with the label `{label}`");
            Ok((params, vec![following(&place, 1, line.body.clone())]))
        }
    }

    /// The labels that `restFrom` names in some steps and that no step has, or one where others cannot go on: the places of these lines.
    pub fn without_a_step(lines: &[Line]) -> Vec<Vec<usize>> {
        fn is_wrong(term: &Term, all: &[Line]) -> bool {
            matches!(term, Term::Node("restfrom" | "stepsof", _))
                && !Wanted::by(term).is_some_and(|wanted| wanted.steps(all).is_ok())
                || term.parts().iter().any(|part| is_wrong(part, all))
        }
        fn go(lines: &[Line], all: &[Line], path: &[usize], out: &mut Vec<Vec<usize>>) {
            for (i, line) in lines.iter().enumerate() {
                let place = [path, &[i + 1]].concat();
                go(&line.body, all, &place, out);
                if is_wrong(&line.step, all) {
                    out.push(place);
                }
            }
        }
        let mut out = Vec::new();
        go(lines, lines, &[], &mut out);
        out
    }

    /// Finds what the steps ask for, and puts the closures in.
    struct Asked<'a> {
        all: &'a [Line],
        wanted: Vec<Wanted>,
    }

    impl Asked<'_> {
        fn of(&mut self, wanted: Wanted) -> Term {
            let alias = wanted.alias();
            if !self.wanted.contains(&wanted) {
                self.wanted.push(wanted);
            }
            alias
        }

        /// A step or an expression. `own` has the labels that a jump can go to by itself, and `later` says that the steps run at another time.
        fn term(&mut self, term: &mut Term, own: &[&str], later: bool) {
            if let Some(wanted) = Wanted::by(term) {
                *term = self.of(wanted);
                return;
            }
            match term {
                Term::Node("jumpto", parts)
                    if later
                        && !own.contains(&parts[0].text())
                        && place_with(self.all, parts[0].text(), &[]).is_some() =>
                {
                    let wanted = Wanted { label: parts[0].text().to_string(), is_from: true };
                    let runs = Term::node("apply", vec![self.of(wanted), Term::List(vec![])]);
                    let unused = Term::node("enum", vec![Term::word("unused")]);
                    *term =
                        steps(vec![Term::node("perform", vec![runs]), Term::node("return", vec![unused])]);
                }
                Term::Node("inline", parts) => self.term(&mut parts[0], &[], true),
                Term::Node("steps", parts) => {
                    let mut all = Vec::new();
                    for mut one in parts_of(std::mem::replace(&mut parts[0], Term::List(vec![]))) {
                        self.term(&mut one, own, later);
                        match one {
                            Term::Node("steps", mut inner) => all.extend(parts_of(inner.remove(0))),
                            one => all.push(one),
                        }
                    }
                    parts[0] = Term::List(all);
                }
                Term::Node(_, parts) | Term::List(parts) => {
                    parts.iter_mut().for_each(|part| self.term(part, own, later));
                }
                Term::Word(_) | Term::Meta(_) => {}
            }
        }

        fn lines(&mut self, lines: &mut [Line], own: &[&str], later: bool) {
            let here: Vec<String> = lines.iter().filter_map(|line| line.label.clone()).collect();
            let own: Vec<&str> = own.iter().copied().chain(here.iter().map(String::as_str)).collect();
            for line in lines {
                self.term(&mut line.step, &own, later);
                match has(&line.step, &["closure"]) {
                    true => self.lines(&mut line.body, &[], true),
                    false => self.lines(&mut line.body, &own, later),
                }
            }
        }
    }

    /// The aliases that these steps read where they have no value of their own.
    fn needed(params: &Term, lines: &[Line]) -> BTreeSet<String> {
        fn defined(lines: &[Line], out: &mut BTreeSet<String>) {
            for line in lines {
                out.extend(given_by(&line.step));
                defined(&line.body, out);
            }
        }
        let mut own = BTreeSet::new();
        defined(lines, &mut own);
        let mut out = crate::given::follow(&own, params.parts(), lines).unsure;
        out.extend(crate::aliases::taken_by(params, lines));
        out
    }

    /// What the closures that some steps make are given.
    fn parameters_of_closures(lines: &[Line], out: &mut BTreeSet<String>) {
        fn of(term: &Term, out: &mut BTreeSet<String>) {
            match term {
                Term::Node("closure" | "rest", parts) => out.extend(crate::aliases::params_of(&parts[0])),
                Term::Node("inline", parts) => out.extend(crate::aliases::params_of(&parts[2])),
                _ => {}
            }
            term.parts().iter().for_each(|part| of(part, out));
        }
        for line in lines {
            of(&line.step, out);
            parameters_of_closures(&line.body, out);
        }
    }

    /// Let every step that gives one of these a value set the one that is there.
    fn set_these(term: &mut Term, names: &BTreeSet<String>) -> Result<()> {
        let is_one = |name: &Term| matches!(name, Term::Word(name) if names.contains(name));
        match term {
            Term::Node("let", parts) if is_one(&parts[0]) => {
                *term = Term::node("set", vec![var(parts[0].text()), parts[1].clone()]);
            }
            Term::Node("lets", parts) if parts[0].parts().iter().any(is_one) => {
                let own = |name: &Term| {
                    if is_one(name) { Term::word(format!("{} now", name.text())) } else { name.clone() }
                };
                let all = parts[0].parts();
                let first =
                    Term::node("lets", vec![Term::List(all.iter().map(own).collect()), parts[1].clone()]);
                let set = |name: &Term| Term::node("set", vec![var(name.text()), var(own(name).text())]);
                *term = steps(
                    std::iter::once(first).chain(all.iter().filter(|name| is_one(name)).map(set)).collect(),
                );
            }
            Term::Node(
                "foreach" | "foreachif" | "foreachdo" | "foreachpair" | "foreachat" | "catch" | "letorjump",
                parts,
            ) if parts.iter().any(is_one) => {
                bail!("a loop gives an alias its value that steps which others go on at need")
            }
            Term::Node(_, parts) | Term::List(parts) => {
                parts.iter_mut().try_for_each(|part| set_these(part, names))?;
            }
            Term::Word(_) | Term::Meta(_) => {}
        }
        Ok(())
    }

    fn set_all(lines: &mut [Line], names: &BTreeSet<String>) -> Result<()> {
        for line in lines {
            set_these(&mut line.step, names)?;
            set_all(&mut line.body, names)?;
        }
        Ok(())
    }

    /// Put in the closures. `all` are the steps as they were before `rest()` got what it stands for.
    pub fn say(params: &[Term], lines: &mut Vec<Line>, all: &[Line]) -> Result<()> {
        let mut asked = Asked { all, wanted: vec![] };
        asked.lines(lines, &[], false);
        let mut made: Vec<(Term, Term, Vec<Line>)> = Vec::new();
        while let Some(wanted) = asked.wanted.get(made.len()).cloned() {
            let (params, steps) = wanted.steps(all)?;
            let mut body = with_their_rest(&steps)?;
            asked.lines(&mut body, &[], true);
            made.push((wanted.alias(), params, body));
        }
        if made.is_empty() {
            return Ok(());
        }
        let mut own = BTreeSet::new();
        parameters_of_closures(all, &mut own);
        let is_given = |name: &String| {
            params.iter().any(|param| param.parts()[1].text() == name)
                || made.iter().any(|(alias, ..)| alias.parts()[0].text() == name)
        };
        let names: BTreeSet<String> = made
            .iter()
            .flat_map(|(_, params, body)| needed(params, body))
            .filter(|name| !is_given(name))
            .collect();
        if let Some(name) = names.iter().find(|name| own.contains(*name)) {
            bail!("steps that others go on at need _{name}_, which a closure in front of them is given");
        }
        set_all(lines, &names)?;
        let unused = || Term::node("enum", vec![Term::word("unused")]);
        for name in &names {
            in_front(lines, Term::node("let", vec![Term::word(name), unused()]));
        }
        let mut closures = Vec::new();
        for (alias, params, mut body) in made {
            set_all(&mut body, &names)?;
            let closure = Term::node("closure", vec![params, Term::List(vec![])]);
            let step = Term::node("let", vec![alias.parts()[0].clone(), closure]);
            closures.push(Line { label: None, step, body });
        }
        match lines.last_mut() {
            Some(last) if last.step.is(BEFORE) => last.body.extend(closures),
            _ => lines.push(Line { label: None, step: Term::node(BEFORE, vec![]), body: closures }),
        }
        Ok(())
    }
}

/// Put in what the words about the step before and the steps after stand for.
pub fn settle(params: &[Term], lines: &mut Vec<Line>) -> Result<()> {
    say_numbers(lines)?;
    say_cases(lines)?;
    let mut wrong = say_procedures(lines);
    ensure!(wrong.is_empty(), "no step behind {wrong:?} has the procedure that it calls");
    say_earlier(lines, &[], &mut wrong);
    ensure!(wrong.is_empty(), "no step in front of {wrong:?} gives the value that it is about");
    let all = lines.clone();
    take_the_rest(lines, Some(&[]), &[], 1)?;
    restarts::say(params, lines, &all)?;
    Settling { made: BTreeSet::new(), wrong: None }.list(lines, &About::default(), &[], 1)
}

/// The places of the lines that say something of a step that is not in front of them.
pub fn unanswered(lines: &[Line]) -> Vec<Vec<usize>> {
    let mut settling = Settling { made: BTreeSet::new(), wrong: Some(vec![]) };
    let mut lines = lines.to_vec();
    // `stepsOf(7)` and `#goTo(2)` name a step by its place. Where there is none the words stay, and are found below.
    let mut numbered = lines.clone();
    if say_numbers(&mut numbered).is_ok() {
        lines = numbered;
    }
    let wrong = settling.wrong.as_mut().expect("just made");
    wrong.extend(say_procedures(&mut lines));
    say_earlier(&mut lines, &[], wrong);
    let wrong = settling.wrong.as_mut().expect("just made");
    rest_elsewhere(&lines, true, &[], wrong);
    wrong.extend(restarts::without_a_step(&lines));
    match settling.list(&mut lines, &About::default(), &[], 1).context("only looked for") {
        Ok(()) => settling.wrong.unwrap_or_default(),
        Err(_) => (1..=lines.len()).map(|n| vec![n]).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file::{self, Item};
    use crate::print;

    fn steps_of(text: &str) -> Vec<Line> {
        let text: String = text.lines().map(|line| format!("    {line}\n")).collect();
        let clauses = file::parse(&format!("clause a\n\n  operation A(x, y)\n{text}")).expect("it reads");
        let Item::Algorithm(_, lines) = &clauses[0].items[0] else { panic!("an algorithm") };
        lines.clone()
    }

    fn shown(lines: &[Line], depth: usize, out: &mut String) {
        for line in lines {
            *out += &format!("{}{}\n", "  ".repeat(depth), print::step(&line.step));
            shown(&line.body, depth + 1, out);
        }
    }

    /// spec 010 FR2, spec 020 FR1: “If this throws an exception”, “that exception” and “the result” are about the step before, also behind a
    /// condition, and an “otherwise” is about the same one.
    #[test]
    fn words_about_the_step_before_get_what_they_mean() {
        for (steps, expected) in [
            (
                "let z = ? Op(x)\nif #threw() then let z = false\nreturn z",
                "let what step 1 gives = Completion(Op(x)); if what step 1 gives is not a throw then let z = what step 1 gives.[[Value]]\n\
                 if what step 1 gives is a throw then let z = false\nreturn z\n",
            ),
            (
                "perform Op(x)\nif #result() is 0 then set y = null\nelse set y = #result()\nreturn y",
                "let what step 1 gives = Op(x)\nif what step 1 gives is 0 then set y = null\nelse set y = what step 1 gives\nreturn y\n",
            ),
            (
                "if x is null then set y = ? Op(x)\nif #threw(e) then\n  perform Report(e)\n  return #exception()",
                "if x is null then let what step 1 gives = Completion(Op(x)); if what step 1 gives is not a throw then set y = what step 1 gives.[[Value]]\n\
                 if what step 1 gives is a throw then\n  perform Report(e)\n  return what step 1 gives.[[Value]]\n  before the first step\n    let e = what step 1 gives.[[Value]]\n\
                 before the first step\n  let what step 1 gives = ~unused~\n",
            ),
            ("let z = Op(x)\nreturn #result()", "let z = Op(x)\nreturn z\n"),
            (
                "if x is null then set y.[[n]] = 1\nelse set #target() = 0\nset #target() = y\nreturn y",
                "if x is null then set y.[[n]] = 1\nelse set y.[[n]] = 0\nset y.[[n]] = y\nreturn y\n",
            ),
            (
                "set x.[[n]] = x.[[n]] + 1; let z = #result()\nreturn z",
                "set x.[[n]] = x.[[n]] + 1; let z = x.[[n]]\nreturn z\n",
            ),
            (
                "let (a, b) = Op(x)\nif #result() is ~failure~ then return null\nreturn b",
                "let what step 1 gives = Op(x); if what step 1 gives is a List then let (a, b) = what step 1 gives\n\
                 if what step 1 gives is ~failure~ then return null\nreturn b\n",
            ),
            (
                "for each z in x do perform Op(z); #append(#result(), y)\nreturn y",
                "for each z in x do let what step 1 gives = Op(z); #append(what step 1 gives, y)\nreturn y\n\
                 before the first step\n  let what step 1 gives = ~unused~\n",
            ),
            (
                "if x is null then perform Op(? Get(x)); return #result()\nreturn x",
                "if x is null then let what step 1 gives = Op(? Get(x)); return what step 1 gives\nreturn x\nbefore the first step\n  let what step 1 gives = ~unused~\n",
            ),
            (
                "perform Op(? Get(x))\nif #threw() then return null",
                "let what step 1 gives = Completion(RunSteps(steps(return Op(? Get(x)))))\nif what step 1 gives is a throw then return null\n",
            ),
            (
                "if x is present then let z = x.() else let z = null\nif #threw(e) then return e\nreturn z",
                "if x is present then let what step 1 gives = Completion(x.()); if what step 1 gives is not a throw then let z = what step 1 gives.[[Value]] else let z = null\n\
                 if what step 1 gives is a throw then let e = what step 1 gives.[[Value]]; return e\nreturn z\nbefore the first step\n  let what step 1 gives = ~unused~\n",
            ),
        ] {
            let mut lines = steps_of(steps);
            settle(&[], &mut lines).unwrap_or_else(|e| panic!("{e:#}\n{steps}"));
            let mut out = String::new();
            shown(&lines, 0, &mut out);
            assert_eq!(out, expected, "{steps}");
        }
    }

    /// spec 020 FR1: “return to step 2” and “return to the previous step” are jumps to a step that gets a label, or has one. A step that is not there is
    /// refused.
    #[test]
    fn a_step_goes_to_another_by_its_number() {
        let mut lines = steps_of(
            "let z = 1\n[loop] set z = z + 1\nif z is 2 then\n  let y = 1\n  if y is 1 then #goBack()\n  if y is 2 then #goTo(3, 1)\n  #goTo(2)\nif z is 3 then jump to \"loop\"\n\
             perform Op(z); #goBack()\nif z is 4 then #goTo(1)",
        );
        settle(&[], &mut lines).expect("each has its step");
        let mut out = String::new();
        shown(&lines, 0, &mut out);
        assert_eq!(
            out,
            "let z = 1\nset z = z + 1\nif z is 2 then\n  let y = 1\n  if y is 1 then jump to \"step 3.1\"\n  if y is 2 then jump to \"step 3.1\"\n  jump to \"loop\"\n\
             if z is 3 then jump to \"loop\"\nperform Op(z); jump to \"step 4\"\nif z is 4 then jump to \"step 1\"\n"
        );
        let label = |line: &Line| line.label.clone();
        assert_eq!(
            lines.iter().map(label).collect::<Vec<_>>(),
            [Some("step 1"), Some("loop"), None, Some("step 4"), None, None].map(|l| l.map(str::to_string))
        );
        assert_eq!(label(&lines[2].body[0]).as_deref(), Some("step 3.1"));
        for (wrong, why) in
            [("perform Op(x)\n#goTo(3)", "no step 3"), ("#goBack()\nreturn x", "before the first one")]
        {
            let mut lines = steps_of(wrong);
            assert!(settle(&[], &mut lines).is_err_and(|e| format!("{e:#}").contains(why)), "{wrong}");
        }
    }

    /// spec 020 FR1: “the rest of this algorithm starting with the step labeled _Fetch_” (HTML §4.8.8) is a closure with those steps, and a step that runs
    /// later can go back to one with a label. What they need from the steps in front of them is there for each, and one that would need what a closure is
    /// given is refused.
    #[test]
    fn steps_go_on_at_a_label_from_elsewhere() {
        let mut lines = steps_of(
            "let z = x\nif y is 1 then\n  set y.[[later]] = restFrom(\"fetch\")\n  return ~unused~\n[fetch] perform Op(z)\nlet w = z\n[loop] set w = w + 1\n\
             perform InParallel(rest()); return ~unused~\nif w is 2 then jump to \"loop\"\nreturn w",
        );
        settle(&[], &mut lines).expect("each has its step");
        let mut out = String::new();
        shown(&lines, 0, &mut out);
        let rest = "perform InParallel(closure()); return ~unused~";
        let again = "if w is 2 then perform the steps from loop.(); return ~unused~";
        for words in [
            "set z = x\nif y is 1 then\n  set y.[[later]] = the steps from fetch\n  return ~unused~\nperform Op(z)\nset w = z\n",
            "before the first step\n  let w = ~unused~\n  let z = ~unused~\n",
            "  let the steps from fetch = closure()\n",
            "  let the steps from loop = closure()\n",
            rest,
            again,
        ] {
            assert!(out.contains(words), "`{words}` is not in\n{out}");
        }
        let mut lines = steps_of(
            "perform Later(stepsOf(3)); perform Later(stepsOf(2))\nlet z = closure(w)\n  perform Op(w)\nif x is 1 then\n  perform Op(y)\nreturn x",
        );
        settle(&[], &mut lines).expect("each has its steps");
        let mut named = String::new();
        shown(&lines, 0, &mut named);
        for words in [
            "  let the steps of step 3 = closure()\n",
            "  let the steps of step 2 = closure(w)\n    from step 2.1\n      perform Op(w)\n",
        ] {
            assert!(named.contains(words), "`{words}` is not in\n{named}");
        }
        // Algorithms that stand one after the other under a line, each of which the others call (Streams, ReadableStreamPipeTo, step 15), with the steps that wait for something.
        let steps = "let y = Op(x) and then\n  let one = closure()\n    perform stepsOf(1, 2).(x)\n  let two = closure(w)\n    if x is 1 then\n      perform Later(rest()); return ~unused~\n    \
                     perform stepsOf(1, 1).()\nreturn y";
        assert_eq!(unanswered(&steps_of(steps)), Vec::<Vec<usize>>::new());
        let mut lines = steps_of(steps);
        settle(&[], &mut lines).expect("each has its steps");
        let mut named = String::new();
        shown(&lines, 0, &mut named);
        for words in [
            "  let the steps of step 1.2 = closure(w)\n    from step 1.2.1\n      if x is 1 then\n        perform Later(closure()); return ~unused~\n",
            "  let the steps of step 1.1 = closure()\n    from step 1.1.1\n      perform the steps of step 1.2.(x)\n",
        ] {
            assert!(named.contains(words), "`{words}` is not in\n{named}");
        }
        // Once each in the steps, in those from `fetch` on, and in those from `loop` on.
        assert_eq!((out.matches(rest).count(), out.matches(again).count()), (3, 3), "{out}");
        for (wrong, why) in [
            ("set y = restFrom(\"end\")\nreturn y", "no step has the label `end`"),
            ("for each z in x\n  [end] perform Op(z)\nset y = restFrom(\"end\")", "in a loop or a closure"),
            (
                "let z = closure(a)\n  perform Op(a)\nset y = restFrom(\"end\")\n[end] perform Op(a)",
                "is given",
            ),
        ] {
            let mut lines = steps_of(wrong);
            assert!(settle(&[], &mut lines).is_err_and(|e| format!("{e:#}").contains(why)), "{wrong}");
        }
        assert_eq!(unanswered(&steps_of("set y = restFrom(\"end\")\nreturn y")), [[1]]);
    }

    /// spec 020 FR1: “act as described in the *"anything else"* entry below” gives a step what the last case does, behind a condition and beside other steps,
    /// and a case can be named by the number of its step. One that is not there, or that is no case, is refused.
    #[test]
    fn a_step_does_as_another_case() {
        let steps = "if x is 1 then\n  if y is 1 then return 1\n  else #anythingElse()\nelse if x is 2 then #anythingElse()\n\
                     else if x is 3 then perform Op(x); #asInCase(1)\nelse\n  perform Op(y)\n  return y";
        // The first case names the last one, so another case cannot do as that one does.
        let mut lines = steps_of(steps);
        assert!(settle(&[], &mut lines).is_err_and(|e| format!("{e:#}").contains("names one itself")));
        let mut lines = steps_of(&steps.replace("#asInCase(1)", "#anythingElse()"));
        settle(&[], &mut lines).expect("each has its case");
        let mut out = String::new();
        shown(&lines, 0, &mut out);
        let last = |depth: usize| {
            let at = "  ".repeat(depth);
            format!("{at}from step 4.1\n{at}  perform Op(y)\n{at}  return y\n")
        };
        let expected = format!(
            "if x is 1 then\n  if y is 1 then return 1\n  else\n{}else if x is 2 then\n{}else if x is 3 then\n  perform Op(x)\n{}else\n  perform Op(y)\n  \
             return y\n",
            last(2),
            last(1),
            last(1)
        );
        assert_eq!(out, expected);
        // “If _c_, then return _y_. Otherwise, treat it as per the *"anything else"* entry below.” (HTML §13.2.5.11)
        let mut lines =
            steps_of("if x is 1 then\n  if y is 1 then return 1 else #anythingElse()\nelse return y");
        settle(&[], &mut lines).expect("it has its case");
        let mut out = String::new();
        shown(&lines, 0, &mut out);
        assert_eq!(
            out,
            "if x is 1 then\n  in one step\n    if y is 1 then\n      return 1\n    else\n      from step 2.1\n        return y\nelse return y\n"
        );
        for (wrong, why) in [
            ("perform Op(x)\n#anythingElse()", "is no case"),
            ("if x is 1 then return 1\n#asInCase(5)", "no step 5"),
        ] {
            let mut lines = steps_of(wrong);
            assert!(settle(&[], &mut lines).is_err_and(|e| format!("{e:#}").contains(why)), "{wrong}");
        }
    }

    /// spec 020 FR1: “Call the following procedure” is about the closure that the next step makes, also in the list around it, and “User agents may
    /// limit _x_” about the last step that gave _x_ a value.
    #[test]
    fn words_about_other_steps_get_what_they_mean() {
        for (steps, expected) in [
            (
                "in parts\n  let z = x\n  perform #following().(z)\nlet walk = closure(node)\n  perform walk.(node)\nreturn y",
                "in parts\n  let z = x\n  in one step\n    from step 2\n      let walk = closure(node)\n        perform walk.(node)\n    perform walk.(z)\n\
                 note \"It is said for an earlier step.\"\nreturn y\n",
            ),
            (
                "if x is null then\n  let z = 1\n  perform Op(z)\n  earlier set z = Least(z)\nreturn y",
                "if x is null then\n  let z = 1; set z = Least(z)\n  perform Op(z)\n  note \"It is said of an earlier step.\"\nreturn y\n",
            ),
        ] {
            let mut lines = steps_of(steps);
            assert_eq!(unanswered(&lines), Vec::<Vec<usize>>::new(), "{steps}");
            settle(&[], &mut lines).unwrap_or_else(|e| panic!("{e:#}\n{steps}"));
            let mut out = String::new();
            shown(&lines, 0, &mut out);
            assert_eq!(out, expected, "{steps}");
        }
        for (steps, place) in [
            ("perform #following().(x)\nreturn y", vec![1]),
            // The one that is made later is another step's: this one runs at another time.
            (
                "let f = closure()\n  perform #following().(x)\nlet g = closure()\n  return x\nreturn f",
                vec![1, 1],
            ),
            ("let g = closure()\n  return x\nperform #following().(x)", vec![2]),
            (
                "if x is null then\n  perform #following().(x)\nlet g = closure()\n  return x\nreturn g",
                vec![1, 1],
            ),
            (
                "for each z in x\n  perform #following().(z)\nlet g = closure()\n  return x\nreturn g",
                vec![1, 1],
            ),
            ("if x is null then\n  let z = 1\nearlier set z = Least(z)", vec![2]),
            // A step between the two gives it a value too, but not always: what the first one gave would stay as it is.
            ("let z = 1\nif x is null then set z = 2\nperform Op(z)\nearlier set z = Least(z)", vec![4]),
            ("let z = 1\nif x is null then\n  set z = 2\nperform Op(z)\nearlier set z = Least(z)", vec![4]),
            ("let z = 1\nfor each y in x\n  set z = y\nperform Op(z)\nearlier set z = Least(z)", vec![4]),
            ("let z = 1\nlet f = closure()\n  set z = 2\nperform f.()\nearlier set z = Least(z)", vec![4]),
            (
                "let z = 1\nif x is null then let (y, z) = Op(x)\nperform Op(z)\nearlier set z = Least(z)",
                vec![4],
            ),
            ("let z = 1\nlet (z, y) = Op(x)\nperform Op(z)\nearlier set z = Least(z)", vec![4]),
            (
                "let z = 1\nlet y = ? Op(x) or jump to \"end\" with z\nearlier set z = Least(z)\n[end] return z",
                vec![3],
            ),
            ("let z = 1\nfor each (y, z) in x\n  perform Op(z)\nearlier set z = Least(z)", vec![3]),
        ] {
            assert_eq!(unanswered(&steps_of(steps)), [place], "{steps}");
            assert!(settle(&[], &mut steps_of(steps)).is_err(), "{steps}");
        }
    }

    /// spec 020 FR1, spec 002 FR13: words about a step that is not there, or that calls nothing, are refused.
    #[test]
    fn words_about_no_step_are_refused() {
        for (steps, place) in [
            ("if #threw() then return null", vec![1]),
            ("perform Op(x)\nset y = 0\nif #result() is 0 then return null", vec![3]),
            ("perform Op(x)\nif #threw() then return null\nset y = 0\nreturn #exception()", vec![4]),
            ("if x is null then\n  perform Op(x)\nif #threw() then return null", vec![2]),
            ("if x is null then\n  return #result()", vec![1, 1]),
            ("if x is null then perform Op(x)\nelse set #target() = 0", vec![2]),
            ("perform Op(x)\nif Op(y) is not null then set y = #result()", vec![2]),
            ("for each z in x do perform Op(z)\nif #threw() then return null", vec![2]),
            ("for each z in x do perform Op(z); #append(#result(), y)\nreturn #result()", vec![2]),
            ("for each z in x do set z.[[n]] = 1\nset #target() = 0", vec![2]),
            ("if x is null then let z = Op(y) else let z = Op(x)\nif #threw() then return null", vec![2]),
        ] {
            assert!(settle(&[], &mut steps_of(steps)).is_err(), "{steps}");
            assert_eq!(unanswered(&steps_of(steps)), [place], "{steps}");
        }
        assert!(unanswered(&steps_of("perform Op(x)\nif #threw() then return #exception()")).is_empty());
    }

    /// The steps after `settle`, as they are shown.
    fn settled(steps: &str) -> String {
        let mut lines = steps_of(steps);
        settle(&[], &mut lines).unwrap_or_else(|e| panic!("{e:#}\n{steps}"));
        let mut out = String::new();
        shown(&lines, 0, &mut out);
        out
    }

    /// spec 020 FR1: “perform the remaining steps in parallel” (Payment Request §3.3) takes the steps after it, which keep their numbers. Nothing
    /// else runs them.
    #[test]
    fn the_remaining_steps_are_a_closure() {
        assert_eq!(
            settled(
                "let z = Op(x)\nperform InParallel(rest()); return z\nperform Op(z)\nif #result() is 0 then return y\nreturn y"
            ),
            "let z = Op(x)\nperform InParallel(closure()); return z\n  from step 3\n    let what step 3 gives = Op(z)\n    \
             if what step 3 gives is 0 then return y\n    return y\n"
        );
        // There can be none, and one of them can have such words of its own.
        assert_eq!(
            settled("perform InParallel(rest()); return x\nset x = 1\nperform InParallel(rest())"),
            "perform InParallel(closure()); return x\n  from step 2\n    set x = 1\n    perform InParallel(closure())\n      return ~unused~\n"
        );
    }

    /// spec 020 FR1: behind a condition the steps after an “if” also run where the condition is false. They stay where they are, and the closure
    /// has a copy of them behind those of its own list.
    #[test]
    fn the_remaining_steps_run_without_the_condition_too() {
        assert_eq!(
            settled(
                "if x is null then perform InParallel(rest()); return x\nelse set x = 0\nset y = x\nreturn y"
            ),
            "if x is null then perform InParallel(closure()); return x\n  from step 3\n    set y = x\n    return y\n\
             else set x = 0\nset y = x\nreturn y\n"
        );
        assert_eq!(
            settled(
                "let z = Op(x)\nif x is null then\n  perform InParallel(rest()); return x\n  set x = y\nset y = z\nreturn x"
            ),
            "let z = Op(x)\nif x is null then\n  perform InParallel(closure()); return x\n    from step 2.2\n      set x = y\n    \
             from step 3\n      set y = z\n      return x\nset y = z\nreturn x\n"
        );
        // An “if” in another one: first come the steps between them, and then those after both. After a “return” comes nothing.
        assert_eq!(
            settled(
                "if x is null then\n  if y is null then\n    perform InParallel(rest()); return x\n    set x = 1\n  set x = 2\nset x = 3\nreturn x"
            ),
            "if x is null then\n  if y is null then\n    perform InParallel(closure()); return x\n      from step 1.1.2\n        set x = 1\n      \
             from step 1.2\n        set x = 2\n      from step 2\n        set x = 3\n        return x\n  set x = 2\nset x = 3\nreturn x\n"
        );
        // Such words at the end of a list are about the steps after the “if” too, though nothing else comes to them from there.
        assert_eq!(
            settled(
                "if x is null then\n  perform InParallel(rest()); return x\n  perform Later(rest()); return y\nset y = 0\nreturn y"
            ),
            "if x is null then\n  perform InParallel(closure()); return x\n    from step 1.2\n      perform Later(closure()); return y\n        \
             from step 2\n          set y = 0\n          return y\nset y = 0\nreturn y\n"
        );
        assert_eq!(
            settled("if x is null then\n  perform InParallel(rest()); return x\n  return 0\nreturn x"),
            "if x is null then\n  perform InParallel(closure()); return x\n    from step 1.2\n      return 0\nreturn x\n"
        );
    }

    /// spec 020 FR1, spec 002 FR13: behind a condition the steps that remain stay for the other case, so that a line which goes on after it has
    /// given them away would run them twice.
    #[test]
    fn the_remaining_steps_do_not_run_twice() {
        for steps in [
            "if x is null then perform Later(rest())\nreturn y",
            "if x is null then\n  perform Later(rest())\n  set x = 1\nreturn y",
            "if x is null then set x = 1\nelse perform Later(rest())\nreturn y",
            "if x is null then\n  if y is null then perform Later(rest())\nreturn y",
        ] {
            let error = settle(&[], &mut steps_of(steps)).expect_err(steps).to_string();
            assert!(error.contains("the same steps again"), "{steps}: {error}");
        }
        for steps in [
            "if x is null then perform Later(rest()); return x\nreturn y",
            "if x is null then\n  perform Later(rest()); throw TypeError\nreturn y",
            // Here nothing else comes to them.
            "perform Later(rest())\nreturn y",
            "set x = 1\nif x is null then perform Later(rest())",
        ] {
            assert!(settle(&[], &mut steps_of(steps)).is_ok(), "{steps}");
        }
    }

    /// spec 020 FR1, spec 002 FR13: in a loop, and in one of several sentences, the steps that remain are not those after the line.
    #[test]
    fn the_remaining_steps_are_those_of_a_whole_algorithm() {
        for steps in [
            "for each z in x\n  perform InParallel(rest())\n  return y\nreturn x",
            "in one step\n  perform InParallel(rest())\nreturn x",
        ] {
            assert!(settle(&[], &mut steps_of(steps)).is_err(), "{steps}");
            assert_eq!(unanswered(&steps_of(steps)).len(), 1, "{steps}");
        }
        for (steps, expected) in [
            ("for each z in x do perform InParallel(rest())\nreturn x", "in a loop on its line"),
            ("if x is null then return y else return Later(rest())\nreturn x", "with its “else” on one line"),
        ] {
            assert!(
                settle(&[], &mut steps_of(steps)).expect_err(steps).to_string().contains(expected),
                "{steps}"
            );
        }
    }
}
