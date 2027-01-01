//! How steps end that say no value (spec 020 FR1).
//!
//! An algorithm of a web standard that has done its last step returns, and so do the steps of a closure: ECMA-262 writes “Return ~unused~.”, they write nothing. A function that a program can
//! call gives a value of the language, though (ECMA-262 §10.3), and where its steps say none that is *undefined*: `new URLSearchParams("a").forEach(f)`.

use std::collections::BTreeSet;

use crate::aliases;
use crate::term::BEFORE;
use crate::term::{Line, Term};

/// The operation that makes a function of steps (ECMA-262 §10.3.4).
const FUNCTION: &str = "CreateBuiltinFunction";

/// Gives the steps of an algorithm a `return` at their end, and those of its closures, where they have none.
pub fn return_at_the_end(lines: &mut Vec<Line>) {
    let functions = steps_of_functions(lines);
    end(lines, &unused(), &functions);
}

fn unused() -> Term {
    Term::node("enum", vec![Term::word("unused")])
}

fn undefined() -> Term {
    Term::node("undefined", vec![])
}

/// Steps with a `return` at their end, whose value is _value_ where they say none.
fn end(lines: &mut Vec<Line>, value: &Term, functions: &BTreeSet<String>) {
    if let Some(mut before) = lines.pop_if(|line| line.step.is(BEFORE)) {
        end(lines, value, functions);
        // The closures that other steps go to are made there (`before::settle`), and have an end like any other.
        end_in(&mut before.body, value, functions);
        lines.push(before);
        return;
    }
    end_in(lines, value, functions);
    if let Some(last) = lines.last_mut()
        && last.step.is("landing")
    {
        return end(&mut last.body, value, functions);
    }
    if !lines.last().is_some_and(|line| line.step.is("return")) {
        let step = Term::node("return", vec![value.clone()]);
        lines.push(Line { label: None, step, body: vec![] });
    }
}

/// The same for the closures in some steps, and for their own “return” without a value.
fn end_in(lines: &mut [Line], value: &Term, functions: &BTreeSet<String>) {
    for line in lines {
        give(&mut line.step, value);
        if !aliases::has_closure(&line.step) {
            end_in(&mut line.body, value, functions);
            continue;
        }
        let is_function = match &line.step {
            Term::Node("let", parts) if parts[1].is("closure") => functions.contains(parts[0].text()),
            step => becomes_a_function(step).is_some_and(aliases::has_closure),
        };
        let own = if is_function { undefined() } else { unused() };
        end(&mut line.body, &own, functions);
    }
}

/// The steps of a line that say no value: `return ~unused~`, also behind a condition. And the steps of a function that stand on the line itself, `CreateBuiltinFunction(steps(perform F()), …)`.
fn give(step: &mut Term, value: &Term) {
    match step {
        Term::Node("return", parts) if parts[0] == unused() => parts[0] = value.clone(),
        Term::Node("call", parts) if parts[0].text() == FUNCTION => {
            if let Term::List(arguments) = &mut parts[1]
                && let Some(Term::Node("inline", own)) = arguments.first_mut()
                && let Term::List(steps) = &mut own[0]
            {
                steps.iter_mut().for_each(|step| give(step, &undefined()));
                if !steps.last().is_some_and(|step| step.is("return")) {
                    steps.push(Term::node("return", vec![undefined()]));
                }
            }
        }
        // The steps on the line of another closure are its own.
        Term::Node("inline", _) | Term::Word(_) | Term::Meta(_) => {}
        Term::Node(_, parts) | Term::List(parts) => parts.iter_mut().for_each(|part| give(part, value)),
    }
}

/// What a term makes a function of.
fn becomes_a_function(term: &Term) -> Option<&Term> {
    match term {
        Term::Node("call", parts) if parts[0].text() == FUNCTION => parts[1].parts().first(),
        _ => term.parts().iter().find_map(becomes_a_function),
    }
}

/// The aliases of the steps that an algorithm makes functions of: _steps_ in “Let _F_ be CreateBuiltinFunction(_steps_, 0, *"keys"*, « », _realm_)”.
fn steps_of_functions(lines: &[Line]) -> BTreeSet<String> {
    let own = lines.iter().filter_map(|line| match becomes_a_function(&line.step)? {
        Term::Node("var", name) => Some(name[0].text().to_string()),
        _ => None,
    });
    own.chain(lines.iter().flat_map(|line| steps_of_functions(&line.body))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file::Item;
    use crate::print;

    /// Some steps with their ends, each line with the steps under it.
    fn ended(steps: &str) -> Vec<String> {
        fn shown(lines: &[Line], indent: usize, out: &mut Vec<String>) {
            for line in lines {
                out.push(format!("{}{}", " ".repeat(indent), print::step(&line.step)));
                shown(&line.body, indent + 1, out);
            }
        }
        let steps: String = steps.lines().map(|line| format!("    {line}\n")).collect();
        let mut entries =
            super::super::parse(&format!("own a: b\n\n  operation A(x)\n{steps}")).expect("the entries read");
        let Item::Algorithm(_, lines) = &mut entries[0].clause.items[0] else { panic!("an algorithm") };
        return_at_the_end(lines);
        let mut out = Vec::new();
        shown(lines, 0, &mut out);
        out
    }

    /// spec 020 FR1: the web standards leave out “return” at the end of an algorithm and of a closure.
    #[test]
    fn an_algorithm_returns_at_its_end() {
        assert_eq!(
            ended("let f = closure()\n  #append(x, x)\nif x is null then\n  return x"),
            [
                "let f = closure()",
                " #append(x, x)",
                " return ~unused~",
                "if x is null then",
                " return x",
                "return ~unused~"
            ]
        );
    }

    /// spec 020 FR1 (ECMA-262 §10.3): a function whose steps say no value gives *undefined*, whether they have a name, stand under the call or on its line; the steps that they pass on
    /// give ~unused~, as those of any other closure do.
    #[test]
    fn a_function_without_a_value_gives_undefined() {
        let named = "let f = closure(y)\n  if y is null then return ~unused~\n  let g = closure()\n    perform B(y)\n  perform C(g)\nlet F = CreateBuiltinFunction(f, 1, \"\", « »)\nreturn F";
        assert_eq!(
            ended(named),
            [
                "let f = closure(y)",
                " if y is null then return undefined",
                " let g = closure()",
                "  perform B(y)",
                "  return ~unused~",
                " perform C(g)",
                " return undefined",
                "let F = CreateBuiltinFunction(f, 1, \"\", « »)",
                "return F"
            ]
        );
        assert_eq!(
            ended("let F = CreateBuiltinFunction(closure(), 0, \"\", « »)\n  perform B(x)\nreturn F")[2],
            " return undefined"
        );
        let inline = ended(
            "let F = CreateBuiltinFunction(steps(perform B(x)), 0, \"\", « »)\nperform C(steps(perform B(x)))",
        );
        assert!(inline[0].contains("return undefined") && !inline[1].contains("return"), "{inline:?}");
        // An alias with that name in the steps of another algorithm, or one that is no closure, is none of them.
        assert_eq!(ended("let f = closure()\n  perform B(x)\nperform D(f)")[2], " return ~unused~");
    }

    /// spec 020 FR1: the closures in front of the first step, which are made of steps that others go to (`before::settle`), have an end like any other closure, and the steps in front have none.
    #[test]
    fn closures_before_the_first_step_return_at_their_end() {
        let steps = "clause a\n\n  operation A(x)\n    perform steps.()\n    let steps = closure()\n      perform B(x)\n";
        let mut clauses = crate::file::parse(steps).expect("it reads");
        let Item::Algorithm(_, lines) = &mut clauses[0].items[0] else { panic!("an algorithm") };
        let closure = lines.pop().expect("the closure");
        lines.push(Line { label: None, step: Term::node(BEFORE, vec![]), body: vec![closure] });
        return_at_the_end(lines);
        let shown = |lines: &[Line]| lines.iter().map(|line| print::step(&line.step)).collect::<Vec<_>>();
        assert_eq!(shown(lines), ["perform steps.()", "return ~unused~", "before the first step"]);
        assert_eq!(shown(&lines[2].body), ["let steps = closure()"]);
        assert_eq!(shown(&lines[2].body[0].body), ["perform B(x)", "return ~unused~"]);
    }
}
