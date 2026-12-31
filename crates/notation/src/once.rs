//! What a sentence names once, and its meaning has twice, is computed once.
//!
//! “Append _x_ to the current attribute's name” (HTML §13.2.5) is `set $t = Appended($t, $x)`: the meaning has the attribute twice, and the
//! sentence asks for it once. An operation that is called twice can give two different Records, fetch something two times (Fetch §4.3, step 4.3),
//! or take twice as long at every level of a recursion. So a phrase takes no call for a place that its meaning has twice
//! (`Phrase::filled`), and here the call gets a name:
//!
//! - a step: `let it = TheCurrentAttribute(); set it.[[name]] = Appended(it.[[name]], x)`;
//! - a condition, which stands where no step can be in front of it: `some it in « Op(x) » satisfies (P(it) is true or Q(it) is true)`.
//!
//! Only where the call is made in every case: behind a condition of the phrase's own, a call in front would be one that the text does not make.
//! Where something new is made of the parts, an expression, nothing can stand in front of it, and the phrase is none for these words.

use crate::phrase::Phrase;
use crate::read::fill;
use crate::term::Term;

/// The names for what is computed once.
const NAMES: [&str; 2] = ["it", "that"];

/// What gives something else, or does something, each time that it is evaluated. The steps of a closure on the line (`inline`) run when it is
/// called, so what is in them is no part of the step.
const COMPUTED: &[&str] = &[
    "call",
    "method",
    "internal",
    "apply",
    "sdo",
    "expand",
    "try",
    "bang",
    "record",
    "new",
    "closure",
    "jobclosure",
    "inline",
    "rest",
    "restfrom",
    "stepsof",
];

/// The primitives that make something new, or say what is there now (`lean/Ecma/Notation/Prim.lean`). The others compute, and give the same for
/// the same each time.
const NEW: &[&str] = &[
    "copy",
    "reverse",
    "listConcat",
    "listOf",
    "listFrom",
    "listPrefix",
    "take",
    "drop",
    "allButLast",
    "integersFromTo",
    "replicate",
    "random",
    "currentTime",
    "currentTimeInNanoseconds",
    "agentRecord",
    "currentRealm",
    "runningContext",
    "newContext",
    "newCodeContext",
    "component",
    "activeFunction",
    "passedArguments",
    "resume",
    "resumeCaller",
    "implementationChoice",
    "anyByte",
    "anyBytes",
    "evaluateBuiltin",
    "ownProperty",
    "ownArrayIndexKeys",
    "ownStringKeys",
    "ownSymbolKeys",
    "waiterList",
    "garbage",
];

fn is_computed(term: &Term) -> bool {
    match term {
        Term::Node("prim", parts) => {
            let name = parts[0].text();
            NEW.contains(&name) || name.starts_with("new")
        }
        Term::Node(head, _) => COMPUTED.contains(head),
        _ => false,
    }
}

/// Whether a term can stand twice in the meaning of a phrase although the text has it once.
pub fn can_repeat(term: &Term) -> bool {
    !is_computed(term) && term.parts().iter().all(can_repeat)
}

/// A term with a name for each call in it, which `calls` has in their order.
fn named(term: &Term, calls: &mut Vec<Term>) -> Term {
    if is_computed(term) {
        let nth = calls.iter().position(|call| call == term).unwrap_or(calls.len());
        if nth == calls.len() {
            calls.push(term.clone());
        }
        return var(NAMES.get(nth).copied().unwrap_or_default());
    }
    match term {
        Term::Node(head, parts) => Term::Node(head, parts.iter().map(|part| named(part, calls)).collect()),
        Term::List(parts) => Term::List(parts.iter().map(|part| named(part, calls)).collect()),
        other => other.clone(),
    }
}

fn var(name: &str) -> Term {
    Term::node("var", vec![Term::word(name)])
}

/// Whether a pattern evaluates a place of it whatever is true, and before it changes anything.
fn always_has(pattern: &Term, name: &str) -> bool {
    match pattern {
        Term::Meta(own) => own == name,
        Term::Node("ifthen", parts) => always_has(&parts[0], name),
        Term::Node("ifthenelse", parts) => {
            always_has(&parts[0], name) || parts[1..].iter().all(|part| always_has(part, name))
        }
        // The first of several conditions is asked in any case, and so is what a loop or a search goes over.
        Term::Node("and" | "or", parts) => {
            parts[0].parts().first().is_some_and(|first| always_has(first, name))
        }
        Term::Node("foreachdo" | "some" | "every" | "one" | "the" | "filter", parts) => {
            always_has(&parts[1], name)
        }
        // What stands behind a step can have another value after it, or not be reached.
        Term::Node("steps", parts) => parts[0].parts().first().is_some_and(|first| always_has(first, name)),
        Term::Node("closure" | "inline" | "implies" | "whiledo", _) => false,
        _ => pattern.parts().iter().any(|part| always_has(part, name)),
    }
}

/// Whether a term has the alias, as one that it defines or refers to.
fn has_alias(term: &Term, name: &str) -> bool {
    term.text() == name || term.parts().iter().any(|part| has_alias(part, name))
}

/// Whether some step sets one of the names itself, and not something that it has: that would change the name and nothing else.
fn sets_a_name(term: &Term) -> bool {
    matches!(term, Term::Node("set", parts) if NAMES.iter().any(|name| parts[0] == var(name)))
        || term.parts().iter().any(sets_a_name)
}

/// Whether steps stand on one line with nothing under it, so that others can be in front of them.
fn is_a_whole_line(pattern: &Term) -> bool {
    match pattern {
        Term::Node("steps", parts) => parts[0].parts().iter().all(is_a_whole_line),
        Term::Node(head, _) => matches!(
            *head,
            "let" | "set" | "return" | "perform" | "assert" | "act" | "ifthen" | "ifthenelse" | "foreachdo"
        ),
        _ => false,
    }
}

/// “Let _a_ and _b_ be the result of …” gives them what is in a List (`lets`), and not both the same.
fn is_shared_out(pattern: &Term) -> bool {
    pattern.several().iter().filter(|step| step.is("let")).count() > 1
}

/// The meaning of a phrase with these parts, in which each call is made once.
pub fn filled(phrase: &Phrase, found: &[(String, Term)]) -> Option<Term> {
    let has_ours = |term: &Term| NAMES.iter().any(|own| has_alias(term, own));
    if has_ours(&phrase.pattern) || found.iter().any(|(_, term)| has_ours(term)) {
        return None;
    }
    let mut calls = Vec::new();
    let mut parts = Vec::new();
    for (name, term) in found {
        let is_named = phrase.twice.contains(name) && !can_repeat(term);
        if is_named && !always_has(&phrase.pattern, name) {
            return None;
        }
        parts.push((name.clone(), if is_named { named(term, &mut calls) } else { term.clone() }));
    }
    let meaning = fill(&phrase.pattern, &parts);
    if calls.len() > NAMES.len() || sets_a_name(&meaning) {
        return None;
    }
    let named = NAMES.iter().zip(calls);
    match phrase.category.as_str() {
        "test" => Some(named.rev().fold(meaning, |condition, (name, call)| {
            let list = Term::node("list", vec![Term::List(vec![call])]);
            Term::node("some", vec![Term::word(*name), list, condition])
        })),
        "step" | "line" if is_a_whole_line(&phrase.pattern) && !is_shared_out(&phrase.pattern) => {
            let mut steps: Vec<Term> =
                named.map(|(name, call)| Term::node("let", vec![Term::word(*name), call])).collect();
            steps.extend(meaning.several().iter().cloned());
            Some(Term::node("steps", vec![Term::List(steps)]))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::phrase::Phrasebook;
    use crate::print;
    use crate::read::{self, Language};
    use crate::vocabulary::Vocabulary;

    const BOOK: &str = "\
[atom]
@var($x)
  _$x_
$x.[[name]]
  $x:single's name
Op($x)
  $x:single's thing
#listLength($x)
  $x:single's size
new request { [[of]]: $x }
  a new request for $x
#newError(~TypeError~)
  a new error
steps(perform $x)
  an algorithm about $x:single

[test]
P($x) is true and $x is not null
  $x is good
$y is not null and Q($x) is true and $x is not 0
  with $y, $x is fine

[step]
set $x = Appended($x, $y)
  append $y to $x
set $x = $e; set $y = $e
  set $x and $y to $e
let $x = $e; let $y = $e
  let _$x_ and _$y_ be $e

[line]
if $c then $s
  If $c, then $s.
set $y = 1; set $x = Appended($x, $y)
  Count $y and append it to $x.
set $x = $e; set $y = $e
  Let $x and $y stand for $e.
if $y is not null then set $x = Appended($x, $y)
  Give $x what $y is.
if $x is not null then return $x
  Return $x if there is one.
$s
  $s:Step.
";

    fn readings(words: &str) -> Vec<String> {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let vocabulary = Vocabulary::default();
        let language = Language { book: &book, vocabulary: &vocabulary, standard: "a", own: None };
        let readings = read::every(language, "line", &words.into()).expect("it is short");
        readings.iter().map(|(term, _)| print::step(term)).collect()
    }

    /// spec 010 FR2, spec 020 FR1: what a sentence names once and its meaning has twice is computed once. Fetch §4.3, step 4.3, sets two aliases to
    /// the response of one request.
    #[test]
    fn a_sentence_computes_once_what_it_names_once() {
        for (words, meaning) in [
            ("Append _x_ to _y_'s name.", "set y.[[name]] = Appended(y.[[name]], x)"),
            (
                "Append _x_ to _y_'s thing's name.",
                "let it = Op(y); set it.[[name]] = Appended(it.[[name]], x)",
            ),
            ("Set _x_ and _y_ to _z_'s thing.", "let it = Op(z); set x = it; set y = it"),
            // One new thing each, and one algorithm, whose steps run when it is called.
            (
                "Set _x_ and _y_ to a new request for _z_.",
                "let it = new request { [[of]]: z }; set x = it; set y = it",
            ),
            ("Set _x_ and _y_ to a new error.", "let it = #newError(~TypeError~); set x = it; set y = it"),
            (
                "Set _x_ and _y_ to an algorithm about _z_'s thing.",
                "let it = steps(perform Op(z)); set x = it; set y = it",
            ),
            ("Set _x_ and _y_ to _z_'s size.", "set x = #listLength(z); set y = #listLength(z)"),
            ("Return _x_'s thing if there is one.", "let it = Op(x); if it is not null then return it"),
            (
                "If _x_'s thing is good, then set _y_ and _z_ to _x_'s thing.",
                "if some it in « Op(x) » satisfies (P(it) is true and it is not null) then let it = Op(x); set y = it; set z = it",
            ),
        ] {
            assert_eq!(readings(words), [meaning], "{words}");
        }
    }

    /// spec 020 FR1, spec 010 FR2: a primitive that makes something new is one of the machine's, by its name there.
    #[test]
    fn what_is_new_each_time_is_a_primitive() {
        let prims = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Ecma/Notation/Prim.lean");
        let prims = std::fs::read_to_string(prims).expect("the primitives are there");
        for name in super::NEW {
            assert!(prims.lines().any(|line| line.trim() == format!("| {name}")), "{name}");
        }
    }

    /// spec 020 FR1, spec 002 FR13: a call is not made where the text makes none, and a name of ours is not one of the text's. Such words stay without a meaning.
    #[test]
    fn no_call_is_made_that_the_text_does_not_make() {
        for words in [
            // Behind a condition that the meaning has itself.
            "Give _x_'s thing's name what _y_ is.",
            "If with _y_, _x_'s thing is fine, then set _y_ to _x_.",
            // Two names that get one call can be about two values in a List.
            "Let _x_ and _y_ be _z_'s thing.",
            "Append _it_ to _y_'s thing's name.",
            // The step would set our name and nothing else.
            "Append _x_ to _y_'s thing.",
            // A step of the meaning comes first, and can change what the call gives.
            "Count _y_ and append it to _y_'s thing's name.",
        ] {
            assert_eq!(readings(words), [""; 0], "{words}");
        }
        assert_eq!(readings("Give _x_ what _y_ is."), ["if y is not null then set x = Appended(x, y)"]);
    }
}
