//! Writing the notation: terms to the one text that `parse.rs` reads back as the same term.

use crate::parse::COMPARISONS;
use crate::term::{Line, SEVERAL, Term, UNTRANSCRIBED};

/// How tightly an expression holds together, from sums to single things.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Level {
    Sum,
    Product,
    Power,
    Prefix,
    Postfix,
}

/// The operators written between their arguments: primitive, symbol, level of the result, of the
/// left and of the right argument.
const OPERATORS: &[(&str, &str, Level, Level, Level)] = &[
    ("add", "+", Level::Sum, Level::Sum, Level::Product),
    ("sub", "-", Level::Sum, Level::Sum, Level::Product),
    ("mul", "*", Level::Product, Level::Product, Level::Power),
    ("div", "/", Level::Product, Level::Product, Level::Power),
    ("modulo", "modulo", Level::Product, Level::Product, Level::Power),
    ("pow", "^", Level::Power, Level::Prefix, Level::Prefix),
];

/// The text of a name, `$x` for a place to fill.
fn name(term: &Term) -> String {
    match term {
        Term::Word(text) => text.clone(),
        Term::Meta(meta) => format!("${meta}"),
        Term::Node(..) | Term::List(_) => unreachable!("a name is a word: {term:?}"),
    }
}

/// Items joined by `separator`; `$xs...` for a place to fill with all of them.
fn joined(items: &Term, separator: &str, show: impl Fn(&Term) -> String) -> String {
    match items {
        Term::Meta(meta) => format!("${meta}..."),
        _ => items.parts().iter().map(show).collect::<Vec<_>>().join(separator),
    }
}

/// An expression.
pub fn expr(term: &Term) -> String {
    at(term, Level::Sum)
}

fn at(term: &Term, level: Level) -> String {
    let (text, own) = shown(term);
    if own < level { format!("({text})") } else { text }
}

fn arguments(args: &Term) -> String {
    joined(args, ", ", expr)
}

/// The text of an expression and its level.
fn shown(term: &Term) -> (String, Level) {
    let Term::Node(head, parts) = term else {
        return (name(term), Level::Postfix);
    };
    let mark = |open: &str, close: &str| format!("{open}{}{close}", name(&parts[0]));
    let text = match (*head, parts.as_slice()) {
        ("var", [Term::Meta(place)]) => format!("_${place}_"),
        ("var" | "math", [text]) => name(text),
        ("number", _) => mark("", "𝔽"),
        ("bigint", _) => mark("", "ℤ"),
        ("string", _) => mark("\"", "\""),
        ("enum", _) => mark("~", "~"),
        ("constant", _) => mark("@", ""),
        ("intrinsic", _) => mark("%", "%"),
        ("text", _) => mark("`", "`"),
        ("fieldname", _) => mark("[[", "]]"),
        ("codeunit" | "codepoint", [number, unicode]) => format!("<{} {}>", name(number), name(unicode)),
        ("undefined" | "null" | "true" | "false" | "this", []) => (*head).to_string(),
        ("newtarget", []) => "NewTarget".to_string(),
        ("node", []) => "thisNode".to_string(),
        ("thisnode", _) => mark("this |", "|"),
        ("symbol", _) => mark("symbol |", "|"),
        ("terminal", _) => mark("symbol `", "`"),
        ("algorithm", _) => mark("algorithm \"", "\""),
        ("alternative", _) => mark("⟨", "⟩"),
        ("child", [nt, ordinal]) => match ordinal.text() {
            "" => format!("|{}|", name(nt)),
            n => format!("|{}|^{n}", name(nt)),
        },
        ("listof", [kind]) => format!("« » of \"{}\"", name(kind)),
        ("list", [items]) => match items.parts() {
            [] if !matches!(items, Term::Meta(_)) => "« »".to_string(),
            _ => format!("« {} »", arguments(items)),
        },
        ("record", [schema, fields]) => {
            let field = |f: &Term| match f.parts() {
                [name_, value] => format!("[[{}]]: {}", name(name_), expr(value)),
                _ => name(f),
            };
            format!("{} {{ {} }}", name(schema), joined(fields, ", ", field))
        }
        ("find" | "filter", [alias, list, condition]) => {
            let which = if term.is("find") { "the" } else { "all" };
            let text = format!("{which} {} in {} satisfying ({})", name(alias), expr(list), cond(condition));
            return (text, Level::Prefix);
        }
        ("lookup", [rows, key]) => format!("table ({})[{}]", joined(rows, ", ", entry), expr(key)),
        ("field", [base, field]) => format!("{}.[[{}]]", at(base, Level::Postfix), name(field)),
        ("index", [base, index]) => format!("{}[{}]", at(base, Level::Postfix), expr(index)),
        ("call", [alg, args]) => format!("{}({})", name(alg), arguments(args)),
        ("method", [base, method, args]) => {
            format!("{}.{}({})", at(base, Level::Postfix), name(method), arguments(args))
        }
        ("internal", [base, method, args]) => {
            format!("{}.[[{}]]({})", at(base, Level::Postfix), name(method), arguments(args))
        }
        ("apply", [function, args]) => format!("{}.({})", at(function, Level::Postfix), arguments(args)),
        ("sdo", [op, node, args]) => {
            let applied = format!("{} of {}", name(op), at(node, Level::Postfix));
            let text = match args {
                Term::List(items) if items.is_empty() => applied,
                _ => format!("{applied} with ({})", arguments(args)),
            };
            // What follows `of` takes everything after it, so the whole is not a postfix base.
            return (text, Level::Prefix);
        }
        ("try", [inner]) => return (format!("? {}", at(inner, Level::Prefix)), Level::Prefix),
        ("bang", [inner]) => return (format!("! {}", at(inner, Level::Prefix)), Level::Prefix),
        ("prim", [primitive, args]) => {
            if let Some((_, symbol, own, left, right)) =
                OPERATORS.iter().find(|(op, ..)| *op == primitive.text())
            {
                let [a, b] = args.parts() else { unreachable!("an operator has two arguments") };
                return (format!("{} {symbol} {}", at(a, *left), at(b, *right)), *own);
            }
            if primitive.text() == "neg" {
                return (format!("- {}", at(&args.parts()[0], Level::Prefix)), Level::Prefix);
            }
            format!("#{}({})", name(primitive), arguments(args))
        }
        ("rest", [params]) => format!("rest({})", joined(params, ", ", param_of_closure)),
        ("restfrom", [from]) => format!("restFrom({})", arguments(from)),
        ("stepsof", [of]) => format!("stepsOf({})", arguments(of)),
        ("inline", [steps, captures, params]) => {
            let given = match params.parts() {
                [] => String::new(),
                _ => format!("given {}: ", joined(params, ", ", param_of_closure)),
            };
            let mut text = format!("steps({given}{})", joined(steps, "; ", step));
            if !matches!(captures, Term::List(names) if names.is_empty()) {
                text += &format!(" captures ({})", joined(captures, ", ", name));
            }
            text
        }
        ("new", [thing, fields]) => {
            let init = |f: &Term| format!("[[{}]]: {}", name(&f.parts()[0]), expr(&f.parts()[1]));
            match fields.parts() {
                [] => format!("new {} {{ }}", name(thing)),
                _ => format!("new {} {{ {} }}", name(thing), joined(fields, ", ", init)),
            }
        }
        ("closure" | "jobclosure", [params, captures]) => {
            let word = if *head == "closure" { "closure" } else { "job closure" };
            let mut text = format!("{word}({})", joined(params, ", ", param_of_closure));
            if !matches!(captures, Term::List(names) if names.is_empty()) {
                text += &format!(" captures ({})", joined(captures, ", ", name));
            }
            text
        }
        _ => unreachable!("not an expression: {term:?}"),
    };
    (text, Level::Postfix)
}

fn param_of_closure(param: &Term) -> String {
    match param.parts() {
        [mode, alias] if mode.text() == "required" => name(alias),
        [mode, alias] => format!("{} {}", name(mode), name(alias)),
        _ => unreachable!("a closure's parameter has a mode and a name"),
    }
}

/// A condition.
pub fn cond(term: &Term) -> String {
    let Term::Node(head, parts) = term else {
        return name(term);
    };
    match (*head, parts.as_slice()) {
        ("or", [items]) => joined(items, " or ", |c| nested(c, &["or", "implies"])),
        ("and", [items]) => joined(items, " and ", |c| nested(c, &["or", "and", "implies"])),
        ("implies", [premise, conclusion]) => format!("if {} then {}", cond(premise), cond(conclusion)),
        ("not", [inner]) => negated(inner),
        ("some" | "every" | "one", [alias, list, condition]) => {
            let quantifier = if *head == "one" { "exactly one" } else { head };
            format!("{quantifier} {} in {} satisfies ({})", name(alias), expr(list), cond(condition))
        }
        ("pred", [predicate, args]) => format!("#{}({})", name(predicate), arguments(args)),
        _ => related(term, false),
    }
}

/// A condition inside another, in parentheses when its constructor is one of `loose`.
fn nested(term: &Term, loose: &[&str]) -> String {
    match loose.iter().any(|head| term.is(head)) {
        true => format!("({})", cond(term)),
        false => cond(term),
    }
}

fn negated(inner: &Term) -> String {
    match inner {
        Term::Node(
            "is" | "isa" | "isoneof" | "present" | "hasfield" | "hasslot" | "hasmethod" | "contains",
            _,
        ) => related(inner, true),
        _ => format!("not {}", nested(inner, &["or", "and", "implies"])),
    }
}

/// A condition of the form subject, verb, object.
fn related(term: &Term, negative: bool) -> String {
    let Term::Node(head, parts) = term else { unreachable!("a condition is a node: {term:?}") };
    let is = if negative { "is not" } else { "is" };
    let has = if negative { "has no" } else { "has" };
    match (*head, parts.as_slice()) {
        ("is", [a, b]) => format!("{} {is} {}", expr(a), expr(b)),
        ("isoneof", [a, items]) => format!("{} {is} one of ({})", expr(a), arguments(items)),
        ("isa", [a, kind]) => {
            let kind = match kind.is("teither") {
                true => format!("({})", ty(kind)),
                false => ty(kind),
            };
            let vowel = kind
                .trim_start_matches(['(', '|'])
                .starts_with(['A', 'E', 'I', 'O', 'U', 'a', 'e', 'i', 'o', 'u']);
            let article = if vowel { "an" } else { "a" };
            format!("{} {is} {article} {kind}", expr(a))
        }
        ("present", [a]) => format!("{} {is} present", expr(a)),
        ("hasfield", [a, field]) => format!("{} {has} field [[{}]]", expr(a), name(field)),
        ("hasslot", [a, field]) => format!("{} {has} slot [[{}]]", expr(a), name(field)),
        ("hasmethod", [a, field]) => format!("{} {has} method [[{}]]", expr(a), name(field)),
        ("contains", [list, item]) => {
            let verb = if negative { "does not contain" } else { "contains" };
            format!("{} {verb} {}", expr(list), expr(item))
        }
        ("compare", [op, a, b]) => {
            let symbol = COMPARISONS.iter().find(|(_, n)| *n == op.text()).expect("a comparison").0;
            format!("{} {symbol} {}", expr(a), expr(b))
        }
        ("derives", [node, alternatives]) => {
            let shown = match alternatives {
                Term::Meta(meta) => format!("${meta}..."),
                _ => joined(alternatives, ", ", |alt| format!("⟨{}⟩", name(alt))),
            };
            format!("{} derives {shown}", expr(node))
        }
        _ => unreachable!("not a condition: {term:?}"),
    }
}

/// A kind of Abstract Closure: `Matcher(MatchState, MatcherContinuation): MatchState | ~failure~`.
pub fn closure_kind(term: &Term) -> String {
    let [of, params, returns] = term.parts() else { unreachable!("a kind has a name, parameters, a result") };
    format!("{}({}): {}", name(of), joined(params, ", ", ty), ty(returns))
}

/// Whether a type is a value whose place a pattern leaves open.
fn is_a_place_of_a_value(term: &Term) -> bool {
    matches!(term, Term::Node("tvalue", parts) if matches!(parts.as_slice(), [Term::Meta(_)]))
}

/// A term of a pattern with its constructors written out, as `phrase::read_pattern` reads them: `@teither([@tvalue($a), @tvalue($b)])`.
fn constructor(term: &Term) -> String {
    match term {
        Term::Node(head, parts) => {
            format!("@{head}({})", parts.iter().map(constructor).collect::<Vec<_>>().join(", "))
        }
        Term::List(items) => format!("[{}]", items.iter().map(constructor).collect::<Vec<_>>().join(", ")),
        _ => name(term),
    }
}

/// A type.
pub fn ty(term: &Term) -> String {
    let Term::Node(head, parts) = term else {
        return name(term);
    };
    match (*head, parts.as_slice()) {
        // In a pattern `"xml" | "html"` has places, `$a | $b`, and what stands at them is a value, which only its constructor says.
        ("teither", [Term::List(types)]) if types.iter().any(is_a_place_of_a_value) => constructor(term),
        ("teither", [types]) => joined(types, " | ", ty),
        ("tany", []) => "anything".to_string(),
        ("tname", [text]) => name(text),
        ("tnode", [nt]) => format!("|{}|", name(nt)),
        ("tvalue", [Term::Meta(_)]) => constructor(term),
        ("tvalue", [value]) => expr(value),
        ("tamong", [values]) => format!("one of {}", expr(values)),
        ("tlist", [item]) => format!("List of {}", single_type(item)),
        ("tnonempty", [item]) => format!("nonempty List of {}", single_type(item)),
        ("tcompletion", [kind, content]) => match content.is("tany") {
            true => name(kind),
            false => format!("{}({})", name(kind), ty(content)),
        },
        ("trecord", [fields]) => {
            let field = |f: &Term| match f.parts() {
                [name_, kind] => format!("[[{}]]: {}", name(name_), ty(kind)),
                _ => unreachable!("a field has a name and a type"),
            };
            format!("Record {{ {} }}", joined(fields, ", ", field))
        }
        ("tclosure", [params, returns]) => {
            format!("closure({}): {}", joined(params, ", ", ty), single_type(returns))
        }
        ("tslot", [words, slot]) => format!("{} with slot [[{}]]", name(words), name(slot)),
        ("texcept", [kind, other]) => format!("{} except {}", single_type(kind), single_type(other)),
        ("tfrom", [kind, field]) => format!("{} from [[{}]]", single_type(kind), name(field)),
        // So is one with its first value: only as a whole can it be read back.
        ("tdefault", [Term::Node("teither", kinds), _]) if matches!(kinds.as_slice(), [Term::List(types)] if types.iter().any(is_a_place_of_a_value)) => {
            constructor(term)
        }
        ("tdefault", [kind, value]) => format!("{} default {}", single_type(kind), at(value, Level::Prefix)),
        ("tinterval" | "tbelow", [kind, low, high]) => {
            let to = if term.is("tbelow") { "to below" } else { "to" };
            let (low, high) = (at(low, Level::Prefix), at(high, Level::Prefix));
            format!("{} from {low} {to} {high}", single_type(kind))
        }
        _ => unreachable!("not a type: {term:?}"),
    }
}

/// A type where only one fits, in parentheses when it is several.
fn single_type(term: &Term) -> String {
    match term.is("teither") {
        true => format!("({})", ty(term)),
        false => ty(term),
    }
}

/// A parameter of a header.
pub fn param(term: &Term) -> String {
    if let Term::Meta(_) = term {
        return name(term);
    }
    let [mode, alias, kind, default @ ..] = term.parts() else {
        unreachable!("a parameter has a mode, a name, a type")
    };
    let mut text = match mode.text() {
        "required" => name(alias),
        mode => format!("{mode} {}", name(alias)),
    };
    if !kind.is("tany") {
        text += &format!(": {}", ty(kind));
    }
    if let [default] = default {
        text += &format!(" = {}", expr(default));
    }
    text
}

/// What a line states, without the steps under it.
pub fn step(term: &Term) -> String {
    let Term::Node(head, parts) = term else {
        return name(term);
    };
    match (*head, parts.as_slice()) {
        ("let", [alias, value]) => format!("let {} = {}", name(alias), expr(value)),
        ("lets", [aliases, value]) => format!("let ({}) = {}", joined(aliases, ", ", name), expr(value)),
        ("set", [target, value]) => format!("set {} = {}", at(target, Level::Postfix), expr(value)),
        ("return", [value] | [value, _]) => format!("return {}", expr(value)),
        ("perform", [value]) => format!("perform {}", expr(value)),
        ("assert", [condition]) => format!("assert {}", cond(condition)),
        ("claim", [text]) => format!("assert \"{}\"", name(text).replace('"', "\\\"")),
        ("throw", [error]) => format!("throw {}", name(error)),
        ("note", [text]) => format!("note \"{}\"", name(text).replace('"', "\\\"")),
        ("act", [action, args]) => format!("#{}({})", name(action), arguments(args)),
        ("expand", [shorthand, args]) => format!("{}({})", name(shorthand), arguments(args)),
        ("steps", [steps]) => joined(steps, "; ", step),
        ("if", [condition]) => format!("if {} then", cond(condition)),
        ("ifthen", [condition, then]) => format!("if {} then {}", cond(condition), step(then)),
        ("ifthrows", [call, alias]) => format!("if {} throws {} then", expr(call), name(alias)),
        ("catch", [alias, result]) => format!("catch {} of {}", name(alias), name(result)),
        ("letorjump", [alias, value, result, label]) => {
            format!(
                "let {} = {} or jump to \"{}\" with {}",
                name(alias),
                expr(value),
                label.text(),
                name(result)
            )
        }
        ("ifthenelse", [condition, then, other]) => {
            format!("if {} then {} else {}", cond(condition), step(then), step(other))
        }
        ("elseif", [condition]) => format!("else if {} then", cond(condition)),
        ("elseifthen", [condition, then]) => format!("else if {} then {}", cond(condition), step(then)),
        ("ifgoeson", [condition, then]) => format!("if {} then {} and then", cond(condition), step(then)),
        ("elseifgoeson", [condition, then]) => {
            format!("else if {} then {} and then", cond(condition), step(then))
        }
        ("repeatwith", [after]) => format!("repeat followed by {}", step(after)),
        ("foreachat", [alias, list, place]) => {
            format!("for each {} in {} with the next at {}", name(alias), expr(list), name(place))
        }
        ("else", []) => "else".to_string(),
        ("elsedo", [then]) => format!("else {}", step(then)),
        ("while", [condition]) => format!("while {}", cond(condition)),
        ("whiledo", [condition, then]) => format!("while {} do {}", cond(condition), step(then)),
        ("until", [condition]) => format!("until {}", cond(condition)),
        // The generator adds the alias that says whether they were aborted.
        ("abortwhen", [condition, ..]) => format!("abort when {}", cond(condition)),
        ("earlier", [step]) => format!("earlier {}", self::step(step)),
        ("jumpto", [label]) => format!("jump to \"{}\"", label.text()),
        ("repeat" | "break" | "continue" | "landing" | UNTRANSCRIBED, []) => head.to_string(),
        // Only the generated Lean has it, and the tests of what it is made of.
        (crate::term::BEFORE, []) => "before the first step".to_string(),
        ("anyorder", []) => "in any order".to_string(),
        (SEVERAL, []) => "in one step".to_string(),
        ("parts", []) => "in parts".to_string(),
        (crate::before::FOLLOWING, [place, first]) => {
            let place = place.parts().iter().chain([first]).map(Term::text).collect::<Vec<_>>();
            format!("from step {}", place.join("."))
        }
        ("goeson", [s]) => format!("{} and then", step(s)),
        ("bytype", [of, table]) => format!("by type of {} in {}", expr(of), expr(table)),
        ("case", [kind]) => format!("case {}", name(kind)),
        ("foreach", [alias, list]) => format!("for each {} in {}", name(alias), expr(list)),
        ("foreachdo", [alias, list, then]) => {
            format!("for each {} in {} do {}", name(alias), expr(list), step(then))
        }
        ("foreachif", [alias, list, condition]) => {
            format!("for each {} in {} satisfying ({})", name(alias), expr(list), cond(condition))
        }
        ("foreachpair", [key, value, map]) => {
            format!("for each ({}, {}) in {}", name(key), name(value), expr(map))
        }
        ("foreachtuple", [aliases, list]) => {
            let word = if aliases.parts().len() == 2 { "tuple " } else { "" };
            format!("for each {word}({}) in {}", joined(aliases, ", ", name), expr(list))
        }
        _ => unreachable!("not a step: {term:?}"),
    }
}

/// An early error rule.
pub fn error(term: &Term) -> String {
    match (term, term.parts()) {
        (Term::Node("error", _), [condition]) => format!("error if {}", cond(condition)),
        (Term::Node("mustcover", _), [node, nt]) => format!("{} must cover |{}|", expr(node), name(nt)),
        (Term::Node("when", _), [condition, rule]) => format!("when {}: {}", cond(condition), error(rule)),
        (Term::Node("rulesof", _), [alternative]) => format!("rules of ⟨{}⟩", name(alternative)),
        (Term::Node(UNTRANSCRIBED, _), []) => UNTRANSCRIBED.to_string(),
        _ => name(term),
    }
}

/// What is said about an object, a function or a property.
pub fn fact(term: &Term) -> String {
    match term.parts() {
        _ if term.is("pred") => cond(term),
        [kind, args] => format!("{}({})", name(kind), joined(args, ", ", expr)),
        _ => name(term),
    }
}

/// A row of a table: a cell, or several.
pub fn row(term: &Term) -> String {
    term.parts().iter().map(expr).collect::<Vec<_>>().join(" => ")
}

/// A member of a Record, an object or an interface.
pub fn member(term: &Term) -> String {
    let [name, kind, only] = term.parts() else {
        unreachable!("a member has a name, a type and what it is for")
    };
    let only =
        if only.parts().is_empty() { String::new() } else { format!(" for {}", joined(only, ", ", expr)) };
    let kind = if kind.is("tany") { String::new() } else { format!(": {}", ty(kind)) };
    format!("{}{only}{kind}", expr(name))
}

/// A row of a table under a step.
pub fn entry(term: &Term) -> String {
    match term.parts() {
        [key, value] => format!("{} => {}", expr(key), expr(value)),
        _ => name(term),
    }
}

/// Steps, one per line, two spaces deeper for each level.
pub fn lines(steps: &[Line], indent: usize, out: &mut String) {
    for line in steps {
        out.push_str(&" ".repeat(indent));
        if let Some(label) = &line.label {
            out.push_str(&format!("[{label}] "));
        }
        out.push_str(&step(&line.step));
        out.push('\n');
        lines(&line.body, indent + 2, out);
    }
}

/// Any term, for messages.
pub fn any(term: &Term) -> String {
    let Term::Node(head, parts) = term else {
        return match term {
            Term::List(items) => items.iter().map(any).collect::<Vec<_>>().join(", "),
            _ => name(term),
        };
    };
    match crate::phrase::signature(head) {
        _ if *head == "init" => format!("[[{}]]: {}", name(&parts[0]), expr(&parts[1])),
        _ if *head == "tfield" => format!("[[{}]]: {}", name(&parts[0]), ty(&parts[1])),
        _ if *head == "param" => param(term),
        _ if TYPES.contains(head) => ty(term),
        _ if matches!(*head, "error" | "mustcover" | "when" | "rulesof") => error(term),
        _ if *head == "fact" => fact(term),
        _ if *head == "entry" => entry(term),
        _ if STEPS.contains(head) => step(term),
        _ if CONDITIONS.contains(head) => cond(term),
        _ => expr(term),
    }
}

/// The constructors of types.
const TYPES: &[&str] = &[
    "teither",
    "tany",
    "tname",
    "tnode",
    "tvalue",
    "tamong",
    "tlist",
    "tnonempty",
    "tcompletion",
    "trecord",
    "tclosure",
    "tslot",
    "texcept",
    "tdefault",
    "tfrom",
    "tinterval",
    "tbelow",
];

/// The constructors of steps.
const STEPS: &[&str] = &[
    "let",
    "lets",
    "set",
    "return",
    "perform",
    "assert",
    "claim",
    "throw",
    "note",
    "act",
    "expand",
    "steps",
    "if",
    "ifthen",
    "ifthenelse",
    "ifthrows",
    "catch",
    "letorjump",
    "jumpto",
    "landing",
    "elseif",
    "elseifthen",
    "ifgoeson",
    "elseifgoeson",
    "repeatwith",
    "foreachat",
    "else",
    "elsedo",
    "while",
    "whiledo",
    "until",
    "abortwhen",
    "repeat",
    "anyorder",
    SEVERAL,
    "parts",
    "goeson",
    "earlier",
    "bytype",
    "case",
    "foreach",
    "foreachdo",
    "foreachif",
    "foreachpair",
    "foreachtuple",
    "break",
    "continue",
];

/// The constructors of conditions.
const CONDITIONS: &[&str] = &[
    "is",
    "isoneof",
    "isa",
    "compare",
    "not",
    "and",
    "or",
    "implies",
    "present",
    "hasfield",
    "hasslot",
    "hasmethod",
    "contains",
    "some",
    "every",
    "one",
    "derives",
    "pred",
];

#[cfg(test)]
mod tests {
    use super::{any, step};

    /// spec 010 FR2: a message can name every step, by its line.
    #[test]
    fn every_step_can_be_shown() {
        for line in [
            "let x = 1",
            "let (x, y) = z",
            "set x = 1",
            "earlier set x = Least(x)",
            "return x",
            "perform Op(x)",
            "assert x is null",
            "throw TypeError",
            "note \"what it is for\"",
            "#append(x, y)",
            "let x = 1; let y = 2",
            "if x is null then",
            "if x is null then return y",
            "if x is null then return y else return z",
            "if x is null then return y else if y is null then return x else return z",
            "if x is null then let y = 1 and then",
            "else if x is null then",
            "else if x is null then return y",
            "else if x is null then let y = 1 and then",
            "else",
            "else return x",
            "let x = 1 and then",
            "while x is null",
            "while x is null do set x = 1",
            "repeat",
            "abort when x is null",
            "in one step",
            "in parts",
            "by type of x in ~sec-a~",
            "case Number",
            "for each x in y",
            "for each (x, y) in z",
            "for each (x, y, w) in z",
            "for each tuple (x, y) in z",
            "for each tuple in z",
            "for each x in y do perform Op(x)",
            "for each x in y satisfying (x is null)",
            "for each x in y with the next at z",
            "repeat followed by set x = 1",
            "catch E of x",
            "in any order",
            "landing",
            "until x is null",
            "break",
            "continue",
        ] {
            let (term, _) = crate::parse::line(line).unwrap_or_else(|e| panic!("{e:#}: {line}"));
            assert_eq!(step(&term), line);
            assert_eq!(any(&term), line);
        }
    }
}
