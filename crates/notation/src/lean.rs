//! Generated Lean: the values of `Ecma.Notation` that the notation's terms stand for
//! (spec 010 FR4).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::grammar::{self, Lookahead, Production, Symbol};
use anyhow::{Context, Result, bail, ensure};

use crate::alternatives::{Alternatives, alternative_id};
use crate::before::FOLLOWING;
use crate::code::{Code, apply, atom, boolean, code_points, name, quoted};
use crate::term::{BEFORE, Line, NOT_GIVEN, SEVERAL, Term, UNTRANSCRIBED, in_chains, is_else, untranscribed};

// Grammars

/// What the abbreviations of code points stand for in a grammar, by their names: a terminal or a class of code points.
pub type Named = BTreeMap<String, Code>;

/// What an abbreviation stands for, from the first column of its table: a code point, or a general category of Unicode.
pub fn code_points_of(term: &Term) -> Result<Code> {
    Ok(match term {
        Term::Node("codepoint", parts) => {
            let digits = parts[0].text().strip_prefix("U+").unwrap_or_default();
            let cp = code_point(digits).with_context(|| format!("not a code point: {term:?}"))?;
            apply(".terminal", vec![Code::List(vec![atom(format!("0x{cp:X}"))])])
        }
        Term::Node("enum", parts) if parts[0].text() == "Space_Separator" => {
            apply(".descriptive", vec![atom(".spaceSeparator")])
        }
        _ => bail!("not a code point: {term:?}"),
    })
}

fn guard_mode(mode: char) -> Result<Code> {
    match mode {
        '+' => Ok(boolean(true)),
        '~' => Ok(boolean(false)),
        _ => bail!("a guard is +P or ~P"),
    }
}

fn symbol(symbol: &Symbol, named: &Named) -> Result<Code> {
    Ok(match symbol {
        Symbol::Terminal(text) => apply(".terminal", vec![code_points(text)]),
        Symbol::Nonterminal(nt, arguments) => {
            let argument = |a: &grammar::Argument| {
                let mode = match a.mode {
                    '+' => ".set",
                    '~' => ".unset",
                    _ => ".same",
                };
                atom(format!("⟨{}, {mode}⟩", name(&a.param).flat(false)))
            };
            apply(".nonterminal", vec![name(nt), Code::List(arguments.iter().map(argument).collect())])
        }
        Symbol::Named(abbreviation) => match abbreviation.strip_prefix("U+").and_then(code_point) {
            Some(cp) => apply(".terminal", vec![Code::List(vec![atom(format!("0x{cp:X}"))])]),
            None => {
                let known = named.get(abbreviation).cloned();
                known.with_context(|| format!("no code point is called <{abbreviation}>"))?
            }
        },
        Symbol::Interval(low, high) => {
            let end = |digits: &String| -> Result<Code> {
                let cp = code_point(digits).with_context(|| format!("no code point is U+{digits}"))?;
                Ok(atom(format!("0x{cp:X}")))
            };
            apply(".descriptive", vec![apply(".interval", vec![end(low)?, end(high)?])])
        }
        Symbol::Optional(inner) => apply(".opt", vec![self::symbol(inner, named)?]),
        Symbol::ButNot(inner, excluded, _) => {
            apply(".butNot", vec![self::symbol(inner, named)?, symbols(excluded, named)?])
        }
        Symbol::Prose(text) => apply(".descriptive", vec![descriptive(text)?]),
        Symbol::NoLineTerminator => atom(".noLineTerminator"),
        Symbol::Lookahead(relation, compared) => {
            let must = boolean(grammar::must_match(relation)?);
            match compared {
                Lookahead::Sequence(sequence) => {
                    apply(".lookahead", vec![must, Code::List(vec![symbols(sequence, named)?])])
                }
                Lookahead::Set(set) => {
                    let set = set.iter().map(|s| symbols(s, named)).collect::<Result<Vec<_>>>()?;
                    apply(".lookahead", vec![must, Code::List(set)])
                }
                Lookahead::Nonterminal(nt) => apply(".lookaheadNonterminal", vec![must, name(nt)]),
            }
        }
        Symbol::OnlyIf(text) => apply(".onlyIf", vec![only_if(text)?]),
        Symbol::Empty => bail!("[empty] beside other symbols"),
    })
}

/// The code point that hexadecimal digits write.
fn code_point(digits: &str) -> Option<u32> {
    u32::from_str_radix(digits, 16).ok().filter(|cp| *cp <= 0x10_FFFF)
}

fn symbols(list: &[Symbol], named: &Named) -> Result<Code> {
    Ok(Code::List(list.iter().map(|one| symbol(one, named)).collect::<Result<_>>()?))
}

/// A descriptive phrase (§5.1.5.10).
fn descriptive(text: &str) -> Result<Code> {
    let code_point = |t: &str| t.strip_prefix("U+").map(|hex| atom(format!("0x{hex}")));
    match text {
        "any Unicode code point" => return Ok(atom(".anyCodePoint")),
        "any Unicode code point with the Unicode property “ID_Start”" => return Ok(atom(".idStart")),
        "any Unicode code point with the Unicode property “ID_Continue”" => {
            return Ok(atom(".idContinue"));
        }
        _ => {}
    }
    if let Some(range) = text.strip_prefix("any Unicode code point in the inclusive interval from ")
        && let Some((low, high)) = range.split_once(" to ")
        && let (Some(low), Some(high)) = (code_point(low), code_point(high))
    {
        return Ok(apply(".interval", vec![low, high]));
    }
    bail!("no such descriptive phrase: {text}")
}

/// A condition on a right-hand side.
fn only_if(text: &str) -> Result<Code> {
    if let Some(rest) = text.strip_prefix("the MV of |")
        && let Some((nt, condition)) = rest.split_once("| ")
    {
        let interval = |t: &str| t.split_once(" to ").map(|(a, b)| (atom(a), atom(b)));
        if let Some(n) = condition.strip_prefix("≤ ") {
            return Ok(apply(".valueAtMost", vec![name(nt), atom(n)]));
        }
        if let Some(n) = condition.strip_prefix("> ") {
            return Ok(apply(".valueAbove", vec![name(nt), atom(n)]));
        }
        for (words, head) in [
            ("is in the inclusive interval from ", ".valueIn"),
            ("is not in the inclusive interval from ", ".valueNotIn"),
        ] {
            if let Some((low, high)) = condition.strip_prefix(words).and_then(interval) {
                return Ok(apply(head, vec![name(nt), low, high]));
            }
        }
    }
    if let Some(rest) = text.strip_prefix("the CapturingGroupNumber of |")
        && let Some((nt, _)) = rest.split_once('|')
        && text.contains("≤ CountLeftCapturingParensWithin(the |Pattern| containing ")
    {
        return Ok(apply(".groupExists", vec![name(nt)]));
    }
    bail!("no such condition on a right-hand side: {text}")
}

pub fn production(production: &Production, named: &Named) -> Result<Code> {
    let kind = match production.colons.as_str() {
        ":" => ".syntactic",
        "::" => ".lexical",
        _ => ".numericString",
    };
    let alternatives = production
        .each()
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let guards = a
                .guards
                .iter()
                .map(|g| {
                    Ok(atom(format!("({}, {})", guard_mode(g.mode)?.flat(false), name(&g.param).flat(false))))
                })
                .collect::<Result<Vec<_>>>()?;
            let shown: &[Symbol] = if a.symbols == [Symbol::Empty] { &[] } else { &a.symbols };
            Ok(Code::Fields(vec![
                ("id", name(&alternative_id(&production.name, i))),
                ("guards", Code::List(guards)),
                ("symbols", symbols(shown, named)?),
            ]))
        })
        .collect::<Result<Vec<_>>>()
        .with_context(|| format!("in the production of {}", production.name))?;
    Ok(Code::Fields(vec![
        ("nt", name(&production.name)),
        ("kind", atom(kind)),
        ("params", Code::List(production.params.iter().map(|p| name(p)).collect())),
        ("alternatives", Code::List(alternatives)),
    ]))
}

// Terms

/// The number a text of the notation writes: its numerator and denominator.
fn rational(text: &str) -> Result<(String, u64)> {
    let (sign, digits) = match text.strip_prefix('-') {
        Some(digits) => ("-", digits),
        None => ("", text.strip_prefix('+').unwrap_or(text)),
    };
    let (whole, fraction) = digits.split_once('.').unwrap_or((digits, ""));
    let denominator = 10u64.checked_pow(u32::try_from(fraction.len())?).context("too many decimals")?;
    let numerator = format!("{whole}{fraction}");
    let numerator = if numerator.starts_with("0x") {
        numerator
    } else {
        let trimmed = numerator.trim_start_matches('0');
        if trimmed.is_empty() { "0".to_string() } else { trimmed.to_string() }
    };
    Ok((format!("{sign}{numerator}"), denominator))
}

fn integer(text: &str) -> Code {
    if text.starts_with('-') { atom(format!("({text})")) } else { atom(text) }
}

/// The name of a field. Those of a realm's [[Intrinsics]] have the names of the intrinsics,
/// `[[%Array%]]`, which are without percent signs everywhere else.
fn field_name(text: &str) -> Code {
    name(text.strip_prefix('%').and_then(|t| t.strip_suffix('%')).unwrap_or(text))
}

/// The primitives that take a grammar symbol.
const ON_SYMBOLS: &[&str] = &[
    "charactersOf",
    "nodesIn",
    "childOf",
    "closest",
    "codePointCountExcluding",
    "covered",
    "emptyNode",
    "enclosing",
    "itemsIn",
    "longestPrefix",
    "parse",
];

/// A String of a web standard as it is meant. Between the quotes of the notation a `\` stands in front of a quotation mark and of itself (`web/tables.rs`), and in front of anything else it is itself. ECMA-262's
/// Strings are as its text has them: the escape sequences of JSON (§25.5.2.3) are written with their backslash.
fn meant(term: &Term) -> Option<Term> {
    let Term::Node("string", parts) = term else { return None };
    let text = parts[0].text();
    if !text.contains('\\') {
        return None;
    }
    let mut out = String::new();
    let mut all = text.chars().peekable();
    while let Some(c) = all.next() {
        let escaped = all.next_if(|next| c == '\\' && matches!(next, '\\' | '"'));
        out.push(escaped.unwrap_or(c));
    }
    Some(Term::node("string", vec![Term::word(out)]))
}

/// A value written out, when the term is one.
pub fn literal(term: &Term) -> Result<Option<Code>> {
    let Term::Node(head, parts) = term else { return Ok(None) };
    let text = parts.first().map_or("", Term::text);
    Ok(Some(match *head {
        "undefined" | "null" => atom(format!(".{head}")),
        "true" | "false" => apply(".bool", vec![atom(*head)]),
        "string" => apply(".string", vec![atom(format!("u%{}", quoted(text)))]),
        "enum" => apply(".enum", vec![name(text)]),
        "intrinsic" if text.starts_with("Symbol.") && text != "Symbol.prototype" => {
            apply(".symbol", vec![name(text)])
        }
        "intrinsic" => apply(".intrinsic", vec![name(text)]),
        "text" => apply(".text", vec![code_points(text)]),
        "terminal" => apply(".terminal", vec![code_points(text)]),
        "fieldname" => apply(".field", vec![name(text)]),
        "symbol" => apply(".nonterminal", vec![name(text)]),
        "algorithm" => apply(".algorithm", vec![name(text)]),
        "codeunit" => apply(".codeUnit", vec![atom(text)]),
        "codepoint" => apply(".codePoint", vec![atom(text.replace("U+", "0x"))]),
        "bigint" => apply(".bigint", vec![integer(text)]),
        "math" => match text {
            "+∞" => apply(".infinity", vec![boolean(false)]),
            "-∞" => apply(".infinity", vec![boolean(true)]),
            _ => {
                let (numerator, denominator) = rational(text)?;
                apply(".math", vec![integer(&numerator), atom(denominator.to_string())])
            }
        },
        "number" => {
            let number = match text {
                "NaN" => atom(".nan"),
                "+∞" => apply(".infinity", vec![boolean(false)]),
                "-∞" => apply(".infinity", vec![boolean(true)]),
                "-0" => atom(".negativeZero"),
                _ => {
                    let (numerator, denominator) = rational(text)?;
                    apply(".rational", vec![integer(&numerator), atom(denominator.to_string())])
                }
            };
            apply(".number", vec![number])
        }
        _ => return Ok(None),
    }))
}

/// The types that have a constructor of their own, and the kinds, by their names in the notation.
const TYPES: &[(&str, &str)] = &[
    ("Boolean", ".boolean"),
    ("String", ".string"),
    ("Symbol", ".symbol"),
    ("Number", ".number"),
    ("BigInt", ".bigint"),
    ("Object", ".object"),
    ("language value", ".kind .languageValue"),
    ("property key", ".kind .propertyKey"),
    ("array index", ".kind .arrayIndex"),
    ("Private Name", ".kind .privateName"),
    ("mathematical value", ".kind .mathematicalValue"),
    ("integer", ".kind .integer"),
    ("nonnegative integer", ".kind .nonNegativeInteger"),
    ("positive integer", ".kind .positiveInteger"),
    ("integral Number", ".kind .integralNumber"),
    ("nonnegative integral Number", ".kind .nonNegativeIntegralNumber"),
    ("nonnegative finite Number", ".kind .nonNegativeFiniteNumber"),
    ("Abstract Closure", ".kind .closure"),
    ("Job Abstract Closure", ".kind .jobClosure"),
    ("execution context", ".kind .executionContext"),
    ("ECMAScript code execution context", ".kind .executionContext"),
    (
        "nonnegative extended mathematical value",
        ".interval (.either [.kind .mathematicalValue, .lit (.infinity false)]) (.math 0 1) (.infinity false)",
    ),
    ("Synchronize event", ".record n%\"Synchronize\""),
    (
        "Shared Data Block event",
        ".either [.record n%\"ReadSharedMemory\", .record n%\"WriteSharedMemory\", .record n%\"ReadModifyWriteSharedMemory\"]",
    ),
    (
        "Memory event",
        ".either [.record n%\"ReadSharedMemory\", .record n%\"WriteSharedMemory\", .record n%\"ReadModifyWriteSharedMemory\", \
         .record n%\"Synchronize\", .record n%\"host-specific event\"]",
    ),
    ("Data Block", ".kind .dataBlock"),
    ("Shared Data Block", ".kind .sharedDataBlock"),
    ("byte value", ".kind .byte"),
    ("List", ".kind .list"),
    ("Record", ".kind .record"),
    ("Parse Node", ".kind .parseNode"),
    ("nonterminal instance", ".kind .nonterminalInstance"),
    ("grammar symbol", ".kind .grammarSymbol"),
    ("nonterminal", ".kind .nonterminal"),
    ("code unit", ".kind .codeUnit"),
    ("leading surrogate", ".kind .leadingSurrogate"),
    ("trailing surrogate", ".kind .trailingSurrogate"),
    ("code point", ".kind .codePoint"),
    ("source text", ".kind .sourceText"),
    ("algorithm steps", ".kind .algorithmSteps"),
    ("agent signifier", ".kind .agentSignifier"),
    ("internal slot name", ".kind .fieldName"),
    ("function object", ".kind .functionObject"),
    ("constructor", ".kind .constructor"),
    ("ECMAScript function object", ".kind .ecmaScriptFunction"),
    ("builtin function object", ".kind .builtinFunction"),
    ("bound function exotic object", ".kind .boundFunction"),
    ("ordinary object", ".kind .ordinaryObject"),
    ("extensible object", ".kind .extensibleObject"),
    ("ordinary extensible object", ".kind .ordinaryExtensibleObject"),
    ("Array", ".kind .array"),
    ("Array exotic object", ".kind .array"),
    ("String exotic object", ".kind .stringExotic"),
    ("arguments exotic object", ".kind .argumentsExotic"),
    ("TypedArray", ".kind .typedArray"),
    ("module namespace exotic object", ".kind .moduleNamespace"),
    ("Module Namespace Object", ".kind .moduleNamespace"),
    ("Proxy exotic object", ".kind .proxy"),
    ("immutable prototype exotic object", ".kind .immutablePrototype"),
    ("Promise", ".kind .promise"),
    ("Generator", ".kind .generator"),
    ("AsyncGenerator", ".kind .asyncGenerator"),
    ("IteratorResult", ".kind .iteratorResult"),
    ("FinalizationRegistry", ".kind .finalizationRegistry"),
    ("ForIn Iterator", ".withSlot n%\"RemainingKeys\""),
    ("property name", ".string"),
    ("finite time value", ".kind .integralNumber"),
    ("time value", ".either [.kind .integralNumber, .lit (.number .nan)]"),
    ("DataView", ".withSlot n%\"DataView\""),
    ("iterator object", ".object"),
    ("CharSet", ".kind .charSet"),
    ("character", ".kind .codePoint"),
    ("Record of intrinsics", ".kind .record"),
    ("Matcher", ".kind .closure"),
    ("MatcherContinuation", ".kind .closure"),
    ("RegExp instance", ".withSlot n%\"RegExpMatcher\""),
    ("WeakRef", ".withSlot n%\"WeakRefTarget\""),
    ("modification function", ".kind .closure"),
    ("Uint8Array", ".withSlot n%\"TypedArrayName\""),
    ("ArrayBuffer", ".withSlot n%\"ArrayBufferData\""),
    ("SharedArrayBuffer", ".withSlot n%\"ArrayBufferData\""),
    // The values of the column “Element Type” (§23.2, Table 67).
    (
        "TypedArray element type",
        ".either [.lit (.enum n%\"int8\"), .lit (.enum n%\"uint8\"), .lit (.enum n%\"uint8clamped\"), \
         .lit (.enum n%\"int16\"), .lit (.enum n%\"uint16\"), .lit (.enum n%\"int32\"), \
         .lit (.enum n%\"uint32\"), .lit (.enum n%\"bigint64\"), .lit (.enum n%\"biguint64\"), \
         .lit (.enum n%\"float16\"), .lit (.enum n%\"float32\"), .lit (.enum n%\"float64\")]",
    ),
];

/// Whether a name of a type has a meaning here.
pub fn is_known_type(name: &str) -> bool {
    TYPES.iter().any(|(known, _)| *known == name)
}

/// Schemas whose names do not end in “Record”.
const SCHEMAS: &[&str] =
    &["Property Descriptor", "PrivateElement", "MatchState", "CaptureRange", "AsyncGeneratorRequest"];

/// The id of the lookup in a table by its columns: the one that is looked up, and that of the value, if
/// a step asks for one.
pub fn lookup(table: &str, from: &str, to: Option<&str>) -> String {
    match to {
        Some(to) => format!("{table}:{from}:{to}"),
        None => format!("{table}:{from}"),
    }
}

/// Shorthands by name: their parameters and steps.
pub type Shorthands<'a> = BTreeMap<&'a str, (Vec<&'a str>, &'a [Line])>;

/// Writes the notation's terms as Lean.
pub struct Writer<'a> {
    pub shorthands: Shorthands<'a>,
    pub alternatives: Alternatives,
    /// The early errors of the parts, by the alternative they are for.
    pub errors: BTreeMap<String, Vec<&'a Term>>,
    /// Names of types beside those of `TYPES`, with their Lean: a standard's own.
    pub types: &'a [(String, Term)],
    /// The operations that take a grammar symbol: `ParseText(_sourceText_, |Script|)`.
    pub on_symbols: BTreeSet<&'a str>,
    /// Whether it is a web standard, whose structs are Records with the names that it gives them, and whose words about lists and maps
    /// are defined by the Infra Standard (`WORDS`).
    pub web: bool,
    /// The algorithm that is written.
    pub within: RefCell<String>,
    /// What is around the step that is written, the innermost last: a jump goes to a label in one of them.
    pub scopes: RefCell<Vec<Scope>>,
}

/// The words of the notation that the Infra Standard defines for lists, sets and maps alike, and the operation of its transcription that
/// says what each means (`spec-data/infra/`): `x[i]` is an item of a list, or the value of an entry of a map. In a web standard the word
/// calls that operation, and in the operation itself it is the machine's, which knows only lists.
pub const WORDS: &[(&str, &str)] = &[
    ("x[i]", "ItemAt"),
    ("set x[i] = v", "SetItemAt"),
    ("x contains i", "IsAnItemOf"),
    ("#isEmpty(x)", "HasNoItems"),
    ("#listLength(x)", "SizeOf"),
    ("#copy(x)", "CloneOf"),
    ("#remove(i, x)", "RemoveItem"),
    ("for each (k, v) in x", "PairsOf"),
];

/// What a step is in, as far as a jump has to know.
#[derive(Clone)]
pub enum Scope {
    /// A list with labeled steps, which is a loop over the pieces that start at them: the alias that has the piece to go on with, and the
    /// number of the piece at each label.
    Labels(String, BTreeMap<String, usize>),
    /// A loop of the text, with the alias that says how it ends when steps in a loop of ours end it: `~break~` or `~continue~`.
    Loop(String),
    /// Steps that end when a condition is true, which is asked in front of each: the alias that says that it was, and the condition.
    Abort(String, Term),
    /// The steps of a closure run later: nothing in them can jump out.
    Closure,
}

/// Aliases replaced by expressions, to write a shorthand out.
fn replace(term: &Term, with: &BTreeMap<&str, &Term>) -> Term {
    match term {
        Term::Node("var", parts) => match with.get(parts[0].text()) {
            Some(value) => (*value).clone(),
            None => term.clone(),
        },
        Term::Node(head, parts) => Term::Node(head, parts.iter().map(|p| replace(p, with)).collect()),
        Term::List(parts) => Term::List(parts.iter().map(|p| replace(p, with)).collect()),
        Term::Word(_) | Term::Meta(_) => term.clone(),
    }
}

fn replace_lines(lines: &[Line], with: &BTreeMap<&str, &Term>) -> Vec<Line> {
    lines
        .iter()
        .map(|l| Line { label: None, step: replace(&l.step, with), body: replace_lines(&l.body, with) })
        .collect()
}

/// A step's place, packed: 3.a.ii is `0x030102`.
fn path_of(path: &[usize]) -> Result<Code> {
    let mut out = String::from("0x");
    for digit in path {
        ensure!(*digit < 256, "more than 255 steps in a row");
        let _ = write!(out, "{digit:02X}");
    }
    Ok(atom(out))
}

/// The code of each part of a list.
fn each(list: &Term, code: impl Fn(&Term) -> Result<Code>) -> Result<Code> {
    Ok(Code::List(list.parts().iter().map(code).collect::<Result<_>>()?))
}

fn names(list: &Term) -> Code {
    Code::List(list.parts().iter().map(|n| name(n.text())).collect())
}

impl Writer<'_> {
    /// The operation that says what a word means here, or `None` where it is the machine's.
    fn defined(&self, word: &str) -> Option<&'static str> {
        let (_, operation) = WORDS.iter().find(|(known, _)| *known == word).expect("it is one of them");
        (self.web && *self.within.borrow() != *operation).then_some(*operation)
    }

    /// A goal symbol with grammatical parameters, `FormalParameters[+Yield, ~Await]`: a number has a
    /// bit for each parameter of the production.
    fn goal(&self, name_and_args: &str) -> Result<Code> {
        let (nt, args) = name_and_args.split_once('[').context("no parameters")?;
        let args = args.strip_suffix(']').context("no end of the parameters")?;
        // The productions of ECMA-262 are not among those of a text of the web. Without any of its parameters a symbol is the same in whatever order they are.
        if self.web
            && self.alternatives.params(nt).is_err()
            && args.split(", ").all(|arg| arg.starts_with('~'))
        {
            return Ok(apply(".goal", vec![name(nt), atom("0")]));
        }
        let params = self.alternatives.params(nt)?;
        let mut bits = 0;
        let mut given = 0;
        for arg in args.split(", ") {
            let (sign, param) = arg.split_at(1);
            let at = params.iter().position(|p| p == param);
            let at = at.with_context(|| format!("`{nt}` has no parameter [{param}]"))?;
            match sign {
                "+" => bits |= 1 << at,
                "~" => {}
                _ => bail!("not an argument of a goal symbol: {arg}"),
            }
            given += 1;
        }
        ensure!(given == params.len(), "`{nt}` has {} parameters: {name_and_args}", params.len());
        Ok(apply(".goal", vec![name(nt), atom(bits.to_string())]))
    }

    pub fn expr(&self, term: &Term) -> Result<Code> {
        if let Term::Node("symbol", parts) = term
            && parts[0].text().contains('[')
        {
            return Ok(apply(".lit", vec![self.goal(parts[0].text())?]));
        }
        // An optional argument in front of one that is given: an alias that no algorithm declares is not present where it is passed on.
        if matches!(term, Term::Node("enum", parts) if parts[0].text() == NOT_GIVEN) {
            return Ok(apply(".var", vec![name(NOT_GIVEN)]));
        }
        let meant = if self.web { meant(term) } else { None };
        if let Some(literal) = literal(meant.as_ref().unwrap_or(term))? {
            return Ok(apply(".lit", vec![literal]));
        }
        let Term::Node(head, parts) = term else { bail!("not an expression: {term:?}") };
        let text = |i: usize| parts[i].text();
        let expr = |i: usize| self.expr(&parts[i]);
        let exprs = |i: usize| each(&parts[i], |t| self.expr(t));
        // A grammar symbol is no Parse Node: `|X|` there would be a part that was not found.
        let symbols = parts.iter().chain(parts.last().map_or(&[][..], |args| args.parts()));
        let takes_symbols = match *head {
            "sdo" => text(0) == "Contains",
            "call" => self.on_symbols.contains(text(0)),
            "prim" => ON_SYMBOLS.contains(&text(0)),
            "find" | "list" | "record" => true,
            _ => false,
        };
        if !takes_symbols && let Some(symbol) = symbols.into_iter().find(|t| t.is("symbol")) {
            bail!("|{}| is no part of the rule's production: {term:?}", symbol.parts()[0].text());
        }
        Ok(match *head {
            "var" => apply(".var", vec![name(text(0))]),
            "this" => atom(".thisValue"),
            "newtarget" => atom(".newTarget"),
            "node" | "thisnode" => atom(".thisNode"),
            "child" => {
                let occurrence: usize = if text(1).is_empty() { 1 } else { text(1).parse()? };
                apply(".child", vec![name(text(0)), atom((occurrence - 1).to_string())])
            }
            "list" => apply(".list", vec![exprs(0)?]),
            // The words are for the reader and the round trip. What is put into the list decides what it has.
            "listof" => apply(".list", vec![Code::List(vec![])]),
            "record" => {
                let fields = parts[1].parts().iter().map(|f| name(f.parts()[0].text())).collect();
                let values = each(&parts[1], |f| self.expr(&f.parts()[1]))?;
                apply(".record", vec![name(text(0)), Code::List(fields), values])
            }
            "new" => {
                let fields = parts[1].parts().iter().map(|f| name(f.parts()[0].text())).collect();
                let values = each(&parts[1], |f| self.expr(&f.parts()[1]))?;
                let record = apply(".record", vec![name(text(0)), Code::List(fields), values]);
                // The interface `URL` has a constructor of that name, and the struct is another thing.
                apply(".call", vec![name(&format!("a new {}", text(0))), Code::List(vec![record])])
            }
            "field" => apply(".field", vec![expr(0)?, field_name(text(1))]),
            "index" => match self.defined("x[i]") {
                Some(operation) => {
                    apply(".call", vec![name(operation), Code::List(vec![expr(0)?, expr(1)?])])
                }
                None => apply(".index", vec![expr(0)?, expr(1)?]),
            },
            "prim"
                if text(0) == "listLength"
                    && let Some(operation) = self.defined("#listLength(x)") =>
            {
                apply(".call", vec![name(operation), exprs(1)?])
            }
            "prim"
                if text(0) == "copy"
                    && let Some(operation) = self.defined("#copy(x)") =>
            {
                apply(".call", vec![name(operation), exprs(1)?])
            }
            "call" => apply(".call", vec![name(text(0)), exprs(1)?]),
            "method" => apply(".method", vec![expr(0)?, name(text(1)), exprs(2)?]),
            "internal" => apply(".internalMethod", vec![expr(0)?, name(text(1)), exprs(2)?]),
            "apply" => apply(".apply", vec![expr(0)?, exprs(1)?]),
            "sdo" => apply(".sdo", vec![name(text(0)), expr(1)?, exprs(2)?]),
            // “the _to_ in the row whose _from_ is _key_”: the lookup by those columns.
            "prim" if text(0) == "tableValue" && parts[1].parts().len() == 4 => {
                let [table, from, key, to] = parts[1].parts() else { unreachable!("four were counted") };
                let named = |t: &Term| t.parts()[0].text().to_string();
                let id = lookup(&named(table), &named(from), Some(&named(to)));
                let table = apply(".lit", vec![apply(".enum", vec![name(&id)])]);
                apply(".prim", vec![atom(".tableValue"), Code::List(vec![table, self.expr(key)?])])
            }
            "prim" => apply(".prim", vec![atom(format!(".{}", text(0))), exprs(1)?]),
            "try" => apply(".returnIfAbrupt", vec![expr(0)?]),
            "bang" => apply(".mustBeNormal", vec![expr(0)?]),
            "find" => apply(".find", vec![name(text(0)), expr(1)?, self.cond(&parts[2])?]),
            // “the number of _xs_ that …”, “… for each of _xs_ that …”: the List is made by steps where it stands.
            "filter" if self.web => {
                let list = Term::word(format!("the {} there are", text(0)));
                let make = Term::node("let", vec![list.clone(), term.clone()]);
                let captures = Term::List(crate::aliases::used(term).iter().map(Term::word).collect());
                let mut steps = self.step(&make, &[], &[0])?;
                steps.push(apply(".return_", vec![path_of(&[0])?, apply(".var", vec![name(list.text())])]));
                // They are called where they stand. What they give is a Completion Record also in an algorithm that gives none.
                let closure = apply(
                    ".closure",
                    vec![boolean(true), Code::List(vec![]), names(&captures), Code::List(steps)],
                );
                let called = apply(".apply", vec![closure, Code::List(vec![])]);
                apply(if can_throw(term) { ".returnIfAbrupt" } else { ".mustBeNormal" }, vec![called])
            }
            _ => bail!("no expression `{head}`"),
        })
    }

    pub fn cond(&self, term: &Term) -> Result<Code> {
        let Term::Node(head, parts) = term else { bail!("not a condition: {term:?}") };
        let text = |i: usize| parts[i].text();
        let expr = |i: usize| self.expr(&parts[i]);
        let exprs = |i: usize| each(&parts[i], |t| self.expr(t));
        let cond = |i: usize| self.cond(&parts[i]);
        let conds = |i: usize| each(&parts[i], |t| self.cond(t));
        // It would always be false: the text of the node is what can be a String.
        let is_node = |term: &Term| term.is("child") || term.is("thisnode");
        let others = parts
            .get(1)
            .map_or(&[][..], |other| if other.is("string") { &parts[1..2] } else { other.parts() });
        if matches!(*head, "is" | "isoneof")
            && is_node(&parts[0])
            && others.iter().any(|term| term.is("string"))
        {
            bail!("a Parse Node is compared with a String: {term:?}");
        }
        Ok(match *head {
            "is" => apply(".is", vec![expr(0)?, expr(1)?]),
            "isoneof" => apply(".isOneOf", vec![expr(0)?, exprs(1)?]),
            "isa" => apply(".isA", vec![expr(0)?, self.ty(&parts[1])?]),
            "compare" => apply(".compare", vec![atom(format!(".{}", text(0))), expr(1)?, expr(2)?]),
            "not" => apply(".not", vec![cond(0)?]),
            "and" => apply(".and", vec![conds(0)?]),
            "or" => apply(".or", vec![conds(0)?]),
            "implies" => apply(".implies", vec![cond(0)?, cond(1)?]),
            "present" => apply(".isPresent", vec![expr(0)?]),
            "pred" if text(0) == "hasParameter" && parts[1].parts().len() != 2 => {
                bail!("a parameter of a production outside its early errors")
            }
            "hasfield" => apply(".hasField", vec![expr(0)?, field_name(text(1))]),
            "hasslot" => apply(".hasSlot", vec![expr(0)?, name(text(1))]),
            "hasmethod" => apply(".hasInternalMethod", vec![expr(0)?, name(text(1))]),
            "contains" => match self.defined("x contains i") {
                Some(operation) => holds(operation, Code::List(vec![expr(1)?, expr(0)?])),
                None => apply(".contains", vec![expr(0)?, expr(1)?]),
            },
            "pred"
                if text(0) == "isEmpty"
                    && let Some(operation) = self.defined("#isEmpty(x)") =>
            {
                holds(operation, exprs(1)?)
            }
            "some" => apply(".exists_", vec![name(text(0)), expr(1)?, cond(2)?]),
            "every" => apply(".forall_", vec![name(text(0)), expr(1)?, cond(2)?]),
            "one" => apply(".existsOne", vec![name(text(0)), expr(1)?, cond(2)?]),
            "pred" if text(0) == "isInTable" && parts[1].parts().len() == 3 => {
                let [table, from, key] = parts[1].parts() else { unreachable!("three were counted") };
                let id = lookup(table.parts()[0].text(), from.parts()[0].text(), None);
                let table = apply(".lit", vec![apply(".enum", vec![name(&id)])]);
                apply(".pred", vec![atom(".isInTable"), Code::List(vec![table, self.expr(key)?])])
            }
            // “the enclosing |X| has a [P] parameter”
            "pred" if text(0) == "hasParameter" && parts[1].parts()[0].is("symbol") => {
                let [around, param] = parts[1].parts() else { bail!("not a parameter: {term:?}") };
                let (nt, param) = (around.parts()[0].text(), param.parts()[0].text());
                let at = self.alternatives.params(nt)?.iter().position(|p| p == param);
                let at = at.with_context(|| format!("`{nt}` has no parameter [{param}]"))?;
                let around = apply(
                    ".prim",
                    vec![atom(".enclosing"), Code::List(vec![self.expr(around)?, atom(".thisNode")])],
                );
                let at = apply(".lit", vec![apply(".math", vec![atom(at.to_string()), atom("1")])]);
                apply(".pred", vec![atom(".hasParameter"), Code::List(vec![around, at])])
            }
            "pred" => apply(".pred", vec![atom(format!(".{}", text(0))), exprs(1)?]),
            "derives" => {
                let patterns = parts[1].parts().iter().map(|text| self.alternatives.patterns(text.text()));
                let patterns = patterns.collect::<Result<Vec<_>>>()?.concat();
                apply(".isInstanceOf", vec![expr(0)?, Code::List(patterns)])
            }
            _ => bail!("no condition `{head}`"),
        })
    }

    pub fn ty(&self, term: &Term) -> Result<Code> {
        let Term::Node(head, parts) = term else { bail!("not a type: {term:?}") };
        let text = |i: usize| parts[i].text();
        let ty = |i: usize| self.ty(&parts[i]);
        Ok(match *head {
            "tany" => atom(".any"),
            "tname" => {
                let words = text(0);
                let known = TYPES.iter().find(|(n, _)| *n == words);
                if let Some((_, meaning)) = self.types.iter().find(|(n, _)| n == words) {
                    self.ty(meaning)?
                } else if let Some((_, code)) = known {
                    match code.split_once(' ') {
                        Some((head, arg)) => apply(head, vec![atom(arg)]),
                        None => atom(*code),
                    }
                } else if let Some(error) = words.strip_suffix("Error object") {
                    apply(".errorObject", vec![name(&format!("{error}Error"))])
                } else if words.ends_with(" Record")
                    || SCHEMAS.contains(&words)
                    || self.web && words.starts_with(|c: char| c.is_ascii_alphabetic())
                {
                    // A struct of a web standard is a Record of its name.
                    apply(".record", vec![name(words)])
                } else {
                    bail!("no type `{words}`")
                }
            }
            "tnode" => apply(".node", vec![name(text(0))]),
            "tvalue" => match parts[0] {
                Term::Node("undefined", _) => atom(".undefined"),
                Term::Node("null", _) => atom(".null"),
                _ => {
                    let value =
                        literal(&parts[0])?.with_context(|| format!("not a value: {:?}", parts[0]))?;
                    apply(".lit", vec![value])
                }
            },
            "tlist" => apply(".listOf", vec![ty(0)?]),
            "tnonempty" => apply(".nonEmptyListOf", vec![ty(0)?]),
            "tcompletion" => {
                let kind = match text(0) {
                    kind @ ("normal" | "abrupt") => format!(".{kind}"),
                    kind => format!(".{kind}_"),
                };
                apply(".completion", vec![atom(kind), ty(1)?])
            }
            "teither" => apply(".either", vec![each(&parts[0], |t| self.ty(t))?]),
            "trecord" => {
                let fields = parts[0].parts().iter().map(|f| name(f.parts()[0].text())).collect();
                let types = each(&parts[0], |f| self.ty(&f.parts()[1]))?;
                apply(".recordWith", vec![Code::List(fields), types])
            }
            // What it takes and returns is for the generator to compare (`closures.rs`).
            "tclosure" => apply(".kind", vec![atom(".closure")]),
            "tslot" => apply(".withSlot", vec![name(text(1))]),
            "texcept" => apply(".butNot", vec![ty(0)?, ty(1)?]),
            // The value that it has at first is said beside it.
            "tdefault" => ty(0)?,
            // An integer from the value of another field on: that field is said beside it, too.
            "tfrom" => ty(0)?,
            "tinterval" => {
                let bound = |t: &Term| literal(t)?.with_context(|| format!("not a bound: {t:?}"));
                apply(".interval", vec![ty(0)?, bound(&parts[1])?, bound(&parts[2])?])
            }
            // An integer below 86400000 is at most 86399999.
            "tbelow" => {
                let number = parts[2].parts().first().map(Term::text).unwrap_or_default();
                let below: i128 = number.parse().with_context(|| format!("not a bound: {:?}", parts[2]))?;
                let Term::Node(kind @ ("math" | "number"), _) = &parts[2] else { bail!("not a bound") };
                let last = Term::Node(kind, vec![Term::word((below - 1).to_string())]);
                self.ty(&Term::node("tinterval", vec![parts[0].clone(), parts[1].clone(), last]))?
            }
            _ => bail!("no type `{head}`"),
        })
    }

    pub fn param(&self, term: &Term) -> Result<Code> {
        let parts = term.parts();
        let mut fields = vec![("name", name(parts[1].text()))];
        if parts[0].text() != "required" {
            fields.push(("mode", atom(format!(".{}", parts[0].text()))));
        }
        if let Some(kind) = parts.get(2)
            && !kind.is("tany")
        {
            fields.push(("type", self.ty(kind)?));
        }
        Ok(Code::Fields(fields))
    }

    /// An early error rule. “The Early Error rules for A : B are applied” are those rules.
    pub fn early(&self, term: &Term) -> Result<Vec<Code>> {
        Ok(vec![match (term, term.parts()) {
            (Term::Node("error", _), [condition]) => apply(".syntaxErrorIf", vec![self.cond(condition)?]),
            (Term::Node("mustcover", _), [node, nt]) => {
                apply(".mustCover", vec![self.expr(node)?, name(nt.text())])
            }
            (Term::Node("rulesof", _), [alternative]) => {
                // They are the same for all alternatives that the text can mean.
                let cases = self.alternatives.cases(&grammar::productions(&[alternative.text()])?)?;
                let case = &cases.first().context("early errors of nothing")?.alternative;
                let rules = self.errors.get(case);
                let rules = rules.with_context(|| format!("no early errors for {case}"))?;
                return Ok(rules.iter().map(|r| self.early(r)).collect::<Result<Vec<_>>>()?.concat());
            }
            (Term::Node("when", _), [condition, rule]) => {
                let condition = self.cond(condition)?;
                let rules = self.early(rule)?.into_iter();
                return Ok(rules.map(|r| apply(".when", vec![condition.clone(), r])).collect());
            }
            (Term::Node(UNTRANSCRIBED, _), []) => atom(".untranscribed"),
            _ => bail!("not an early error: {term:?}"),
        }])
    }

    /// What the algorithm with this name and these steps does.
    pub fn body_of(&self, name: &str, lines: &[Line]) -> Result<Code> {
        name.clone_into(&mut self.within.borrow_mut());
        self.body(lines)
    }

    /// What an algorithm with these steps does.
    pub fn body(&self, lines: &[Line]) -> Result<Code> {
        Ok(match untranscribed(lines) {
            true => atom(".untranscribed"),
            false => apply(".steps", vec![self.lines(lines, &[])?]),
        })
    }

    /// The steps under the place `path`, in a row. An “else” belongs to the “if” before it.
    pub fn lines(&self, lines: &[Line], path: &[usize]) -> Result<Code> {
        self.lines_from(lines, path, 0)
    }

    /// Some steps under the place `path`, with `before` others in front of them.
    fn lines_from(&self, lines: &[Line], path: &[usize], before: usize) -> Result<Code> {
        if let Some((Line { step: Term::Node(BEFORE, _), body, .. }, lines)) = lines.split_last() {
            let first = self.numbered_with(body, &|_| under(path, 0), false)?;
            return match (first, self.lines_from(lines, path, before)?) {
                (Code::List(first), Code::List(more)) => Ok(Code::List([first, more].concat())),
                _ => bail!("steps are a list"),
            };
        }
        if lines.iter().any(|line| line.label.as_ref().is_some_and(|label| goes_to(lines, label))) {
            return self.pieces(lines, path, before);
        }
        self.numbered(lines, &|i| under(path, before + i))
    }

    /// A list with steps that others jump to. It is cut at them, and a loop goes over the pieces: each runs unless the loop starts at a later
    /// one. A jump says which piece is next and starts the loop again, forwards and backwards alike. The end of the list leaves the loop.
    fn pieces(&self, lines: &[Line], path: &[usize], before: usize) -> Result<Code> {
        let is_target = |line: &Line| line.label.as_ref().is_some_and(|label| goes_to(lines, label));
        let starts: Vec<usize> = (0..lines.len()).filter(|&i| i == 0 || is_target(&lines[i])).collect();
        let targets = starts.iter().enumerate().filter(|(_, i)| is_target(&lines[**i]));
        let numbers: Vec<(String, usize)> =
            targets.filter_map(|(n, &i)| Some((lines[i].label.clone()?, n))).collect();
        let pieces: BTreeMap<String, usize> = numbers.iter().cloned().collect();
        ensure!(pieces.len() == numbers.len(), "two steps of a list have one label");
        let of = place_of(path);
        let (next, from) = (format!("the next piece of {of}"), format!("the first piece of {of}"));
        self.scopes.borrow_mut().push(Scope::Labels(next.clone(), pieces));
        let at = |i: usize| path_of(&under(path, before + i + 1));
        let var = |alias: &str| apply(".var", vec![name(alias)]);
        let mut body = vec![
            apply(".let_", vec![at(0)?, name(&from), var(&next)]),
            apply(".set", vec![at(0)?, var(&next), nowhere()]),
        ];
        for (n, &start) in starts.iter().enumerate() {
            let end = starts.get(n + 1).copied().unwrap_or(lines.len());
            let Code::List(steps) =
                self.numbered(&lines[start..end], &|i| under(path, before + start + i))?
            else {
                bail!("steps are a list")
            };
            match starts.len() {
                1 => body.extend(steps),
                _ => {
                    let runs = apply(".compare", vec![atom(".le"), var(&from), number(n)]);
                    body.push(apply(".if_", vec![at(start)?, runs, Code::List(steps), Code::List(vec![])]));
                }
            }
        }
        self.scopes.borrow_mut().pop();
        body.push(apply(".break_", vec![at(lines.len() - 1)?]));
        let mut out = vec![apply(".let_", vec![at(0)?, name(&next), number(0)])];
        out.extend(self.loop_of_ours(body, lines, path, at(0)?)?);
        Ok(Code::List(out))
    }

    /// The loop of the text that a step is in, with its alias.
    fn loop_around(&self) -> Option<(usize, String)> {
        for (at, scope) in self.scopes.borrow().iter().enumerate().rev() {
            match scope {
                Scope::Loop(alias) => return Some((at, alias.clone())),
                Scope::Closure => return None,
                _ => {}
            }
        }
        None
    }

    /// A loop that the text does not have, around some steps of it. “Break” and “continue” in them are about a loop of the text, which ends or
    /// goes on after this one.
    fn loop_of_ours(
        &self,
        steps: Vec<Code>,
        lines: &[Line],
        path: &[usize],
        place: Code,
    ) -> Result<Vec<Code>> {
        let around = self.loop_around().filter(|_| ends_a_loop(lines));
        let mut out = Vec::new();
        if let Some((_, alias)) = &around {
            out.push(apply(".let_", vec![place.clone(), name(alias), nowhere()]));
        }
        out.push(apply(".repeat_", vec![place, Code::List(steps)]));
        if let Some((at, alias)) = &around {
            let is_there = at + 1 == self.scopes.borrow().len();
            for how in ["break", "continue"] {
                let is_so = apply(
                    ".is",
                    vec![
                        apply(".var", vec![name(alias)]),
                        apply(".lit", vec![apply(".enum", vec![name(how)])]),
                    ],
                );
                let step = if is_there { format!(".{how}_") } else { ".break_".to_string() };
                let go_on = Code::List(vec![apply(&step, vec![path_of(path)?])]);
                out.push(apply(".if_", vec![path_of(path)?, is_so, go_on, Code::List(vec![])]));
            }
        }
        out.extend(self.jumps_on(lines, path)?);
        out.extend(self.aborts_on(path)?);
        Ok(out)
    }

    /// The series of steps that a step is in and that a condition ends, the outer ones first.
    fn aborts(&self) -> Vec<(usize, String, Term)> {
        let scopes = self.scopes.borrow();
        let own = scopes.iter().rposition(|scope| matches!(scope, Scope::Closure)).map_or(0, |at| at + 1);
        let series = |(at, scope): (usize, &Scope)| match scope {
            Scope::Abort(alias, condition) => Some((at, alias.clone(), condition.clone())),
            _ => None,
        };
        scopes.iter().enumerate().skip(own).filter_map(series).collect()
    }

    /// “inserting a step before each of them that evaluates _condition_, and if _condition_ evaluates to true, skips the remaining steps”
    fn tests_before(&self, path: &[usize]) -> Result<Vec<Code>> {
        let test = |(at, alias, condition): (usize, String, Term)| {
            let is_aborted = apply(
                ".set",
                vec![
                    path_of(path)?,
                    apply(".var", vec![name(&alias)]),
                    apply(".lit", vec![apply(".bool", vec![atom("true")])]),
                ],
            );
            let skip = Code::List(vec![is_aborted, self.leaves(at, path)?]);
            Ok(apply(".if_", vec![path_of(path)?, self.cond(&condition)?, skip, Code::List(vec![])]))
        };
        self.aborts().into_iter().map(test).collect()
    }

    /// What follows a loop inside of such steps: the test has ended it, and goes on to the end of the series.
    fn aborts_on(&self, path: &[usize]) -> Result<Vec<Code>> {
        let one = |(at, alias, _): (usize, String, Term)| {
            let is_aborted = apply(
                ".is",
                vec![
                    apply(".var", vec![name(&alias)]),
                    apply(".lit", vec![apply(".bool", vec![atom("true")])]),
                ],
            );
            Ok(apply(
                ".if_",
                vec![
                    path_of(path)?,
                    is_aborted,
                    Code::List(vec![self.leaves(at, path)?]),
                    Code::List(vec![]),
                ],
            ))
        };
        self.aborts().into_iter().map(one).collect()
    }

    /// The steps that go on with a labeled one: the number of its piece, and a new start of its loop, for which the loops inside it end first.
    fn jump(&self, label: &str, path: &[usize]) -> Result<Vec<Code>> {
        let (at, next, piece) =
            self.scope_of(label).with_context(|| format!("no step here has the label `{label}`"))?;
        let var = apply(".var", vec![name(&next)]);
        Ok(vec![apply(".set", vec![path_of(path)?, var, number(piece)]), self.leaves(at, path)?])
    }

    /// The scope with a label, its alias, and the number of the label's piece.
    fn scope_of(&self, label: &str) -> Option<(usize, String, usize)> {
        for (at, scope) in self.scopes.borrow().iter().enumerate().rev() {
            match scope {
                Scope::Labels(next, pieces) => {
                    if let Some(piece) = pieces.get(label) {
                        return Some((at, next.clone(), *piece));
                    }
                }
                Scope::Loop(_) | Scope::Abort(..) => {}
                Scope::Closure => return None,
            }
        }
        None
    }

    /// From the innermost scope towards the scope `at`: its loop starts again, or the one inside it ends.
    fn leaves(&self, at: usize, path: &[usize]) -> Result<Code> {
        let scopes = self.scopes.borrow();
        let starts_again = at + 1 == scopes.len() && matches!(scopes[at], Scope::Labels(..));
        Ok(apply(if starts_again { ".continue_" } else { ".break_" }, vec![path_of(path)?]))
    }

    /// What follows a loop whose steps jump out of it: they have ended it, and the jump goes on.
    fn jumps_on(&self, inside: &[Line], path: &[usize]) -> Result<Vec<Code>> {
        let mut labels = BTreeSet::new();
        jumps_out(inside, &mut labels);
        let mut scopes: BTreeMap<usize, String> = BTreeMap::new();
        for label in labels {
            let (at, next, _) =
                self.scope_of(&label).with_context(|| format!("no step here has the label `{label}`"))?;
            scopes.insert(at, next);
        }
        let mut out = Vec::new();
        for (at, next) in scopes {
            let jumped = apply(".not", vec![apply(".is", vec![apply(".var", vec![name(&next)]), nowhere()])]);
            let on = Code::List(vec![self.leaves(at, path)?]);
            out.push(apply(".if_", vec![path_of(path)?, jumped, on, Code::List(vec![])]));
        }
        Ok(out)
    }

    /// Steps, with the place of each by its position among them, from 1, and with the tests that end the series of steps that they are in.
    fn numbered(&self, lines: &[Line], place: &dyn Fn(usize) -> Vec<usize>) -> Result<Code> {
        self.numbered_with(lines, place, true)
    }

    fn numbered_with(
        &self,
        lines: &[Line],
        place: &dyn Fn(usize) -> Vec<usize>,
        are_steps: bool,
    ) -> Result<Code> {
        let lines = in_chains(lines);
        let mut out: Vec<Code> = Vec::new();
        let mut i = 0;
        while i < lines.len() {
            let (at, line) = lines[i];
            ensure!(!is_else(line), "an “else” without “if”");
            let more = lines[i + 1..].iter().take_while(|(_, line)| is_else(line)).count();
            let end = i + 1 + more;
            if are_steps && (i == 0 || lines[i - 1].0 != at) {
                out.extend(self.tests_before(&place(at + 1))?);
            }
            match line.step {
                Term::Node("if" | "ifthen" | "ifgoeson", _) => {
                    out.push(self.branches(&lines[i..end], place)?)
                }
                _ => {
                    ensure!(more == 0, "an “else” after something that is no “if”");
                    out.extend(self.step(&line.step, &line.body, &place(at + 1))?);
                }
            }
            i = end;
        }
        Ok(Code::List(out))
    }

    /// An “if” with the “else”s after it, each with its place in the list.
    fn branches(&self, lines: &[(usize, &Line)], place_of: &dyn Fn(usize) -> Vec<usize>) -> Result<Code> {
        let ((at, first), rest) = lines.split_first().context("a branch")?;
        let place = place_of(at + 1);
        let yes = |then: Option<&Term>| match then {
            Some(then) => Ok(Code::List(self.step(then, &first.body, &under(&place, 0))?)),
            None => self.lines(&first.body, &place),
        };
        let (condition, yes) = match (&first.step, first.step.parts()) {
            (Term::Node("if" | "elseif", _), [condition]) => (condition, yes(None)?),
            (Term::Node("ifthen" | "elseifthen", _), [condition, then]) => (condition, yes(Some(then))?),
            // “If _c_, then _s_ and then:”
            (Term::Node("ifgoeson" | "elseifgoeson", _), [condition, then]) => {
                let first_of_all = self.step(then, &[], &under(&place, 0))?;
                (condition, self.lines_after(first_of_all, &first.body, &place)?)
            }
            (Term::Node("else", _), _) => return yes(None),
            (Term::Node("elsedo", _), [then]) => return yes(Some(then)),
            _ => bail!("not a branch: {:?}", first.step),
        };
        let no = match rest.first().map(|(_, line)| &line.step) {
            None => Code::List(vec![]),
            Some(Term::Node("else" | "elsedo", _)) => {
                ensure!(rest.len() == 1, "something after “else”");
                self.branches(rest, place_of)?
            }
            Some(_) => Code::List(vec![self.branches(rest, place_of)?]),
        };
        Ok(apply(".if_", vec![path_of(&place)?, self.cond(condition)?, yes, no]))
    }

    /// The steps on the same line as a condition.
    fn inline(&self, step: &Term, path: &[usize]) -> Result<Code> {
        Ok(Code::List(self.step(step, &[], &under(path, 0))?))
    }

    /// A step at `path` with the steps under it. A shorthand can be several steps.
    fn step(&self, term: &Term, body: &[Line], path: &[usize]) -> Result<Vec<Code>> {
        if !is_a_loop(term) {
            return self.plain_step(term, body, path);
        }
        self.scopes.borrow_mut().push(Scope::Loop(format!("how step {} ends", place_of(path))));
        let mut out = self.plain_step(term, body, path);
        self.scopes.borrow_mut().pop();
        let inside: Vec<Line> = body.iter().cloned().chain([Line::of(term.clone())]).collect();
        if let Ok(out) = &mut out {
            out.extend(self.jumps_on(&inside, path)?);
            out.extend(self.aborts_on(path)?);
        }
        out
    }

    fn plain_step(&self, term: &Term, body: &[Line], path: &[usize]) -> Result<Vec<Code>> {
        let Term::Node(head, parts) = term else { bail!("not a step: {term:?}") };
        ensure!(
            body.is_empty() || takes_steps(term),
            "step {} has steps under it, and no place for them: {}",
            place_of(path),
            crate::print::step(term)
        );
        let expr = |i: usize| self.closure(&parts[i], body, path);
        let one = |head: &str, mut args: Vec<Code>| {
            args.insert(0, path_of(path)?);
            Ok::<_, anyhow::Error>(vec![apply(head, args)])
        };
        match *head {
            // “the operation associated with _opText_ in the following table”: one test for each row.
            "let" if parts[1].is("lookup") => {
                let (rows, key) = (&parts[1].parts()[0], self.expr(&parts[1].parts()[1])?);
                let mut steps = one(".assert", vec![apply(".or", vec![Code::List(vec![])])])?;
                for row in rows.parts().iter().rev() {
                    let is = apply(".is", vec![key.clone(), self.expr(&row.parts()[0])?]);
                    let value = one(".let_", vec![name(parts[0].text()), self.expr(&row.parts()[1])?])?;
                    steps = one(".if_", vec![is, Code::List(value), Code::List(steps)])?;
                }
                Ok(steps)
            }
            // “a List consisting of each _r_ of _xs_ such that …”: a new List with those appended.
            "let" if parts[1].is("filter") => {
                let [element, all, condition] = parts[1].parts() else {
                    bail!("not a choice: {:?}", parts[1])
                };
                let (list, element) = (name(parts[0].text()), name(element.text()));
                let var = |of: &Code| apply(".var", vec![of.clone()]);
                let add = Code::List(vec![var(&element), var(&list)]);
                let add = Code::List(one(".act", vec![atom(".append"), add])?);
                let test = one(".if_", vec![self.cond(condition)?, add, Code::List(vec![])])?;
                let mut steps = one(".let_", vec![list, apply(".list", vec![Code::List(vec![])])])?;
                steps.extend(one(".forEach", vec![element, self.expr(all)?, Code::List(test)])?);
                Ok(steps)
            }
            "let" => one(".let_", vec![name(parts[0].text()), expr(1)?]),
            "lets" => one(".lets", vec![names(&parts[0]), expr(1)?]),
            "set" => {
                // An internal method and a component of an execution context are set by an action.
                if let (Term::Node("field", target), Term::Node("algorithm", _)) = (&parts[0], &parts[1]) {
                    let field = apply(".lit", vec![apply(".field", vec![name(target[1].text())])]);
                    let args = Code::List(vec![self.expr(&target[0])?, field, expr(1)?]);
                    return one(".act", vec![atom(".setInternalMethod"), args]);
                }
                if let Term::Node("prim", target) = &parts[0]
                    && target[0].text() == "component"
                {
                    let [context, component] = target[1].parts() else { bail!("a component of a context") };
                    let args = Code::List(vec![self.expr(context)?, self.expr(component)?, expr(1)?]);
                    return one(".act", vec![atom(".setComponent"), args]);
                }
                if let Term::Node("index", target) = &parts[0] {
                    let (of, at) = (self.expr(&target[0])?, self.expr(&target[1])?);
                    return match self.defined("set x[i] = v") {
                        Some(operation) => one(
                            ".perform",
                            vec![apply(".call", vec![name(operation), Code::List(vec![of, at, expr(1)?])])],
                        ),
                        // What is set is a place, and not the item that is there.
                        None => one(".set", vec![apply(".index", vec![of, at]), expr(1)?]),
                    };
                }
                if let Term::Node("call", target) = &parts[0] {
                    bail!(
                        "a step sets what `{}` returns, which is no place: write the field or the slot that it stands for",
                        target[0].text()
                    );
                }
                one(".set", vec![expr(0)?, expr(1)?])
            }
            // An answer that the text does not say (`web::answer_at_the_end`).
            "return" if parts.len() == 2 => one(ADDED, vec![expr(0)?]),
            "return" => one(".return_", vec![expr(0)?]),
            "perform" => one(".perform", vec![expr(0)?]),
            "assert" => one(".assert", vec![self.cond(&parts[0])?]),
            "claim" => one(".claim", vec![]),
            "note" => one(".note", vec![]),
            "break" | "continue" => {
                let (at, alias) = match self.loop_around() {
                    Some((at, _)) if at + 1 == self.scopes.borrow().len() => {
                        return one(&format!(".{head}_"), vec![]);
                    }
                    None => return one(&format!(".{head}_"), vec![]),
                    Some(found) => found,
                };
                let how = apply(".lit", vec![apply(".enum", vec![name(head)])]);
                let mut steps = one(".set", vec![apply(".var", vec![name(&alias)]), how])?;
                steps.push(self.leaves(at, path)?);
                Ok(steps)
            }
            // “Run these steps, but abort when _c_:” (Infra §3.7)
            "abortwhen" => {
                let alias = parts.get(1).context("nothing says what the aborted steps are called")?.text();
                self.scopes.borrow_mut().push(Scope::Abort(alias.to_string(), parts[0].clone()));
                let steps = self.lines(body, path);
                self.scopes.borrow_mut().pop();
                let Code::List(mut steps) = steps? else { bail!("steps are a list") };
                steps.extend(one(".break_", vec![])?);
                let mut out = one(
                    ".let_",
                    vec![name(alias), apply(".lit", vec![apply(".bool", vec![atom("false")])])],
                )?;
                out.extend(self.loop_of_ours(steps, body, path, path_of(path)?)?);
                Ok(out)
            }
            "jumpto" => self.jump(parts[0].text(), path),
            "throw" => one(".throw_", vec![name(parts[0].text())]),
            "act" => {
                let args = each(&parts[1], |t| self.closure(t, body, path))?;
                if parts[0].text() == "remove"
                    && let Some(operation) = self.defined("#remove(i, x)")
                {
                    return one(".perform", vec![apply(".call", vec![name(operation), args])]);
                }
                one(".act", vec![atom(format!(".{}", parts[0].text())), args])
            }
            // “Run these steps in parallel, and return _p_:”: those under the line are what the closure of one of them has.
            "steps" => {
                let mut out = Vec::new();
                for step in parts[0].parts() {
                    out.extend(self.step(step, if closures_in(step) > 0 { body } else { &[] }, path)?);
                }
                Ok(out)
            }
            "expand" => {
                let shorthand = parts[0].text();
                let (params, steps) =
                    self.shorthands.get(shorthand).with_context(|| format!("no shorthand `{shorthand}`"))?;
                let args = parts[1].parts();
                ensure!(params.len() == args.len(), "`{shorthand}` takes {} arguments", params.len());
                let with = params.iter().copied().zip(args).collect();
                match self.lines(&replace_lines(steps, &with), path)? {
                    Code::List(out) => Ok(out),
                    _ => bail!("steps are a list"),
                }
            }
            "ifthenelse" => one(
                ".if_",
                vec![self.cond(&parts[0])?, self.inline(&parts[1], path)?, self.inline(&parts[2], path)?],
            ),
            "ifthen" => {
                one(".if_", vec![self.cond(&parts[0])?, self.inline(&parts[1], path)?, Code::List(vec![])])
            }
            "while" => one(".while_", vec![self.cond(&parts[0])?, self.lines(body, path)?]),
            "whiledo" => one(".while_", vec![self.cond(&parts[0])?, self.inline(&parts[1], path)?]),
            "until" => one(".until_", vec![self.cond(&parts[0])?, self.lines(body, path)?]),
            "repeat" => one(".repeat_", vec![self.lines(body, path)?]),
            // “Keep running the following. If after a run …, go to the next step. Otherwise, …”
            "repeatwith" => {
                let Code::List(mut steps) = self.lines(body, path)? else { bail!("steps are a list") };
                steps.extend(self.step(&parts[0], &[], &under(path, 0))?);
                one(".repeat_", vec![Code::List(steps)])
            }
            // “For each byte _byte_ in _input_:” (URL §1.3), where a step asks for “the next two bytes”, or skips them: a list of its own, and the
            // place in it of what comes after the item.
            "foreachat" => {
                let first = under(path, 0);
                let line = |head: &str, mut args: Vec<Code>| {
                    args.insert(0, path_of(&first)?);
                    Ok::<_, anyhow::Error>(apply(head, args))
                };
                let var = |x: &Code| apply(".var", vec![x.clone()]);
                let math =
                    |n: usize| apply(".lit", vec![apply(".math", vec![atom(n.to_string()), atom("1")])]);
                let (item, place) = (name(parts[0].text()), name(parts[2].text()));
                let all = name(&format!("all of {}", parts[0].text()));
                let mut steps = one(".let_", vec![all.clone(), self.expr(&parts[1])?])?;
                steps.extend(one(".let_", vec![place.clone(), math(0)])?);
                let length = apply(".prim", vec![atom(".listLength"), Code::List(vec![var(&all)])]);
                let more = apply(".compare", vec![atom(".lt"), var(&place), length]);
                let next = apply(".prim", vec![atom(".add"), Code::List(vec![var(&place), math(1)])]);
                let go_on = vec![
                    line(".let_", vec![item, apply(".index", vec![var(&all), var(&place)])])?,
                    line(".set", vec![var(&place), next])?,
                ];
                steps.extend(one(".while_", vec![more, self.lines_after(go_on, body, path)?])?);
                Ok(steps)
            }
            // “Perform the following substeps in an implementation-defined order”: in the order they
            // have in the text, which is one of them.
            "anyorder" => match self.lines(body, path)? {
                Code::List(out) => Ok(out),
                _ => bail!("steps are a list"),
            },
            // The steps under a step that says nothing else, or only what comes first.
            "parts" | "goeson" => {
                let mut out = match parts.first() {
                    Some(first) => match self.inline(first, path)? {
                        Code::List(first) => first,
                        _ => bail!("steps are a list"),
                    },
                    None => vec![],
                };
                match self.lines(body, path)? {
                    Code::List(under) => out.extend(under),
                    _ => bail!("steps are a list"),
                }
                Ok(out)
            }
            // The steps after a line that runs them in parallel: they have the numbers of their place in the text.
            FOLLOWING => {
                let (place, first) = crate::before::place_of(parts).context("the place of some steps")?;
                match self.lines_from(body, &place, first - 1)? {
                    Code::List(out) => Ok(out),
                    _ => bail!("steps are a list"),
                }
            }
            // “Return: at this point _completion_ will be set …” (Web IDL §3.11), with the steps from there on.
            "landing" => match self.lines(body, path)? {
                Code::List(out) => Ok(out),
                _ => bail!("steps are a list"),
            },
            // The sentences of one step.
            SEVERAL => match self.numbered_with(body, &|_| path.to_vec(), false)? {
                Code::List(out) => Ok(out),
                _ => bail!("steps are a list"),
            },
            "foreach" => {
                one(".forEach", vec![name(parts[0].text()), self.expr(&parts[1])?, self.lines(body, path)?])
            }
            // “the value that _x_ corresponds to in” a table with steps for each type: a test for each.
            "bytype" => {
                let mut tests = Vec::new();
                for (i, case) in body.iter().enumerate() {
                    let Term::Node("case", kind) = &case.step else { bail!("not a case: {:?}", case.step) };
                    let test = match kind[0].text() {
                        "Undefined" => ("is", Term::node("undefined", vec![])),
                        "Null" => ("is", Term::node("null", vec![])),
                        name => ("isa", Term::node("tname", vec![Term::word(name)])),
                    };
                    let test = self.cond(&Term::node(test.0, vec![parts[0].clone(), test.1]))?;
                    let place = under(path, i + 1);
                    let steps = self.lines(&case.body, &place)?;
                    tests.push(apply(".if_", vec![path_of(&place)?, test, steps, Code::List(vec![])]));
                }
                Ok(tests)
            }
            // “For each _x_ of _xs_, set …”, on one line.
            "foreachdo" => {
                let steps = self.step(&parts[2], body, &under(path, 0))?;
                one(".forEach", vec![name(parts[0].text()), self.expr(&parts[1])?, Code::List(steps)])
            }
            // “For each _x_ of _xs_, whose …:” passes over the others.
            "foreachif" => {
                let others = apply(".not", vec![self.cond(&parts[2])?]);
                let go_on = Code::List(one(".continue_", vec![])?);
                let test = one(".if_", vec![others, go_on, Code::List(vec![])])?;
                let body = self.lines_after(test, body, path)?;
                one(".forEach", vec![name(parts[0].text()), self.expr(&parts[1])?, body])
            }
            // “For each _key_ → _value_ of _map_:” (Web IDL §3.7.7.1.1) goes over the pairs.
            "foreachpair" => {
                let (key, value) = (name(parts[0].text()), name(parts[1].text()));
                let pair = apply(".var", vec![key.clone()]);
                let all = Code::List(vec![self.expr(&parts[2])?]);
                let pairs = match self.defined("for each (k, v) in x") {
                    Some(operation) => apply(".call", vec![name(operation), all]),
                    None => apply(".prim", vec![atom(".entries"), all]),
                };
                let both = one(".lets", vec![Code::List(vec![key.clone(), value]), pair])?;
                one(".forEach", vec![key, pairs, self.lines_after(both, body, path)?])
            }
            // “For each (_a_, _b_, _c_) of _xs_,” (WebAssembly's JS API) goes over tuples, which are Lists.
            "foreachtuple" => {
                let first = name(parts[0].parts()[0].text());
                let all = one(".lets", vec![names(&parts[0]), apply(".var", vec![first.clone()])])?;
                one(".forEach", vec![first, self.expr(&parts[1])?, self.lines_after(all, body, path)?])
            }
            // “Let _x_ be …. If this throws an exception, set _completion_ to the completion value representing
            // the thrown exception and jump to the step labeled return.”
            "letorjump" => {
                let var = apply(".var", vec![name(parts[0].text())]);
                let mut steps = one(".let_", vec![name(parts[0].text()), expr(1)?])?;
                let thrown = apply(".completion", vec![atom(".throw_"), atom(".any")]);
                let completion = apply(".var", vec![name(parts[2].text())]);
                let mut leave = one(".set", vec![completion, var.clone()])?;
                leave.extend(self.jump(parts[3].text(), path)?);
                let test = apply(".isA", vec![var.clone(), thrown]);
                steps.extend(one(".if_", vec![test, Code::List(leave), Code::List(vec![])])?);
                let value = apply(".field", vec![var.clone(), name("Value")]);
                steps.extend(one(".set", vec![var, value])?);
                Ok(steps)
            }
            // “Try running the following steps: … And then, if an exception _e_ was thrown:” (Web IDL §3.7.6)
            "catch" => {
                let result = apply(".var", vec![name(parts[1].text())]);
                let thrown = apply(".completion", vec![atom(".throw_"), atom(".any")]);
                let returned = apply(".not", vec![apply(".isA", vec![result.clone(), thrown])]);
                let value = apply(".returnIfAbrupt", vec![result.clone()]);
                let leave = Code::List(one(".return_", vec![value])?);
                let mut steps = one(".if_", vec![returned, leave, Code::List(vec![])])?;
                let value = apply(".field", vec![result, name("Value")]);
                steps.extend(one(".let_", vec![name(parts[0].text()), value])?);
                match self.lines_after(steps, body, path)? {
                    Code::List(steps) => Ok(steps),
                    _ => bail!("steps are a list"),
                }
            }
            // “… If this throws an exception _e_:” (Streams §9.1.1): _e_ is what was returned, then what it holds.
            "ifthrows" => {
                let e = name(parts[1].text());
                let var = apply(".var", vec![e.clone()]);
                let thrown = apply(".completion", vec![atom(".throw_"), atom(".any")]);
                let value = apply(".field", vec![var.clone(), name("Value")]);
                let take = one(".set", vec![var.clone(), value])?;
                let mut steps = one(".let_", vec![e, expr(0)?])?;
                let test = apply(".isA", vec![var, thrown]);
                let yes = self.lines_after(take, body, path)?;
                steps.extend(one(".if_", vec![test, yes, Code::List(vec![])])?);
                Ok(steps)
            }
            _ => bail!("no step `{head}`"),
        }
    }

    /// Some steps and the ones under a line after them.
    fn lines_after(&self, mut first: Vec<Code>, body: &[Line], path: &[usize]) -> Result<Code> {
        match self.lines(body, path)? {
            Code::List(more) => first.extend(more),
            _ => bail!("steps are a list"),
        }
        Ok(Code::List(first))
    }

    /// An expression of a step. The steps of a closure are the ones under the step.
    fn closure(&self, term: &Term, body: &[Line], path: &[usize]) -> Result<Code> {
        let within = |t: &Term| self.closure(t, body, path);
        let (head, parts) = match term {
            Term::Node(head @ ("closure" | "jobclosure"), parts) => (head, parts),
            // A closure given to an operation: “… add the following steps to it:”
            Term::Node("call", parts) => {
                let mut args = each(&parts[1], within)?;
                // “Try running the following steps” asks how they ended, so they give a Completion Record also in an algorithm that gives none.
                if [RUN_STEPS, RUN_STEPS_IF].contains(&parts[0].text())
                    && let Code::List(args) = &mut args
                {
                    for arg in args {
                        if let Code::Apply(head, parts) = arg
                            && head == ".closure"
                        {
                            parts[0] = boolean(true);
                        }
                    }
                }
                return Ok(apply(".call", vec![name(parts[0].text()), args]));
            }
            // And one given to an algorithm that is a value: “shutdown with an action of …” (Streams, ReadableStreamPipeTo).
            Term::Node("apply", parts) => {
                return Ok(apply(".apply", vec![within(&parts[0])?, each(&parts[1], within)?]));
            }
            Term::Node("try", parts) => return Ok(apply(".returnIfAbrupt", vec![within(&parts[0])?])),
            Term::Node("bang", parts) => return Ok(apply(".mustBeNormal", vec![within(&parts[0])?])),
            Term::Node("inline", parts) => {
                let mut steps = Vec::new();
                self.scopes.borrow_mut().push(Scope::Closure);
                for step in parts[0].parts() {
                    steps.extend(self.step(step, &[], &under(path, 0))?);
                }
                self.scopes.borrow_mut().pop();
                if !parts[0].parts().last().is_some_and(|step| step.is("return")) {
                    let unused = apply(".lit", vec![apply(".enum", vec![name("unused")])]);
                    steps.push(apply(".return_", vec![path_of(&under(path, 0))?, unused]));
                }
                let params = each(&parts[2], |p| self.param(p))?;
                return Ok(apply(
                    ".closure",
                    vec![boolean(false), params, names(&parts[1]), Code::List(steps)],
                ));
            }
            _ => return self.expr(term),
        };
        ensure!(!body.is_empty(), "the closure of step {} has no steps", place_of(path));
        let params = each(&parts[0], |p| self.param(p))?;
        self.scopes.borrow_mut().push(Scope::Closure);
        let steps = self.lines(body, path);
        self.scopes.borrow_mut().pop();
        Ok(apply(".closure", vec![boolean(*head == "jobclosure"), params, names(&parts[1]), steps?]))
    }
}

/// The operation that runs some steps and gives the completion of them (`spec-data/webidl/`).
pub const RUN_STEPS: &str = "RunSteps";

/// The one that does so where a condition holds (`spec-data/dom/`): “If _synchronousCustomElements_ is true, then run this step while catching any exceptions”.
const RUN_STEPS_IF: &str = "RunStepsIf";

/// The step for an answer that a text does not say, with a remark in front of it for whoever reads the Lean.
const ADDED: &str = "/- not in the text -/ .return_";

/// Whether a `?` in a term can return from the algorithm that it is in.
fn can_throw(term: &Term) -> bool {
    term.is("try") || term.parts().iter().any(can_throw)
}

/// How many closures whose steps are under the line a step makes.
fn closures_in(term: &Term) -> usize {
    usize::from(matches!(term, Term::Node("closure" | "jobclosure", _)))
        + term.parts().iter().map(closures_in).sum::<usize>()
}

/// Whether a step says what the steps under it are for. With two closures nobody knows whose they are.
fn takes_steps(term: &Term) -> bool {
    const HEADS: &[&str] = &[
        "abortwhen",
        "while",
        "until",
        "repeat",
        "repeatwith",
        "foreach",
        "foreachat",
        "foreachif",
        "foreachpair",
        "foreachtuple",
        "ifthrows",
        "catch",
        "bytype",
        "anyorder",
        "parts",
        "goeson",
        "landing",
        FOLLOWING,
        SEVERAL,
    ];
    let is_one = matches!(term, Term::Node(head, _) if HEADS.contains(head));
    closures_in(term) + usize::from(is_one) == 1
}

/// Whether a step is a loop of the text.
fn is_a_loop(term: &Term) -> bool {
    const LOOPS: &[&str] = &[
        "while",
        "whiledo",
        "until",
        "repeat",
        "repeatwith",
        "foreach",
        "foreachat",
        "foreachdo",
        "foreachif",
        "foreachpair",
        "foreachtuple",
    ];
    matches!(term, Term::Node(head, _) if LOOPS.contains(head))
}

/// Whether some steps have a “break” or a “continue” for a loop around them.
fn ends_a_loop(lines: &[Line]) -> bool {
    fn step(term: &Term) -> bool {
        match term {
            Term::Node("break" | "continue", _) => true,
            Term::Node("inline", _) => false,
            _ => !is_a_loop(term) && term.parts().iter().any(step),
        }
    }
    lines.iter().any(|line| {
        step(&line.step)
            || !is_a_loop(&line.step) && !crate::aliases::has_closure(&line.step) && ends_a_loop(&line.body)
    })
}

/// A place as people write it: 3.1.2.
fn place_of(path: &[usize]) -> String {
    path.iter().map(usize::to_string).collect::<Vec<_>>().join(".")
}

/// The labels that some steps jump to, or those under them, and that none of these lists has.
fn jumps_out(lines: &[Line], out: &mut BTreeSet<String>) {
    fn step(term: &Term, out: &mut BTreeSet<String>) {
        match term {
            Term::Node("jumpto", parts) => drop(out.insert(parts[0].text().to_string())),
            Term::Node("letorjump", parts) => drop(out.insert(parts[3].text().to_string())),
            // Nothing jumps out of a closure.
            Term::Node("inline", _) => {}
            _ => term.parts().iter().for_each(|part| step(part, out)),
        }
    }
    let mut found = BTreeSet::new();
    for line in lines {
        step(&line.step, &mut found);
        if !crate::aliases::has_closure(&line.step) {
            jumps_out(&line.body, &mut found);
        }
    }
    let has = |label: &String| lines.iter().any(|line| line.label.as_ref() == Some(label));
    out.extend(found.into_iter().filter(|label| !has(label)));
}

/// Whether one of some steps, or one under them, jumps to a label of theirs.
fn goes_to(lines: &[Line], label: &str) -> bool {
    let without: Vec<Line> = lines.iter().map(|line| Line { label: None, ..line.clone() }).collect();
    let mut out = BTreeSet::new();
    jumps_out(&without, &mut out);
    out.contains(label)
}

/// The number of a piece.
fn number(n: usize) -> Code {
    apply(".lit", vec![apply(".math", vec![atom(n.to_string()), atom("1")])])
}

/// That an operation returns *true*.
fn holds(operation: &str, args: Code) -> Code {
    apply(
        ".is",
        vec![
            apply(".call", vec![name(operation), args]),
            apply(".lit", vec![apply(".bool", vec![atom("true")])]),
        ],
    )
}

/// What the alias for the next piece has when nothing has jumped.
fn nowhere() -> Code {
    apply(".lit", vec![apply(".enum", vec![name("nowhere")])])
}

/// The place of step `at` under a place.
fn under(path: &[usize], at: usize) -> Vec<usize> {
    path.iter().copied().chain([at]).collect()
}
