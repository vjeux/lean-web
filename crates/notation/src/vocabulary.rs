//! What the definitions of the web standards mean to the steps that link to them (spec 020 FR1).
//!
//! The web standards link each use of a term to its definition. So a step can be read by its links: “⟦Insert⟧ _node_ into
//! _parent_ before _child_” calls what the target of “Insert” defines, and the definition says itself what it takes and which words
//! stand between: “To ⟦insert⟧ a _node_ into a _parent_ before a _child_”. This module reads the definitions of all pages, by the
//! way their own sentence introduces them:
//!
//! | The sentence | What a link to it means |
//! |---|---|
//! | “To ⟦x⟧ a _y_ with a _z_:”, “The ⟦x⟧ steps, given _y_, are:” | the operation `X(y, z)` |
//! | “An _a_ has an associated ⟦x⟧ (a type)”, an item of a struct | the field `[[x]]` |
//! | “An _a_’s ⟦x⟧ is its …” | the operation `X(a)`, whose steps are that sentence |
//! | “An _a_ is ⟦x⟧ if …” | the condition `IsX(a) is true` |
//! | “The ⟦x⟧ is "…".”, “The ⟦x task source⟧” | the value |
//! | `interface ⟦X⟧` | the interface |
//!
//! Where a transcription has an entry for a definition, the entry gives the name and the parameters.

use std::collections::{BTreeMap, BTreeSet};

use notation::idl::{self, Idl, Said};
use notation::prose::{Kind, Mark, Text, Token};
use notation::whatwg::{DEFINES, Definition};

use crate::file::{Header, Item, Kind as HeaderKind};
use crate::term::Term;

/// A definition as links name it: `dom#concept-node-append`, or the address where the text is none that is pinned. The texts' own links
/// have these names already (`library.rs`), without that of the text itself.
pub fn target(standard: &str, link: &str) -> String {
    let link = link.strip_prefix(DEFINES).map_or_else(|| link.to_string(), |id| format!("#{id}"));
    if link.starts_with('#') { format!("{standard}{link}") } else { link }
}

/// The namespace of an element, by the text that defines it, as the names of operations have it: `HTML`, `SVG`, `MathML`. None for a text of which
/// nobody has said yet which elements it defines: a sentence about one of these is not read, and `gen --check` names it.
pub fn element_kind(target: &str) -> Option<&'static str> {
    match target.split('#').next().unwrap_or_default() {
        "mathml-core" => Some("MathML"),
        "svg11" | "svg2" | "svg-paths" | "svg-animations" | "svg-strokes" | "svg-markers"
        | "filter-effects" | "filter-effects-2" | "css-masking" => Some("SVG"),
        "html"
        | "html51"
        | "html-ruby-extensions"
        | "fenced-frame"
        | "geolocation-element"
        | "install-element"
        | "mediacapture-extensions" => Some("HTML"),
        _ => None,
    }
}

/// What a link to a definition means.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Meaning {
    Operation(Operation),
    /// `IsX(a) is true`; the first parameter is what stands in front of “is”.
    Condition(Operation),
    /// What something has: `x.[[field]]`.
    Member(String),
    /// What an ordered map has for a string: `x["name"]`. A dictionary of Web IDL is such a map (Infra §5.2, Web IDL §2.7).
    Entry(String),
    /// What an algorithm that something has gives: `x.[[field]].()`. An environment settings object says what it has that way.
    Called(String),
    Value(Term),
    Interface(String),
    /// A struct, which is a Record here: “a new ⟦task⟧”.
    Thing(String),
    /// An element by its local name: “a ⟦`template`⟧ element”.
    Element(String),
    /// A content attribute: “_x_'s ⟦`href`⟧ attribute”.
    Attribute(String),
    /// Another kind of thing, which something is by a definition in words: “is a ⟦network error⟧” asks `IsANetworkError(x)`.
    Kind(String),
}

/// An operation, and how its definition says what it takes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operation {
    pub name: String,
    pub params: Vec<Param>,
    /// Words between the name and the first parameter: “To ⟦create⟧ a `Request` object, given _request_” (Fetch §5.4).
    pub fixed: Vec<Kind>,
    pub throws: bool,
    /// Where the parameters of the transcription are among those of the definition, when they are in another order.
    pub order: Vec<Option<usize>>,
    /// Whether the entry in the transcription takes other things than the definition says, so that only phrases written for it can call it.
    pub by_hand: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub alias: String,
    /// The word in front of it: “into”, “with”, or nothing.
    pub connective: String,
    /// What the definition says that it is: “a boolean”.
    pub words: Vec<Kind>,
    pub optional: bool,
}

/// Words that say what an argument is for.
pub const CONNECTIVES: &[&str] = &[
    "given", "with", "on", "of", "for", "from", "to", "in", "into", "at", "as", "using", "by", "before",
    "after", "against", "within", "between", "under", "over", "about", "until", "via", "passing",
];

/// The general operations of the Infra Standard, and of the texts that every web standard uses, for which the notation has words of its
/// own: its phrasebook says them. Their definitions give no operation.
const PRIMITIVE: &[&str] = &[
    "infra#assert",
    "infra#list-append",
    "infra#list-extend",
    "infra#list-prepend",
    "infra#list-replace",
    "infra#list-insert",
    "infra#list-remove",
    "infra#list-empty",
    "infra#list-contain",
    "infra#list-size",
    "infra#list-is-empty",
    "infra#list-iterate",
    "infra#list-clone",
    "infra#set-append",
    "infra#set-extend",
    "infra#set-prepend",
    "infra#set-replace",
    "infra#map-get",
    "infra#map-set",
    "infra#map-remove",
    "infra#map-clear",
    "infra#map-exists",
    "infra#map-size",
    "infra#map-is-empty",
    "infra#map-iterate",
    "infra#map-clone",
    "infra#iteration-continue",
    "infra#iteration-break",
    "infra#string-length",
    "infra#string-is",
    "infra#byte-sequence-length",
    "infra#string-concatenate",
    "infra#boolean",
    "infra#nulls",
    "infra#struct-item",
    "infra#struct-name",
    "infra#algorithm",
    "html#concept-relevant-realm",
    "html#concept-relevant-global",
    "html#relevant-settings-object",
    "html#global-object",
    "html#concept-relevant-everything",
    "infra#list",
    "infra#ordered-map",
    "infra#ordered-set",
    "infra#struct",
    "infra#tuple",
    "infra#string",
    "infra#byte-sequence",
    "infra#byte",
    "infra#stack",
    "infra#queue",
    "infra#code-point",
    "infra#code-unit",
    "infra#javascript-string",
    "infra#scalar-value-string",
    "infra#ascii-string",
    "infra#isomorphic-string",
    "infra#number",
    "infra#null",
    "infra#pair",
    "infra#list-index",
    "infra#list-item",
    "infra#string-concatenate",
    "infra#map-entry",
    "infra#map-key",
    "infra#map-value",
    "webidl#dfn-throw",
    "webidl#this",
    "webidl#dfn-convert-ecmascript-to-idl-value",
    "webidl#dfn-convert-idl-to-javascript-value",
    "webidl#new",
    "webidl#dfn-convert-ecmascript-value",
    "html#fetching",
    "html#in-parallel",
    "html#immediately",
];

/// Whether some words can be what a member is called.
fn is_a_name(words: &str) -> bool {
    !words.is_empty() && !words.contains(['{', '}', '[', ']', '(', ')', ';', '"'])
}

/// The value of a constant as IDL writes it: `1`, `0x10`, `-1`.
fn number_of(text: &str) -> Option<i64> {
    match text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        Some(digits) => i64::from_str_radix(digits, 16).ok(),
        None => text.parse().ok(),
    }
}

/// What all the definitions mean.
#[derive(Default)]
pub struct Vocabulary {
    meanings: BTreeMap<String, Meaning>,
    /// The definitions that a transcription has an entry for, whose names stay as they are.
    entries: BTreeSet<String>,
    /// The names of the members that the definitions give.
    members: BTreeSet<String>,
    /// The words of each definition, and those of its sentence.
    words: BTreeMap<String, Vec<Token>>,
    around: BTreeMap<String, BTreeSet<String>>,
    /// What a definition says that the algorithms are given which others define for it: “The algorithm is passed _node_ and _oldDocument_” (DOM
    /// §4.5).
    passed: BTreeMap<String, Vec<String>>,
    /// What each definition says that it belongs to, in small letters: a stream is a body's.
    owners: BTreeMap<String, Vec<String>>,
    /// The dictionaries of IDL.
    dictionaries: BTreeSet<String>,
    /// The dictionary that each member of one belongs to, by the definition of the member.
    members_of_dictionaries: BTreeMap<String, String>,
    /// For a field that one thing can have in place of another, the operation that gives the one that has it: a filtered response's body is that of its
    /// internal response (Fetch §2.2.6). `concept-response-body: field body through TheResponseThatHas`.
    through: BTreeMap<String, String>,
    /// The other names of IDL whose values are no platform objects: callback functions, enumerations, and types with another name.
    values: BTreeSet<String>,
    /// What a value is of a type of IDL that is no interface, by its name: `GPUSize32` is an integer, and an enumeration a String.
    held: BTreeMap<String, Term>,
    /// For each interface of IDL, what its objects are: that one, those it inherits from, and the mixins of them all.
    kinds: BTreeMap<String, Vec<String>>,
    /// The names of all interfaces, mixins and callback interfaces, each with the one that it names.
    interfaces: BTreeMap<String, String>,
}

/// What a value of a type of IDL is in the steps, as the notation writes it (`spec-data/webidl/`, at the top of its phrasebook): an integer type has integers, an
/// enumeration Strings, a dictionary is an ordered map and a callback a Record. None for a name that nothing declares.
fn held_by(idl: &Idl, kind: &idl::Kind, depth: usize) -> Option<String> {
    let inner = |ty: &idl::Type| held_by(idl, &ty.kind, depth + 1);
    let single =
        |ty: &idl::Type| inner(ty).map(|text| if text.contains('|') { format!("({text})") } else { text });
    // A typedef that is itself would never come to an end.
    if depth > 20 {
        return None;
    }
    Some(match kind {
        idl::Kind::Named(name) => match idl.typedefs.get(name) {
            Some(ty) => inner(ty)?,
            None if idl.enumerations.contains_key(name) => "String".to_string(),
            None if idl.dictionaries.contains_key(name) => "ordered map".to_string(),
            None if idl.callbacks.contains_key(name) => "Record".to_string(),
            None => {
                let interface = idl.names_of_interfaces().find(|(own, _)| own == name)?.1;
                format!("Object with slot [[{interface}]]")
            }
        },
        idl::Kind::Plain(name) => match name.as_str() {
            "any" => "anything",
            "undefined" => "undefined",
            "boolean" => "Boolean",
            "object" => "Object",
            "symbol" => "Symbol",
            "bigint" => "BigInt",
            _ => "String",
        }
        .to_string(),
        idl::Kind::Integer(..) => "integer".to_string(),
        idl::Kind::Float(..) => "Number".to_string(),
        idl::Kind::Nullable(ty) => format!("null | {}", inner(ty)?),
        idl::Kind::Union(types) => types.iter().map(inner).collect::<Option<Vec<_>>>()?.join(" | "),
        idl::Kind::Of(name, types) => match name.as_str() {
            "sequence" | "FrozenArray" | "ObservableArray" => format!("List of {}", single(types.first()?)?),
            "record" => "ordered map".to_string(),
            _ => "Object".to_string(),
        },
    })
}

/// A name of words: `create an element` is `CreateAnElement`.
pub fn name_of(words: &str) -> String {
    let mut out = String::new();
    for word in words.split(|c: char| !c.is_ascii_alphanumeric() && c != '\'').filter(|w| !w.is_empty()) {
        let word = word.replace('\'', "");
        let mut chars = word.chars();
        out.extend(chars.next().map(|first| first.to_ascii_uppercase()).into_iter().chain(chars));
    }
    out
}

fn is_plain(token: &Token, word: &str) -> bool {
    matches!(&token.kind, Kind::Plain(text) if text == word)
}

fn plain(token: &Token) -> &str {
    match &token.kind {
        Kind::Plain(text) => text,
        Kind::Marked(..) => "",
    }
}

/// What an introduction says after the name of an operation: the words up to the parameters, and those.
pub fn parameters(tokens: &[Token]) -> (Vec<Kind>, Vec<Param>) {
    let mut fixed = Vec::new();
    let mut params: Vec<Param> = Vec::new();
    let mut segment: Vec<&Token> = Vec::new();
    let mut optional = false;
    let mut i = 0;
    while i < tokens.len() {
        let token = &tokens[i];
        let word = plain(token);
        // What the parameters end with.
        let ends = matches!(word, ":" | "." | ";")
            || matches!(
                word,
                "perform"
                    | "run"
                    | "runs"
                    | "performs"
                    | "returns"
                    | "is"
                    | "are"
                    | "must"
                    | "execute"
                    | "do"
                    | "return"
            ) && (i == 0
                || is_plain(&tokens[i - 1], ",")
                || matches!(word, "is" | "are" | "must" | "runs" | "performs" | "returns"));
        if ends {
            break;
        }
        if word == "(" {
            // What is said about the parameter before it.
            let mut depth = 0;
            let start = i;
            while i < tokens.len() {
                match plain(&tokens[i]) {
                    "(" => depth += 1,
                    ")" => depth -= 1,
                    _ => {}
                }
                i += 1;
                if depth == 0 {
                    break;
                }
            }
            let inside = &tokens[start..i];
            // “The adopting steps (with _node_ and _oldDocument_ as parameters) for `template` elements” (HTML §4.12.3)
            if inside.iter().any(|t| matches!(plain(t), "parameters" | "parameter" | "arguments")) {
                for token in inside {
                    if let Kind::Marked(Mark::Alias, alias) = &token.kind
                        && !params.iter().any(|p| p.alias == *alias)
                    {
                        params.push(Param {
                            alias: alias.clone(),
                            connective: "given".to_string(),
                            words: vec![],
                            optional: false,
                        });
                    }
                }
                continue;
            }
            if let Some(last) = params.last_mut()
                && inside.iter().any(|t| matches!(plain(t), "default" | "optional"))
            {
                last.optional = true;
            }
            continue;
        }
        if let Kind::Marked(Mark::Alias, alias) = &token.kind {
            if params.iter().any(|p| p.alias == *alias) {
                break;
            }
            let words: Vec<&Token> =
                segment.drain(..).skip_while(|t| matches!(plain(t), "," | "and")).collect();
            optional |= words.iter().any(|t| matches!(plain(t), "optional" | "optionally"));
            let given = words.iter().rposition(|t| plain(t) == "given").or_else(|| {
                words
                    .windows(2)
                    .position(|two| plain(two[0]) == "relative" && plain(two[1]) == "to")
                    .map(|at| at + 1)
            });
            let first = words.first().filter(|t| CONNECTIVES.contains(&plain(t))).map(|_| 0);
            let after_a_comma = words
                .windows(2)
                .rposition(|two| plain(two[0]) == "," && CONNECTIVES.contains(&plain(two[1])))
                .map(|at| at + 1);
            let place = given.or(first).or(after_a_comma);
            let (before, connective, what) = match place {
                Some(at) => {
                    // “given a string _url_, relative to a `Document` …” (HTML §2.4.2)
                    let end = if at > 0 && plain(words[at - 1]) == "relative" { at - 1 } else { at };
                    (&words[..end], plain(words[at]).to_string(), &words[at + 1..])
                }
                None => (&words[..0], String::new(), &words[..]),
            };
            let kinds = |words: &[&Token]| -> Vec<Kind> { words.iter().map(|t| t.kind.clone()).collect() };
            if params.is_empty() {
                fixed = kinds(before);
                while fixed.last() == Some(&Kind::Plain(",".to_string())) {
                    fixed.pop();
                }
            }
            params.push(Param { alias: alias.clone(), connective, words: kinds(what), optional });
            i += 1;
            continue;
        }
        if word == "default" {
            // “with default false” after the parameter.
            if let Some(last) = params.last_mut() {
                last.optional = true;
            }
            segment.clear();
            i += 1;
            // The value.
            while i < tokens.len() && !matches!(plain(&tokens[i]), "," | ":" | "and" | ".") {
                i += 1;
            }
            continue;
        }
        segment.push(token);
        i += 1;
    }
    (fixed, params)
}

/// The aliases in some tokens, in order.
fn aliases(tokens: &[Token]) -> Vec<String> {
    let mut out = Vec::new();
    for token in tokens {
        if let Kind::Marked(Mark::Alias, alias) = &token.kind
            && !out.contains(alias)
        {
            out.push(alias.clone());
        }
    }
    out
}

/// The words of tokens, without marks.
fn words(tokens: &[Token]) -> String {
    let text = |t: &Token| match &t.kind {
        Kind::Plain(text) | Kind::Marked(_, text) => text.clone(),
    };
    tokens.iter().map(text).collect::<Vec<_>>().join(" ")
}

/// How a definition's sentence is divided: what is in front of its words, the words, and what is behind them.
pub struct Parts {
    pub before: Vec<Token>,
    pub words: Vec<Token>,
    pub after: Vec<Token>,
}

pub fn parts(definition: &Definition) -> Option<Parts> {
    let tokens = definition.text.tokens();
    let mine = format!("{DEFINES}{}", definition.id);
    // The definition in a heading has the heading's id: “4.8.3 The ⟦`img`⟧ element” (HTML §4.8.3).
    let at = [mine.as_str(), DEFINES]
        .iter()
        .find_map(|mine| tokens.iter().position(|t| t.link.as_ref().is_some_and(|l| l.target == *mine)))?;
    let len = tokens[at].link.as_ref().map_or(1, |l| l.len);
    let (before, rest) = tokens.split_at(at);
    let (words, after) = rest.split_at(len.min(rest.len()));
    // Only the sentence that it is in.
    let start = before.iter().rposition(|t| plain(t) == ".").map_or(0, |i| i + 1);
    Some(Parts { before: before[start..].to_vec(), words: words.to_vec(), after: after.to_vec() })
}

/// The name that a definition gives to an operation: its words, with those after them when it is only a verb.
fn operation_name(parts: &Parts, fixed: &[Kind], params: &[Param]) -> String {
    let own = words(&parts.words);
    let text = |kinds: &[Kind]| -> String {
        let text = |k: &Kind| match k {
            Kind::Plain(text) | Kind::Marked(_, text) => text.clone(),
        };
        kinds.iter().map(text).collect::<Vec<_>>().join(" ")
    };
    let is_short = own.split_whitespace().count() < 2;
    match (is_short, fixed.is_empty(), params.first()) {
        (true, false, _) => name_of(&format!("{own} {}", text(fixed))),
        (true, true, Some(first)) if !first.words.is_empty() && first.connective.is_empty() => {
            name_of(&format!("{own} {}", text(&first.words)))
        }
        _ => name_of(&own),
    }
}

/// An operation whose definition has its parameters as ECMA-262 writes them: “⟦CreateReadableStream(_startAlgorithm_[, _highWaterMark_])⟧ performs
/// the following steps:”. What is between brackets is optional.
fn with_parentheses(words: &[Token]) -> Option<Operation> {
    let [name, open, inside @ .., close] = words else { return None };
    let is_name = plain(name).starts_with(|c: char| c.is_ascii_uppercase())
        && plain(name).chars().all(|c| c.is_ascii_alphanumeric());
    if !is_name || !is_plain(open, "(") || open.space || !is_plain(close, ")") {
        return None;
    }
    let mut params: Vec<Param> = Vec::new();
    let mut optional = false;
    for token in inside {
        match &token.kind {
            Kind::Marked(Mark::Alias, alias) => {
                params.push(Param {
                    alias: alias.clone(),
                    connective: String::new(),
                    words: vec![],
                    optional,
                });
            }
            _ if is_plain(token, "[") => optional = true,
            _ if is_plain(token, ",") || is_plain(token, "]") => {}
            _ => return None,
        }
    }
    Some(Operation {
        name: plain(name).to_string(),
        params,
        fixed: vec![],
        throws: false,
        order: vec![],
        by_hand: false,
    })
}

/// What a definition means, by its sentence.
fn meaning(definition: &Definition) -> Option<Meaning> {
    let parts = parts(definition)?;
    if let Some(operation) = with_parentheses(&parts.words) {
        return Some(Meaning::Operation(operation));
    }
    let own = words(&parts.words);
    let before: Vec<&str> = parts.before.iter().map(plain).collect();
    let after: Vec<&str> = parts.after.iter().map(plain).collect();
    let last = before.last().copied().unwrap_or("");
    let operation = |fixed: Vec<Kind>, params: Vec<Param>| {
        let name = operation_name(&parts, &fixed, &params);
        Operation { name, params, fixed, throws: false, order: vec![], by_hand: false }
    };
    match definition.kind.as_str() {
        // A block of IDL can be one piece of code, with the definition somewhere in it.
        "interface" | "'interface'" | "callback" | "dictionary" | "'dictionary'" => {
            return Some(Meaning::Interface(words(&definition.words.tokens())));
        }
        "element" => return Some(Meaning::Element(own)),
        "element-attr" => return Some(Meaning::Attribute(own)),
        "enum-value" | "attr-value" | "event" => {
            let own = own.trim_matches(['*', '"']);
            return Some(Meaning::Value(Term::node("string", vec![Term::word(own)])));
        }
        "enum" | "'enum'" | "http-header" | "grammar" | "selector" | "cddl-type" | "cddl-key"
        | "cddl-value" | "argument" | "extended-attribute" => return None,
        // A member of a dictionary has the name that a page gives it.
        // “`_options_.exclusionFilters`”: what stands behind the dot is its name.
        "dict-member" | "'dict-member'"
            if let Some(name) = own
                .rsplit('.')
                .next()
                .map(str::trim)
                .filter(|name| is_a_name(name) && !name.contains(' ')) =>
        {
            return Some(Meaning::Entry(name.to_string()));
        }
        _ => {}
    }
    // The name of a field starts small, as steps write it: “fetch options”, “CSP list”. It is words and `-` in the notation.
    let field = || {
        let plain: String = parts.words.iter().enumerate().fold(String::new(), |mut out, (i, token)| {
            let text = match &token.kind {
                Kind::Plain(text) | Kind::Marked(_, text) => text.as_str(),
            };
            if i > 0 && token.space {
                out.push(' ');
            }
            out.extend(text.chars().map(|c| if c.is_ascii_alphanumeric() || c == '-' { c } else { ' ' }));
            out
        });
        let own = plain.split_whitespace().collect::<Vec<_>>().join(" ");
        let mut chars = own.chars();
        let first = chars.next();
        let second = chars.next();
        match (first, second) {
            (Some(first), Some(second)) if second.is_lowercase() || second == ' ' => {
                first.to_lowercase().chain(std::iter::once(second)).chain(chars).collect()
            }
            _ => own,
        }
    };
    // “To ⟦x⟧”, “To get the ⟦x⟧ of”, “When asked to ⟦x⟧”.
    let to = before.iter().rposition(|w| matches!(*w, "To" | "to")).filter(|at| before.len() - at <= 5);
    if let Some(at) = to
        && (before[at] == "To"
            || before[..at].ends_with(&["asked"])
            || before[..at].ends_with(&["steps"])
            || before[..at].ends_with(&["order"]))
        && !before[at + 1..]
            .iter()
            .any(|w| matches!(*w, "steps" | "a" | "an") && last == *w && definition.steps == 0)
    {
        let (fixed, params) = parameters(&parts.after);
        return Some(Meaning::Operation(operation(fixed, params)));
    }
    // “Data state” is `data state` in a sentence, and “RCDATA state” stays.
    let small = |words: &str| {
        let mut chars = words.chars();
        let (first, second) = (chars.next(), chars.next());
        let is_word = second.is_none_or(|c| c.is_lowercase() || c == ' ');
        first
            .map(|c| if is_word { c.to_ascii_lowercase() } else { c })
            .into_iter()
            .chain(second)
            .chain(chars)
            .collect::<String>()
    };
    // “`Element` nodes are simply known as ⟦elements⟧.” (DOM §4.9): another word for the interface.
    if let Some(at) = definition.text.find(" simply known as ")
        && definition.text[..at].ends_with(" are")
        && let Some(name) =
            definition.text.strip_prefix('`').and_then(|rest| rest.split_once('`')).map(|(name, _)| name)
        && name.starts_with(|c: char| c.is_ascii_uppercase())
        && last == "as"
    {
        return Some(Meaning::Interface(name.to_string()));
    }
    // “`FILTER_ACCEPT` (1);”: a constant.
    if let [open, number, close, ..] = parts.after.as_slice()
        && is_plain(open, "(")
        && is_plain(close, ")")
        && definition.is_code
        && let Ok(value) = plain(number).parse::<i64>()
    {
        return Some(Meaning::Value(Term::node("math", vec![Term::word(value.to_string())])));
    }
    // HTML §13.2.2: the code of a parse error.
    if let Some(code) = definition.id.strip_prefix("parse-error-") {
        return Some(Meaning::Value(Term::node("enum", vec![Term::word(code)])));
    }
    // `*"⟦unsafe-none⟧"*`: a String that the text gives a meaning to is that String, also as an item of a list that says what each is for.
    let is_mark = |at: Option<&Token>| {
        at.is_some_and(|t| is_plain(t, "\"") || is_plain(t, "*\"") || is_plain(t, "\"*"))
    };
    // The names of exceptions in Web IDL's table stand like that, too, and “an ⟦`AbortError`⟧” is an exception.
    if !own.trim_matches(['*', '"', '`']).ends_with("Error") {
        if let [Token { kind: Kind::Marked(Mark::Str, own), .. }] = parts.words.as_slice() {
            return Some(Meaning::Value(Term::node("string", vec![Term::word(own.clone())])));
        }
        if definition.is_code && is_mark(parts.before.last()) && is_mark(parts.after.first()) {
            return Some(Meaning::Value(Term::node("string", vec![Term::word(own)])));
        }
    }
    // “⟦Data state⟧” over the section that says what happens in it.
    if definition.is_title && own.ends_with(" state") {
        return Some(Meaning::Value(Term::node("enum", vec![Term::word(small(&own))])));
    }
    if definition.is_value && !definition.is_code {
        return Some(Meaning::Value(Term::node("enum", vec![Term::word(own)])));
    }
    // `[[track list]]`, or `[[`: a slot has the marks of its own.
    let member = own.trim_start_matches("[[").trim_end_matches("]]").trim();
    if definition.is_code
        && matches!(definition.kind.as_str(), "attribute" | "'attribute'")
        && definition.steps == 0
        && is_a_name(member)
    {
        return Some(Meaning::Member(member.to_string()));
    }
    if definition.is_code {
        // In IDL, “interface ⟦Node⟧ : EventTarget {”.
        let is_named = matches!(
            last,
            "interface" | "mixin" | "dictionary" | "namespace" | "callback" | "typedef" | "enum"
        );
        // An attribute or a method: what its steps do is an algorithm of the interface.
        return is_named.then_some(Meaning::Interface(own));
    }
    // “A URL ⟦includes credentials⟧ if”, “A string ⟦starts with⟧ a string _b_ if”: the words have the verb.
    let verb = own.split_whitespace().next().unwrap_or("");
    let is_verb = matches!(
        verb,
        "has"
            | "have"
            | "includes"
            | "include"
            | "contains"
            | "contain"
            | "cannot"
            | "can"
            | "starts"
            | "start"
            | "ends"
            | "end"
            | "matches"
            | "match"
            | "needs"
            | "does"
            | "represents"
            | "blocks"
            | "allows"
            | "intersects"
            | "overlaps"
            | "is"
            | "are"
            | "supports"
            | "differs"
    );
    if is_verb && after.iter().take(14).any(|w| matches!(*w, "if" | "when")) {
        let mut names = aliases(&parts.before);
        if names.is_empty() {
            names.push("subject".to_string());
        }
        let others = aliases(&parts.after);
        let asks = after.first().is_some_and(|w| CONNECTIVES.contains(w) || matches!(*w, "a" | "an" | "the"));
        names.extend(others.into_iter().take(1).filter(|_| asks));
        let params = names
            .into_iter()
            .map(|alias| Param { alias, connective: String::new(), words: vec![], optional: false })
            .collect();
        return Some(Meaning::Condition(Operation {
            name: name_of(&own),
            params,
            fixed: vec![],
            throws: false,
            order: vec![],
            by_hand: false,
        }));
    }
    // “A transaction has a ⟦state⟧, which is one of the following:” (Indexed Database §2.7.1)
    let is_field = before.iter().any(|w| matches!(*w, "has" | "have"))
        && matches!(last, "a" | "an" | "associated" | "the");
    let runs = parts.after.iter().any(|t| matches!(plain(t), "steps" | "algorithm" | "algorithms"));
    if definition.steps > 0 && is_field && !runs {
        return Some(Meaning::Member(field()));
    }
    // “A ⟦read request⟧ is a struct containing three algorithms …. It has the following items:” (Streams §4.4.2): the list has its items.
    if matches!(last, "A" | "An")
        && before.len() == 1
        && matches!(after.as_slice(), ["is", "a", "struct", ..])
    {
        let plain = own.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { ' ' }).collect::<String>();
        return Some(Meaning::Thing(plain.split_whitespace().collect::<Vec<_>>().join(" ")));
    }
    if definition.steps > 0 {
        // “An origin _A_ is ⟦same origin⟧ with an origin _B_ if these steps return true:”
        let is_condition = matches!(last, "is" | "are" | "be" | "a" | "an")
            && before.iter().any(|w| matches!(*w, "is" | "are" | "be"));
        let mut names = aliases(&parts.before);
        // “The namespace object for a given namespace _namespace_ and realm _realm_ is ⟦created⟧ as follows:” (Web IDL §3.13.1)
        if own == "created" && matches!(last, "is" | "are") {
            let about: Vec<Token> =
                parts.before.iter().take_while(|t| !matches!(plain(t), "for" | "of")).cloned().collect();
            let what = about
                .iter()
                .map(plain)
                .filter(|w| !matches!(*w, "The" | "the" | ""))
                .collect::<Vec<_>>()
                .join(" ");
            let params = names
                .into_iter()
                .map(|alias| Param { alias, connective: String::new(), words: vec![], optional: false })
                .collect();
            let name = format!(
                "Create{}{}",
                if what.starts_with(['a', 'e', 'i', 'o']) { "An" } else { "A" },
                name_of(&what)
            );
            return Some(Meaning::Operation(Operation {
                name,
                params,
                fixed: vec![],
                throws: false,
                order: vec![],
                by_hand: false,
            }));
        }
        let (fixed, params) = parameters(&parts.after);
        if is_condition {
            names.extend(
                params.iter().map(|p| p.alias.clone()).filter(|a| !names.contains(a)).collect::<Vec<_>>(),
            );
            let name = format!("Is{}", name_of(&own));
            let params = names
                .into_iter()
                .map(|alias| Param { alias, connective: String::new(), words: vec![], optional: false })
                .collect();
            return Some(Meaning::Condition(Operation {
                name,
                params,
                fixed: vec![],
                throws: false,
                order: vec![],
                by_hand: false,
            }));
        }
        return Some(Meaning::Operation(operation(fixed, params)));
    }
    // “The ⟦HTML namespace⟧ is "http://www.w3.org/1999/xhtml".”, “The ⟦DOM manipulation task source⟧”
    if own.ends_with("task source") {
        return Some(Meaning::Value(Term::node("enum", vec![Term::word(own)])));
    }
    if let [is, value, ..] = parts.after.as_slice()
        && is_plain(is, "is")
        && let Kind::Marked(Mark::Str, text) = &value.kind
        && parts.after.get(2).is_none_or(|t| plain(t) == ".")
        && matches!(last, "The" | "the" | "")
    {
        return Some(Meaning::Value(Term::node("string", vec![Term::word(text.clone())])));
    }
    // “An _a_ is ⟦x⟧ if”, “is said to be ⟦x⟧ when”.
    // “An object _A_ is called a ⟦descendant⟧ of an object _B_, if” (DOM §1.1)
    let is_there = |w: &&str| matches!(*w, "is" | "are" | "be" | "called");
    if (matches!(last, "is" | "are" | "be")
        || matches!(last, "a" | "an") && before.iter().rev().nth(1).is_some_and(is_there))
        && after.iter().take(12).any(|w| matches!(*w, "if" | "when" | "whose"))
    {
        let mut names = aliases(&parts.before);
        names.extend(
            aliases(&parts.after)
                .into_iter()
                .take(1)
                .filter(|_| after.first().is_some_and(|w| CONNECTIVES.contains(w))),
        );
        if names.is_empty() {
            let noun = parts.before.iter().skip(1).take_while(|t| !matches!(plain(t), "is" | "are" | "be"));
            let noun: Vec<Token> = noun.cloned().collect();
            let alias = name_of(&words(&noun));
            let mut chars = alias.chars();
            names.push(chars.next().map(|c| c.to_ascii_lowercase()).into_iter().chain(chars).collect());
        }
        let params = names
            .into_iter()
            .map(|alias| Param { alias, connective: String::new(), words: vec![], optional: false })
            .collect();
        let name = format!("Is{}", name_of(&own));
        return Some(Meaning::Condition(Operation {
            name,
            params,
            fixed: vec![],
            throws: false,
            order: vec![],
            by_hand: false,
        }));
    }
    // An item of a struct, or “An _a_ has an associated ⟦x⟧”.
    let has = before.iter().any(|w| matches!(*w, "has" | "have" | "having"));
    if definition.is_item || has {
        return Some(Meaning::Member(field()));
    }
    // “An _a_'s ⟦x⟧ is …”: what is there, or what the sentence computes.
    if last == "'s" || last == "'" {
        let is_kept = after.iter().any(|w| matches!(*w, "initially" | "Initially"))
            || matches!(after.as_slice(), ["is", "a" | "an" | "either" | "null" | "one", ..]);
        if is_kept {
            return Some(Meaning::Member(field()));
        }
        let alias = aliases(&parts.before).into_iter().next().unwrap_or_else(|| "x".to_string());
        let param = Param { alias, connective: String::new(), words: vec![], optional: false };
        return Some(Meaning::Operation(Operation {
            name: name_of(&own),
            params: vec![param],
            fixed: vec![],
            throws: false,
            order: vec![],
            by_hand: false,
        }));
    }
    match (last, after.first().copied().unwrap_or("")) {
        ("A" | "An" | "a" | "an", "is" | "has" | "consists" | "") => {
            let says = |words: &[&str]| after.windows(words.len()).any(|here| here == words);
            let is_struct = says(&["is", "a", "struct"])
                || says(&["struct", "with"])
                || says(&["struct", "consisting"])
                || says(&["consists", "of"])
                || says(&["with", "the", "following"])
                || says(&["has", "the", "following"]);
            let plain =
                own.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { ' ' }).collect::<String>();
            let plain = plain.split_whitespace().collect::<Vec<_>>().join(" ");
            Some(if is_struct { Meaning::Thing(plain) } else { Meaning::Kind(plain) })
        }
        ("The" | "the", "of" | "for" | "given") => {
            let (fixed, params) = parameters(&parts.after);
            Some(Meaning::Operation(operation(fixed, params)))
        }
        _ => None,
    }
}

/// What a definition of a standard says of itself.
pub struct OfItself {
    key: String,
    words: Option<Vec<Token>>,
    around: BTreeSet<String>,
    owners: Vec<String>,
    passed: Option<Vec<String>>,
    meaning: Option<Meaning>,
}

impl OfItself {
    pub fn read(standard: &str, definition: &Definition) -> OfItself {
        let key = format!("{standard}#{}", definition.id);
        let mut read = OfItself {
            key,
            words: None,
            around: BTreeSet::new(),
            owners: vec![],
            passed: None,
            meaning: None,
        };
        if PRIMITIVE.contains(&read.key.as_str()) {
            return read;
        }
        if let Some(parts) = parts(definition) {
            // “⟦mode⟧” of a text track is a “text track mode” too.
            let mut words = parts.words;
            words.extend(notation::prose::tokens(&definition.of.replace(',', " ")));
            read.words = Some(words);
            read.around = definition.text.tokens().iter().map(|token| stem(&token.kind)).collect();
            read.owners = definition
                .of
                .split(',')
                .map(|of| of.trim().to_lowercase())
                .filter(|of| !of.is_empty())
                .collect();
            if let Some((_, after)) = definition.text.split_once("algorithm is passed ") {
                let sentence = after.split(". ").next().unwrap_or(after);
                let outside: String = sentence
                    .split('(')
                    .enumerate()
                    .map(
                        |(i, part)| {
                            if i == 0 { part } else { part.split_once(')').map_or("", |(_, rest)| rest) }
                        },
                    )
                    .collect();
                read.passed = Some(outside.split('_').skip(1).step_by(2).map(str::to_string).collect());
            }
        }
        read.meaning = meaning(definition);
        read
    }
}

impl Vocabulary {
    /// Read the definitions of a standard.
    #[cfg(test)]
    pub fn add(&mut self, standard: &str, definitions: &[Definition]) {
        self.add_read(definitions.iter().map(|definition| OfItself::read(standard, definition)));
    }

    /// Say what an id means, and with which words it is defined.
    #[cfg(test)]
    pub fn give(&mut self, key: &str, words: &str, meaning: Meaning) {
        self.words.insert(key.to_string(), notation::prose::tokens(words));
        self.meanings.insert(key.to_string(), meaning);
    }

    /// Take definitions that were read (`OfItself::read`), which can be done beside each other: of two with one id the first counts.
    pub fn add_read(&mut self, definitions: impl IntoIterator<Item = OfItself>) {
        for OfItself { key, words, around, owners, passed, meaning } in definitions {
            if PRIMITIVE.contains(&key.as_str()) {
                continue;
            }
            if let Some(words) = words {
                self.words.entry(key.clone()).or_insert(words);
                self.around.entry(key.clone()).or_insert(around);
            }
            if !owners.is_empty() {
                self.owners.entry(key.clone()).or_insert(owners);
            }
            if let Some(passed) = passed {
                self.passed.entry(key.clone()).or_insert(passed);
            }
            if let Some(meaning) = meaning {
                self.meanings.entry(key).or_insert(meaning);
            }
        }
    }

    /// What the blocks of IDL say about the names that they declare.
    pub fn declared(&mut self, idl: &Idl) {
        for (key, said) in &idl.said {
            if PRIMITIVE.contains(&key.as_str()) {
                continue;
            }
            let meaning = match said {
                Said::Interface(name) | Said::Dictionary(name) => Meaning::Interface(name.clone()),
                Said::Field(name) => Meaning::Member(name.clone()),
                Said::Entry(name) => Meaning::Entry(name.clone()),
                Said::Value(value) => Meaning::Value(Term::node("string", vec![Term::word(value.clone())])),
                Said::Constant(idl::Value::Number(number)) => match number_of(number) {
                    Some(number) => Meaning::Value(Term::node("math", vec![Term::word(number.to_string())])),
                    None => continue,
                },
                Said::Constant(_) => continue,
            };
            let name = match said {
                Said::Interface(name)
                | Said::Dictionary(name)
                | Said::Field(name)
                | Said::Entry(name)
                | Said::Value(name) => Some(name),
                Said::Constant(_) => None,
            };
            if let Some(name) = name.filter(|_| !self.words.contains_key(key)) {
                self.words.insert(key.clone(), notation::prose::tokens(&format!("`{name}`")));
            }
            // A value is one by its declaration, whatever the sentence about it says.
            match meaning {
                Meaning::Value(_) => drop(self.meanings.insert(key.clone(), meaning)),
                _ => drop(self.meanings.entry(key.clone()).or_insert(meaning)),
            }
        }
        self.dictionaries.extend(idl.dictionaries.keys().cloned());
        for (name, dictionary) in &idl.dictionaries {
            let links = dictionary.members.iter().map(|member| &member.link).filter(|link| !link.is_empty());
            links.for_each(|link| {
                self.members_of_dictionaries.entry(link.clone()).or_insert_with(|| name.clone());
            });
        }
        self.values
            .extend(idl.callbacks.keys().chain(idl.enumerations.keys()).chain(idl.typedefs.keys()).cloned());
        let named = idl.typedefs.keys().chain(idl.enumerations.keys()).chain(idl.dictionaries.keys());
        for name in named.chain(idl.callbacks.keys()) {
            let kind = idl::Kind::Named(name.clone());
            if let Some(ty) = held_by(idl, &kind, 0).and_then(|text| crate::parse::ty(&text).ok()) {
                self.held.entry(name.clone()).or_insert(ty);
            }
        }
        let names = idl.names_of_interfaces().map(|(name, of)| (name.to_string(), of.to_string()));
        self.interfaces.extend(names);
        for interface in idl.interfaces() {
            let mut kinds = vec![interface.name.clone()];
            let mut at = Some(interface);
            while let Some(one) = at {
                kinds.extend(idl.mixins_of(&one.name).map(str::to_string));
                at = one
                    .parent
                    .as_ref()
                    .and_then(|parent| idl.interfaces().find(|i| i.name == *parent))
                    .filter(|i| !kinds.contains(&i.name));
                kinds.extend(at.map(|i| i.name.clone()));
            }
            self.kinds.insert(interface.name.clone(), kinds);
        }
    }

    /// The interface that a name names, or the mixin or the callback interface: `DOMPoint` for itself and for `SVGPoint`.
    pub fn interface_named(&self, name: &str) -> Option<&str> {
        self.interfaces.get(name).map(String::as_str)
    }

    /// Whether an object of an interface is one of another one too: the interface itself, those that it inherits from, and their mixins.
    pub fn is_kind_of(&self, interface: &str, other: &str) -> bool {
        interface == other
            || self.kinds.get(interface).is_some_and(|kinds| kinds.iter().any(|kind| kind == other))
    }

    /// Whether the values of a type of IDL are no platform objects, by its name: `double`, `DOMString`, a dictionary, a callback function.
    pub fn is_a_value_type(&self, name: &str) -> bool {
        const PLAIN: &[&str] = &[
            "any",
            "undefined",
            "boolean",
            "byte",
            "octet",
            "short",
            "unsigned short",
            "long",
            "unsigned long",
            "long long",
            "unsigned long long",
            "float",
            "unrestricted float",
            "double",
            "unrestricted double",
            "bigint",
            "DOMString",
            "USVString",
            "ByteString",
            "object",
            "symbol",
            "ArrayBuffer",
            "SharedArrayBuffer",
            "DataView",
            "Int8Array",
            "Int16Array",
            "Int32Array",
            "Uint8Array",
            "Uint16Array",
            "Uint32Array",
            "Uint8ClampedArray",
            "BigInt64Array",
            "BigUint64Array",
            "Float16Array",
            "Float32Array",
            "Float64Array",
        ];
        PLAIN.contains(&name)
            || name.starts_with("sequence<")
            || name.starts_with("record<")
            || self.dictionaries.contains(name)
            || self.values.contains(name)
    }

    /// What a value is of a type of IDL that is no interface, by its name.
    pub fn held_by(&self, name: &str) -> Option<&Term> {
        self.held.get(name)
    }

    /// Whether a name in IDL is a dictionary's, which is an ordered map and no object.
    pub fn is_a_dictionary(&self, name: &str) -> bool {
        self.dictionaries.contains(name)
    }

    /// The dictionary that has a member with this definition.
    pub fn dictionary_with(&self, member: &str) -> Option<&str> {
        self.members_of_dictionaries.get(member).map(String::as_str)
    }

    /// What the transcription of a standard says about a definition: the name of its operation, and what that takes.
    pub fn transcribed(&mut self, standard: &str, id: &str, item: &Item) {
        let Item::Algorithm(header, _) = item else { return };
        if header.kind != HeaderKind::Operation || header.name.contains(['.', ' ']) || id.contains(['#', '+'])
        {
            return;
        }
        let key = format!("{standard}#{id}");
        // The first entry about a definition says what it is called, and others are for what else its sentences say.
        if self.entries.contains(&key) {
            return;
        }
        let known = self.meanings.get(&key);
        // A step that has an entry of its own, and an initial value, say nothing about the definition.
        if known.is_some_and(|known| {
            matches!(
                known,
                Meaning::Member(_)
                    | Meaning::Entry(_)
                    | Meaning::Thing(_)
                    | Meaning::Interface(_)
                    | Meaning::Value(_)
                    | Meaning::Element(_)
                    | Meaning::Attribute(_)
            )
        }) {
            return;
        }
        let own = |header: &Header, known: &[Param]| -> Vec<Param> {
            let one = |(i, param): (usize, &Term)| {
                let alias = param.parts()[1].text().to_string();
                let is_optional = matches!(param.parts().len(), 4) || header_is_optional(param);
                let known = known.get(i);
                Param {
                    alias,
                    connective: known.map_or_else(String::new, |k| k.connective.clone()),
                    words: known.map_or_else(Vec::new, |k| k.words.clone()),
                    optional: is_optional || known.is_some_and(|k| k.optional),
                }
            };
            header.params.iter().enumerate().map(one).collect()
        };
        let throws = header.returns.as_ref().is_some_and(can_throw);
        // The words of the notation stay the words: “_list_ is empty”, whatever the entry about them is called.
        let is_condition = !matches!(key.as_str(), "infra#list-contain" | "infra#list-is-empty")
            && (header.name.starts_with("Is") || header.name.starts_with("Has"));
        let meaning = match known {
            Some(Meaning::Operation(op)) => {
                // The same names, maybe in another order, and what only the transcription has is optional.
                let alias = |param: &Term| param.parts()[1].text().to_string();
                let place = |param: &Term| op.params.iter().position(|known| known.alias == alias(param));
                let order: Vec<Option<usize>> = header.params.iter().map(place).collect();
                let has_all = (0..op.params.len()).all(|i| order.contains(&Some(i)));
                let optional = |param: &Term| param.parts().len() == 4 || header_is_optional(param);
                let others_optional =
                    header.params.iter().zip(&order).all(|(param, at)| at.is_some() || optional(param));
                let is_same = order.iter().enumerate().all(|(i, at)| *at == Some(i));
                match has_all && others_optional && !is_same {
                    true => Meaning::Operation(Operation {
                        name: header.name.clone(),
                        throws,
                        order,
                        ..op.clone()
                    }),
                    false => Meaning::Operation(Operation {
                        name: header.name.clone(),
                        params: own(header, &op.params),
                        fixed: op.fixed.clone(),
                        throws,
                        order: vec![],
                        by_hand: op.params.len() != header.params.len(),
                    }),
                }
            }
            Some(Meaning::Condition(_)) | None | Some(Meaning::Kind(_))
                if is_condition || matches!(known, Some(Meaning::Condition(_))) =>
            {
                Meaning::Condition(Operation {
                    name: header.name.clone(),
                    params: own(header, &[]),
                    fixed: vec![],
                    throws,
                    order: vec![],
                    by_hand: false,
                })
            }
            _ => Meaning::Operation(Operation {
                name: header.name.clone(),
                params: own(header, &[]),
                fixed: vec![],
                throws,
                order: vec![],
                by_hand: true,
            }),
        };
        self.entries.insert(key.clone());
        self.meanings.insert(key, meaning);
    }

    /// The definitions with an entry, and whether what it is for throws.
    pub fn settled(&self) -> BTreeMap<String, bool> {
        let throws = |key: &String| match self.meanings.get(key) {
            Some(Meaning::Operation(op) | Meaning::Condition(op)) => op.throws,
            _ => false,
        };
        self.entries.iter().map(|key| (key.clone(), throws(key))).collect()
    }

    /// What a phrasebook says about definitions (`[definitions]`).
    pub fn said(&mut self, standard: &str, definitions: &[(String, String)]) -> anyhow::Result<()> {
        use anyhow::Context;
        for (id, what) in definitions {
            let key = format!("{standard}#{id}");
            let (kind, rest) = what.split_once(' ').unwrap_or((what, ""));
            let operation = |throws: bool| -> anyhow::Result<Operation> {
                let header = crate::file::header(&format!("operation {rest}"))
                    .with_context(|| format!("{id}: {what}"))?;
                let one = |param: &Term| Param {
                    alias: param.parts()[1].text().to_string(),
                    connective: String::new(),
                    words: vec![],
                    optional: header_is_optional(param),
                };
                let params = header.params.iter().map(one).collect();
                Ok(Operation {
                    name: header.name,
                    params,
                    fixed: vec![],
                    throws,
                    order: vec![],
                    by_hand: false,
                })
            };
            let meaning = match kind {
                "field" => {
                    let (name, through) = match rest.split_once(" through ") {
                        Some((name, operation)) => (name, Some(operation)),
                        None => (rest, None),
                    };
                    match through {
                        Some(operation) => drop(self.through.insert(key.clone(), operation.to_string())),
                        None => drop(self.through.remove(&key)),
                    }
                    Meaning::Member(name.to_string())
                }
                "entry" => Meaning::Entry(rest.to_string()),
                "called" => Meaning::Called(rest.to_string()),
                "value" => Meaning::Value(crate::parse::expr(rest).with_context(|| format!("{id}: {what}"))?),
                "operation" => Meaning::Operation(operation(rest.contains("throw"))?),
                "condition" => Meaning::Condition(operation(false)?),
                "thing" => Meaning::Thing(rest.to_string()),
                "kind" => Meaning::Kind(rest.to_string()),
                "interface" => Meaning::Interface(rest.to_string()),
                // A list whose items say what there is: the modes that an object can be in.
                "no" if rest == "steps" => continue,
                "nothing" => {
                    self.meanings.remove(&key);
                    continue;
                }
                _ => anyhow::bail!("`{id}: {what}` says nothing about a definition"),
            };
            self.entries.insert(key.clone());
            self.meanings.insert(key, meaning);
        }
        Ok(())
    }

    /// The algorithms that only the title of their section names: “the result of executing § 5.4 ⟦Strip URL for use in reports⟧ on _url_”.
    pub fn titled(&mut self, standard: &str, lists: &[notation::whatwg::Listed]) {
        for listed in lists {
            let key = format!("{standard}#{}", listed.id);
            if listed.id != listed.heading
                || listed.id.contains(['/', ':', '+'])
                || self.meanings.contains_key(&key)
                || PRIMITIVE.contains(&key.as_str())
            {
                continue;
            }
            // “§ 5.4 Strip URL for use in reports” (CSP §4.1.4) is what an algorithm does, and “§ 4.2.2.1 Slots” is what a section is about.
            let title = listed.title.trim_end_matches(" algorithm").trim_end_matches('?');
            if !title.contains(' ')
                || title.starts_with("Interface ")
                || listed.algorithm.intro.starts_with("Use these")
            {
                continue;
            }
            let (_, params) = parameters(&listed.algorithm.intro.tokens());
            let operation = Operation {
                name: name_of(title),
                params,
                fixed: vec![],
                throws: false,
                order: vec![],
                by_hand: false,
            };
            self.meanings.insert(key, Meaning::Operation(operation));
        }
    }

    /// Say that these operations can throw.
    pub fn throwing(&mut self, targets: &BTreeSet<String>) {
        for target in targets {
            if let Some(Meaning::Operation(op) | Meaning::Condition(op)) = self.meanings.get_mut(target) {
                op.throws = true;
            }
        }
    }

    pub fn meaning(&self, target: &str) -> Option<&Meaning> {
        self.meanings.get(target)
    }

    /// The definition whose words say that it is this operation: the first one, where several do.
    pub fn defining(&self, operation: &str) -> Option<&str> {
        let is_it = |meaning: &Meaning| match meaning {
            Meaning::Operation(op) | Meaning::Condition(op) => op.name == operation,
            _ => false,
        };
        self.meanings.iter().find(|(_, meaning)| is_it(meaning)).map(|(target, _)| target.as_str())
    }

    /// The one that has the field that a definition is about, of something that is said to have it: itself, or what `[definitions]` names for it.
    pub fn that_has(&self, target: &str, of: Term) -> Term {
        match (self.through.get(target), self.meanings.get(target)) {
            (Some(operation), Some(Meaning::Member(field))) => {
                let field = Term::node("string", vec![Term::word(field)]);
                Term::node("call", vec![Term::word(operation), Term::List(vec![of, field])])
            }
            _ => of,
        }
    }

    /// The fields that some definition says something has.
    pub fn fields(&self) -> impl Iterator<Item = &str> {
        self.meanings.values().filter_map(|meaning| match meaning {
            Meaning::Member(name) | Meaning::Called(name) => Some(name.as_str()),
            _ => None,
        })
    }

    /// Whether a transcription has an entry about a definition.
    pub fn has_entry(&self, target: &str) -> bool {
        self.entries.contains(target)
    }

    pub fn len(&self) -> usize {
        self.meanings.len()
    }

    /// Say which kinds are structs: those that some step makes a new one of.
    pub fn made(&mut self, targets: &BTreeSet<String>) {
        for target in targets {
            if let Some(Meaning::Kind(name)) = self.meanings.get(target) {
                let name = name.clone();
                self.meanings.insert(target.clone(), Meaning::Thing(name));
            }
        }
    }

    /// The words of a link that the definition it leads to does not have: “has a `p` element in button scope” (HTML §13.2.6.4.7) leads to “have a
    /// particular element in button scope” (HTML §13.2.4.2), and its `p` is something that the definition is given. A reading must not lose it.
    pub fn extra(&self, target: &str, link: &[Token]) -> Vec<String> {
        let Some(own) = self.words.get(target) else { return vec![] };
        let own: Vec<String> = own.iter().map(|token| stem(&token.kind)).collect();
        let small = |token: &Token| {
            let text = bare(&token.kind);
            SMALL.contains(&text.as_str()) || !text.contains(|c: char| c.is_alphanumeric())
        };
        // “serialized” and “serialization”, “filtering” and “filter”: words of one family start the same way.
        let family = |a: &str, b: &str| {
            let (short, long) = if a.len() <= b.len() { (a, b) } else { (b, a) };
            short.len() > 2 && long.starts_with(short) && long.len() <= short.len() + 4
                || short.len() > 4
                    && short.is_char_boundary(5)
                    && long.is_char_boundary(5)
                    && short[..5] == long[..5]
        };
        let around = self.around.get(target);
        let has = |token: &Token| {
            let mine = stem(&token.kind);
            // What stands in a mark is an argument, unless the definition's own words have it.
            let near = matches!(token.kind, Kind::Plain(_))
                && !DENIES.contains(&mine.as_str())
                && around.is_some_and(|words| words.contains(&mine));
            near || own.iter().any(|word| *word == mine || family(word, &mine))
        };
        link.iter().filter(|token| !small(token) && !has(token)).map(Token::text).collect()
    }

    /// Whether the words of a link say no more than those of the definition it leads to.
    pub fn covers(&self, target: &str, link: &[Token]) -> bool {
        self.extra(target, link).is_empty()
    }

    /// Whether the words of a link deny what the definition that it leads to says: “does not contain”, “cannot have its URL rewritten”.
    pub fn denies(&self, target: &str, link: &[Token]) -> bool {
        let has = |tokens: &[Token]| {
            tokens
                .iter()
                .any(|token| DENIES.contains(&bare(&token.kind).split('-').next().unwrap_or_default()))
        };
        has(link) && !self.words.get(target).is_some_and(|own| has(own))
    }

    /// What a definition belongs to: the names in its `data-dfn-for`.
    pub fn owners(&self, target: &str) -> Option<&Vec<String>> {
        self.owners.get(target)
    }

    /// The names of what a definition says that the algorithms for it are given.
    pub fn passed(&self, target: &str) -> Option<&Vec<String>> {
        self.passed.get(target)
    }

    /// The first word of a definition.
    pub fn first_word(&self, target: &str) -> Option<String> {
        self.words.get(target).and_then(|words| words.first()).map(|token| plain(token).to_lowercase())
    }

    /// Whether some definition gives this name to a member of something.
    pub fn is_member(&self, name: &str) -> bool {
        self.members.contains(name)
    }

    /// Note the names that members have, when all standards are read.
    pub fn name_members(&mut self) {
        let member = |meaning: &Meaning| match meaning {
            Meaning::Member(name) => Some(name.clone()),
            _ => None,
        };
        self.members = self.meanings.values().filter_map(member).collect();
    }

    pub fn iter(&self) -> impl Iterator<Item = (&String, &Meaning)> {
        self.meanings.iter()
    }

    /// Give operations with one name different ones: the later ones, in the order of the texts, have the name of their standard behind
    /// them. `others` are the
    /// names of operations that all the standards call: the abstract operations of ECMA-262, such as `Get`.
    pub fn name_apart(&mut self, others: &BTreeSet<String>, order: &[&str]) {
        let other = |name: &String| (name.clone(), String::new());
        let mut taken: BTreeMap<String, String> = others.iter().map(other).collect();
        for key in &self.entries {
            if let Some(Meaning::Operation(op) | Meaning::Condition(op)) = self.meanings.get(key) {
                taken.entry(op.name.clone()).or_insert_with(|| key.clone());
            }
        }
        let mut entries: Vec<String> =
            self.meanings.keys().filter(|key| !self.entries.contains(*key)).cloned().collect();
        let places: BTreeMap<&str, usize> = order.iter().enumerate().map(|(i, name)| (*name, i)).collect();
        let place = |key: &String| places.get(key.split_once('#').map_or("", |(text, _)| text)).copied();
        entries.sort_by_key(|key| (place(key).unwrap_or(places.len()), key.clone()));
        for key in entries {
            let Some(Meaning::Operation(op) | Meaning::Condition(op)) = self.meanings.get_mut(&key) else {
                continue;
            };
            let standard = key.split_once('#').map_or("", |(s, _)| s);
            let mut name = op.name.clone();
            let mut n = 2;
            while taken.get(&name).is_some_and(|other| *other != key) {
                name = match n {
                    2 => format!("{}In{}", op.name, name_of(standard)),
                    n => format!("{}In{}{n}", op.name, name_of(standard)),
                };
                n += 1;
            }
            taken.insert(name.clone(), key.clone());
            op.name = name;
        }
    }
}

/// Whether a type of results has `throw` or `abrupt` in it.
fn can_throw(ty: &Term) -> bool {
    matches!(ty, Term::Node("tcompletion", parts) if matches!(parts[0].text(), "throw" | "abrupt"))
        || ty.parts().iter().any(can_throw)
}

fn header_is_optional(param: &Term) -> bool {
    param.parts().first().is_some_and(|kind| kind.text() == "optional")
}

/// Words that say nothing of their own.
const SMALL: &[&str] = &[
    "a",
    "an",
    "the",
    "of",
    "to",
    "for",
    "in",
    "on",
    "with",
    "and",
    "as",
    "is",
    "are",
    "be",
    "by",
    "its",
    "it",
    "s",
    "'s",
    "has",
    "have",
    "algorithm",
    "associated",
    "following",
    "converted",
    "converting",
    "creating",
    "create",
    "object",
    "result",
];

/// The words of a token in small letters, without quotation marks and stars.
fn bare(kind: &Kind) -> String {
    let text = match kind {
        Kind::Plain(text) | Kind::Marked(_, text) => text.as_str(),
    };
    text.trim_matches(['*', '"', '`', '|', ' ']).to_lowercase()
}

/// Words that deny what stands beside them.
const DENIES: &[&str] = &["not", "cannot", "no", "non", "never", "doesn't", "isn't"];

/// A word without its endings, to compare a link with a definition: “parsing” and “parser”, “getting” and “get”, “strings” and “string”.
fn stem(kind: &Kind) -> String {
    let mut text = bare(kind);
    if text == "indices" {
        return "index".to_string();
    }
    for ends in [&["es", "s"][..], &["ing", "ed", "er", "e", "y", "ie", "i"]] {
        for end in ends {
            if let Some(rest) = text.strip_suffix(end)
                && rest.len() > 1
            {
                text = rest.to_string();
                break;
            }
        }
    }
    let last: Vec<char> = text.chars().rev().take(2).collect();
    if last.len() == 2 && last[0] == last[1] && text.len() > 2 {
        text.pop();
    }
    text
}

/// The links of a line, each with the definition it leads to.
pub fn targets(standard: &str, text: &Text) -> Vec<String> {
    text.links().iter().map(|link| target(standard, &link.target)).collect()
}
