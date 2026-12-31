//! What steps call, and which units of a text define it (spec 004 FR25).
//!
//! The steps of the web's texts are asked in their generated Lean: a word of the notation can call an operation without naming it, as `x[i]`
//! and `new thing { … }` do in a standard of the web, and in the Lean every call has a name.

use std::collections::{BTreeMap, BTreeSet};

use crate::code::Code;
use crate::file::Kind;
use crate::terms::Terms;

/// What a unit can define and another one call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Sort {
    Operation,
    /// A syntax-directed operation, which is what all its rules say.
    Directed,
    /// A method of Records, by whatever schema.
    Method,
    /// An internal method, of whatever kind of object.
    Internal,
    Table,
    Constant,
    /// `%Array.prototype%`, `%Array.prototype.values%`, `%Symbol.iterator%`
    Intrinsic,
    Production,
}

pub type Name = (Sort, String);

/// A name as the notation has it.
pub fn show((sort, name): &Name) -> String {
    match sort {
        Sort::Internal => format!("[[{name}]]"),
        Sort::Intrinsic => format!("%{name}%"),
        Sort::Table => format!("table {name}"),
        _ => name.clone(),
    }
}

/// What an algorithm is called by.
pub fn named(kind: Kind, name: &str) -> Name {
    match kind {
        Kind::Sdo => (Sort::Directed, name.to_string()),
        Kind::Method => (Sort::Method, name.to_string()),
        Kind::Internal => (Sort::Internal, name.trim_matches(['[', ']']).to_string()),
        Kind::Function => (Sort::Intrinsic, name.replace('%', "")),
        _ => (Sort::Operation, name.to_string()),
    }
}

/// `arguments exotic object.[[Get]]`, or the name of an operation.
pub fn of_algorithm(name: &str) -> Name {
    match name.split_once(".[[") {
        Some((_, method)) => (Sort::Internal, method.trim_matches(']').to_string()),
        None => (Sort::Operation, name.to_string()),
    }
}

/// What some generated steps call: what has a name in the terms of `Ecma.Notation.Expr` and `Ecma.Notation.Lit`.
pub fn of_lean(code: &Code, out: &mut BTreeSet<Name>) {
    let inner: Vec<&Code> = match code {
        Code::Atom(_) => return,
        Code::Apply(_, parts) | Code::List(parts) => parts.iter().collect(),
        Code::Fields(fields) => fields.iter().map(|(_, code)| code).collect(),
    };
    if let Code::Apply(head, parts) = code {
        let of = |sort: Sort, at: usize| Some((sort, name_of(parts.get(at)?)?));
        out.extend(match head.as_str() {
            ".call" => of(Sort::Operation, 0),
            ".algorithm" => parts.first().and_then(name_of).map(|name| of_algorithm(&name)),
            ".method" => of(Sort::Method, 1),
            ".internalMethod" | ".hasInternalMethod" => of(Sort::Internal, 1),
            ".sdo" => of(Sort::Directed, 0),
            ".intrinsic" | ".symbol" => of(Sort::Intrinsic, 0),
            ".prim" | ".pred" => table_of(parts).map(|id| (Sort::Table, id)),
            _ => None,
        });
    }
    inner.into_iter().for_each(|part| of_lean(part, out));
}

/// The table that a lookup is in: `.prim .tableValue [.lit (.enum n%"table-x:A:B"), key]`.
fn table_of(parts: &[Code]) -> Option<String> {
    let [Code::Atom(what), Code::List(args)] = parts else { return None };
    let (".tableValue" | ".isInTable") = what.as_str() else { return None };
    let Some(Code::Apply(_, id)) = args.first() else { return None };
    let Some(Code::Apply(_, id)) = id.first() else { return None };
    Some(name_of(id.first()?)?.split(':').next()?.to_string())
}

/// `n%"X"`, as `code::name` writes it.
pub fn name_of(code: &Code) -> Option<String> {
    let Code::Atom(text) = code else { return None };
    unquoted(text, "n%")
}

/// The text of a string of Lean with a mark in front, as `code::quoted` writes it.
pub fn unquoted(text: &str, mark: &str) -> Option<String> {
    let text = text.strip_prefix(mark)?.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        out.push(match c {
            '\\' if chars.as_str().starts_with('n') => chars.next().map(|_| '\n')?,
            '\\' => chars.next()?,
            c => c,
        });
    }
    Some(out)
}

/// Which units of a text define what steps call, for its own steps, for those of a text that adds to it, and for the texts of the web.
#[derive(Default)]
pub struct Defined {
    /// Its name among the inputs.
    pub text: String,
    pub units: BTreeMap<Name, BTreeSet<String>>,
    /// What our own operations call, whose callers call that too. Those that the host has call nothing.
    pub ours: BTreeMap<Name, BTreeSet<Name>>,
    /// The intrinsics that the text describes once for all of them: `_NativeError_` and the names that it stands for.
    pub families: Families,
    /// The units that a link to an id of the text leads to. There are none where it only explains something.
    pub ids: BTreeMap<String, BTreeSet<String>>,
    pub terms: Terms,
    /// What marks can name of it: by the id of a clause or of a table in it, the units that are its data, and the clauses that have steps. A text
    /// that is read for some of its clauses only has the others from here.
    pub data_of: BTreeMap<String, BTreeSet<String>>,
    pub with_steps: BTreeSet<String>,
}

/// What a text describes once for several of a kind: the word that it has for them, and their names.
pub type Families = Vec<(&'static str, BTreeSet<String>)>;

/// The units that some names lead to, each behind the name of its text, and the names that nothing defines. What a text defines itself is what
/// its steps mean, and else what the edition defines that it adds to: `all` has the texts in this order.
pub fn units_of(all: &[&Defined], names: &BTreeSet<Name>) -> (BTreeSet<String>, BTreeSet<Name>) {
    let (mut units, mut unknown) = (BTreeSet::new(), BTreeSet::new());
    let mut open: Vec<Name> = names.iter().cloned().collect();
    let mut seen: BTreeSet<Name> = names.clone();
    while let Some(name) = open.pop() {
        let of_a_text = |defined: &&Defined| Some((defined.text.clone(), defined.units.get(&name)?.clone()));
        let mut families = all.iter().flat_map(|defined| &defined.families);
        if let Some((text, own)) = all.iter().find_map(of_a_text) {
            units.extend(own.iter().map(|unit| format!("{text}:{unit}")));
        } else if let Some(more) = all.iter().find_map(|defined| defined.ours.get(&name)) {
            open.extend(more.iter().filter(|name| seen.insert((*name).clone())).cloned());
        } else if let Some(general) = families.find_map(|(one, all)| general(&name, one, all))
            && seen.insert(general.clone())
        {
            open.push(general);
        } else {
            unknown.insert(name);
        }
    }
    (units, unknown)
}

/// `%_NativeError_.prototype%` for `%TypeError.prototype%`.
fn general(name: &Name, one: &str, all: &BTreeSet<String>) -> Option<Name> {
    let (first, rest) = name.1.split_once('.').map_or((name.1.as_str(), ""), |(first, rest)| (first, rest));
    (name.0 == Sort::Intrinsic && all.contains(first))
        .then(|| (Sort::Intrinsic, if rest.is_empty() { one.to_string() } else { format!("{one}.{rest}") }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::code::{apply, atom, name};

    fn set(names: &[(Sort, &str)]) -> BTreeSet<Name> {
        names.iter().map(|(sort, name)| (*sort, name.to_string())).collect()
    }

    /// spec 004 FR25: whatever generated steps call is found by its name, wherever it stands in them.
    #[test]
    fn calls_are_found_in_the_lean() {
        let lit = |head: &str, what: &str| apply(".lit", vec![apply(head, vec![name(what)])]);
        let args = Code::List(vec![
            lit(".intrinsic", "JSON.parse"),
            lit(".symbol", "Symbol.iterator"),
            lit(".algorithm", "Later"),
            lit(".algorithm", "ordinary object.[[Get]]"),
            lit(".enum", "no call"),
            apply(".var", vec![name("x")]),
        ]);
        let table = Code::List(vec![lit(".enum", "table-x:A:B"), atom(".thisValue")]);
        let code = Code::Fields(vec![
            ("a", apply(".call", vec![name("a new \"thing\"\\"), args])),
            ("b", apply(".method", vec![atom(".thisValue"), name("HasBinding"), Code::List(vec![])])),
            ("c", apply(".internalMethod", vec![atom(".thisValue"), name("Set"), Code::List(vec![])])),
            ("d", apply(".sdo", vec![name("BoundNames"), atom(".thisNode"), Code::List(vec![])])),
            ("e", apply(".prim", vec![atom(".tableValue"), table.clone()])),
            ("f", apply(".prim", vec![atom(".stringConcat"), table])),
        ]);
        let mut found = BTreeSet::new();
        of_lean(&code, &mut found);
        let expected = [
            (Sort::Operation, "a new \"thing\"\\"),
            (Sort::Operation, "Later"),
            (Sort::Internal, "Get"),
            (Sort::Internal, "Set"),
            (Sort::Method, "HasBinding"),
            (Sort::Directed, "BoundNames"),
            (Sort::Intrinsic, "JSON.parse"),
            (Sort::Intrinsic, "Symbol.iterator"),
            (Sort::Table, "table-x"),
        ];
        assert_eq!(found, set(&expected));
        assert_eq!(
            found.iter().map(show).collect::<Vec<_>>().join(" "),
            "Later a new \"thing\"\\ BoundNames HasBinding [[Get]] [[Set]] table table-x %JSON.parse% %Symbol.iterator%"
        );
    }

    /// spec 004 FR25: what an operation of ours calls is called by its callers, one of a family is what the text says of all of them, and a
    /// name that nothing defines is said.
    #[test]
    fn names_lead_to_the_units_that_define_them() {
        let unit = |sort: Sort, name: &str, unit: &str| {
            ((sort, name.to_string()), BTreeSet::from([unit.to_string()]))
        };
        let edition = Defined {
            text: "ecma262".to_string(),
            units: BTreeMap::from([
                unit(Sort::Operation, "Get", "sec-get"),
                unit(Sort::Intrinsic, "_NativeError_.prototype", "sec-native-error"),
            ]),
            ours: BTreeMap::from([((Sort::Operation, "Ours".to_string()), set(&[(Sort::Operation, "Get")]))]),
            families: vec![("_NativeError_", BTreeSet::from(["TypeError".to_string()]))],
            ..Defined::default()
        };
        let called = set(&[
            (Sort::Operation, "Ours"),
            (Sort::Intrinsic, "TypeError.prototype"),
            (Sort::Internal, "Get"),
        ]);
        let of = |all: &[&Defined]| {
            let (units, unknown) = units_of(all, &called);
            (units.into_iter().collect::<Vec<_>>(), unknown)
        };
        let (units, unknown) = of(&[&edition]);
        assert_eq!(units, ["ecma262:sec-get", "ecma262:sec-native-error"]);
        assert_eq!(unknown, set(&[(Sort::Internal, "Get")]));
        // A text that adds to the edition means its own.
        let later = Defined {
            text: "later".to_string(),
            units: BTreeMap::from([
                unit(Sort::Operation, "Get", "sec-mine"),
                unit(Sort::Internal, "Get", "sec-its"),
            ]),
            ..Defined::default()
        };
        let (units, unknown) = of(&[&later, &edition]);
        assert_eq!(units, ["ecma262:sec-native-error", "later:sec-its", "later:sec-mine"]);
        assert!(unknown.is_empty(), "{unknown:?}");
    }
}
