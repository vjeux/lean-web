//! What a rule, a clause or a production asks for by the source: its conditions, and its conclusion. This goes through the source by
//! itself, and `complete` compares it with what `constructors` reads in the text that the generator wrote. A condition is what a
//! premise says, or that something is defined: a place in a sequence, a number that has to fit its type, a difference of natural
//! numbers, what a partial function gives, sequences that have to be of one length, and what a value of a type with a condition has to
//! satisfy.

use std::collections::{BTreeMap, BTreeSet};

use spectec::il::*;
use spectec::int::Z;
use spectec::num::NumTyp::{Int, Nat, Rat, Real};

use super::con::{Contents, components};
use super::exp::{Fun, Lang, strip};
use super::gram::Letter;
use super::names;
use super::parse::value;
use super::terms::{
    ANY, COUNT, Kind, Premise, Term, all_of, apply, arguments_of, call, character, element_of, fitted,
    joined, letter_of, mapped, operation, place_in, record, sequence, sign_before, string_of, unknown,
    value_of, word, wrapped, zipped,
};
use super::types::{Kind as Defined, Types, lost, ranged_in, var};

mod symbols;

use symbols::Known;

#[derive(Clone, Debug)]
struct Condition {
    premise: Premise,
    /// What it says, so that what is said twice is there once.
    says: String,
}

/// The value that a symbol has to have, with the expression if it is one.
pub struct Value<'a> {
    pub exp: Option<&'a Exp>,
    pub term: Term,
}

/// The terms for the variables of iterations.
type Elements = BTreeMap<Name, Term>;

/// What is known of a number without computing it: its type, itself if it is a literal, and whether it is a difference or a quotient of
/// natural numbers.
struct Number {
    typ: NumTyp,
    value: Option<Z>,
    of: Option<BinOp>,
}

#[derive(Clone)]
pub struct Conditions<'l> {
    lang: &'l Lang,
    all: Vec<Condition>,
    /// What is defined already, and what is said, outside of an iteration too.
    known: BTreeSet<String>,
    facts: BTreeSet<(Kind, String)>,
    /// The variables that are the content of a value of one of Lean's own types.
    contents: Contents,
    /// The parameters that are grammars, and those that are types.
    local: Vec<Name>,
    types: Vec<Name>,
    /// How many symbols, uses of grammars, letters without a name, and texts that can be there again were there so far.
    symbols: usize,
    uses: usize,
    letters: usize,
    counts: usize,
    /// The strings of symbols, by how these are written.
    sizes: Vec<(String, Term)>,
    /// What got a name that the source does not have, in their order.
    new: Vec<Term>,
    /// How many iterations this is in.
    depth: usize,
    /// What the strings of the grammar are made of, and its name.
    format: Letter,
    of: String,
    /// The propositions for alternatives inside of its symbols, with these.
    pub alternatives: Vec<(String, Vec<Sym>)>,
    /// The strings that the left side of an equation has, and whether this is the right one.
    known_strings: Vec<Known>,
    pub is_right: bool,
    /// The variables of the rule, with their types.
    typed: Vec<(Name, Typ)>,
    elements: Elements,
}

/// The variable that is the place of an element.
fn index(ite: &IterExp) -> Option<&Id> {
    if let Iter::ListN(_, Some(x)) = &ite.iter { Some(x) } else { None }
}

/// The same on every call, so that it is there once.
fn text(e: &Exp) -> String {
    spectec::print::exp(e)
}

impl<'l> Conditions<'l> {
    /// `given` are the parameters of a grammar, and `contents` the variables that are the content of a value, of which only those count
    /// that are quantified over.
    pub fn new(lang: &'l Lang, given: &[Param], quants: &[Param], mut contents: Contents) -> Conditions<'l> {
        let of = |is: &dyn Fn(&ParamK) -> Option<&Id>| -> Vec<Name> {
            given.iter().filter_map(|p| is(&p.it)).map(|x| x.it.clone()).collect()
        };
        contents.retain(|x, _| quants.iter().any(|q| matches!(&q.it, ExpP(y, _) if y.it == *x)));
        let typed = given.iter().chain(quants).filter_map(|q| match &q.it {
            ExpP(x, t) => Some((x.it.clone(), t.clone())),
            _ => None,
        });
        let mut out = Conditions {
            lang,
            all: vec![],
            known: BTreeSet::new(),
            facts: BTreeSet::new(),
            contents,
            local: of(&|p| if let GramP(x, ..) = p { Some(x) } else { None }),
            types: of(&|p| if let TypP(x) = p { Some(x) } else { None }),
            symbols: 0,
            uses: 0,
            letters: 0,
            counts: 0,
            sizes: vec![],
            new: vec![],
            depth: 0,
            format: Letter::Byte,
            of: String::new(),
            alternatives: vec![],
            known_strings: vec![],
            is_right: false,
            typed: typed.collect(),
            elements: BTreeMap::new(),
        };
        // The type of a variable can have a value in it that has to be defined.
        for q in quants {
            if let ExpP(_, t) = &q.it {
                out.typ(t);
            }
        }
        out
    }

    /// The same for a grammar with this name, some of whose alternatives are known.
    pub fn of_grammar(
        mut self,
        format: Letter,
        of: &str,
        alternatives: &[(String, Vec<Sym>)],
    ) -> Conditions<'l> {
        (self.format, self.of, self.alternatives) = (format, of.to_string(), alternatives.to_vec());
        self
    }

    /// The same, for what is said of each element.
    fn inner(&self, ite: &IterExp) -> Conditions<'l> {
        let elements = self.bound(ite, &self.elements);
        let mut out =
            Conditions { all: vec![], new: vec![], depth: self.depth + 1, elements, ..self.clone() };
        for (x, _) in &ite.vars {
            out.contents.remove(&x.it);
        }
        out
    }

    /// What has to hold, in its order.
    pub fn premises(&self) -> impl Iterator<Item = &Premise> {
        self.all.iter().map(|c| &c.premise)
    }

    pub fn variables(&self) -> BTreeSet<String> {
        self.typed.iter().map(|(x, _)| names::var(x)).collect()
    }

    /// The parameters that are types.
    pub fn parameters(&self) -> Vec<String> {
        self.types.iter().map(|x| names::ident(x)).collect()
    }

    /// Whether the name is one of a function that is a proposition.
    pub fn is_graph(&self, name: &str) -> bool {
        let funs = self.lang.funs.borrow();
        funs.iter().any(|(x, kind)| *kind == Fun::Graph && name == self.function(x))
    }

    // Conditions.

    fn put(&mut self, premise: Premise, says: String) {
        if self.facts.insert((premise.kind, says.clone())) {
            self.all.push(Condition { premise, says });
        }
    }

    fn add(&mut self, kind: Kind, term: Term, says: String) {
        self.put(Premise { kind, term, each: vec![] }, says);
    }

    /// That a proposition holds.
    pub fn holds(&mut self, term: Term) {
        let says = term.join(" ");
        self.add(Kind::Holds, term, says);
    }

    /// `a sign b`, which is there once, however often it is asked for.
    fn relate(&mut self, a: Term, sign: &'static str, b: Term) {
        let term = operation(a, sign, b);
        let says = term.join(" ");
        self.add(Kind::Sign(sign), term, says);
    }

    /// That this holds for each element of `over`, a sequence.
    fn put_each(&mut self, over: Term, each: Vec<Premise>, says: String) {
        self.put(Premise { kind: Kind::Each, term: over, each }, says);
    }

    /// That a term is defined, unless it is known. Says whether this is new.
    fn defined(&mut self, term: Term) -> bool {
        let says = term.join(" ");
        let is_new = self.known.insert(says.clone());
        if is_new {
            self.new.push(all_of(&value(&term)));
            self.all.push(Condition { premise: Premise { kind: Kind::Defined, term, each: vec![] }, says });
        }
        is_new
    }

    // Terms.

    /// The expression where this is.
    pub fn term(&self, e: &Exp) -> Term {
        self.term_in(e, &self.elements)
    }

    /// Several expressions, as arguments of what has this name.
    pub fn applied(&self, name: &str, es: &[Exp]) -> Term {
        call(word(name), es.iter().map(|e| self.term(e)).collect())
    }

    fn term_in(&self, e: &Exp, elements: &Elements) -> Term {
        // What is computed from literals is a literal.
        if matches!(&e.it, NumE(_) | UnE(..) | BinE(..) | CvtE(..))
            && let Some(z) = self.known_number(e).value
        {
            let digits = word(z.to_string().trim_start_matches('-'));
            return if z.is_neg() { sign_before("-", digits) } else { digits };
        }
        let term = |e: &Exp| self.term_in(e, elements);
        let field = |a: &Atom| format!(".{}", names::atom(a));
        match &e.it {
            VarE(x) => match (elements.get(&x.it), self.contents.get(&x.it)) {
                (Some(term), _) => term.clone(),
                // The content of a value that has the name.
                (None, Some(typ)) => self.content(word(&names::var(&x.it)), typ, 0),
                _ => word(&names::var(&x.it)),
            },
            BoolE(b) => word(&b.to_string()),
            OptE(None) => word("none"),
            NumE(_) | TextE(_) => word(&text(e)),
            SizeE(g) => {
                let g = spectec::print::sym(g);
                let string = self.sizes.iter().find(|(h, _)| *h == g).map(|(_, s)| s.clone());
                apply(".length", &[&string.unwrap_or_default()])
            }
            UnE(UnOp::Not, _, e) => sign_before("¬", self.condition_in(e, elements)),
            UnE(UnOp::Minus, _, e) => sign_before("-", term(e)),
            // The value is of another type.
            SubE(e1, _, large) if let CaseE(op, content, _) = &e1.it => {
                self.case_term(op, content, large, elements)
            }
            // Of a pair each part is of another type.
            SubE(e1, small, _)
                if let Ok(TupT(xts)) = self.lang.types.reduce(small).as_ref().map(|t| &t.it) =>
            {
                let part = |i: usize| {
                    let rest = (0..i).fold(term(e1), |rest, _| apply(".2", &[&rest]));
                    if i > 0 && i + 1 == xts.len() { rest } else { apply(".1", &[&rest]) }
                };
                call(vec![], (0..xts.len()).map(part).collect())
            }
            UnE(_, _, e) | CvtE(e, ..) | SubE(e, ..) | TheE(e) => term(e),
            OptE(Some(e)) => apply("some", &[&term(e)]),
            LiftE(e) => apply("toList", &[&term(e)]),
            UncaseE(e, _) => self.content(term(e), &e.note, 0),
            ProjE(e1, i) => match (&e1.it, &e1.note.it) {
                (UncaseE(e2, _), _) => self.content(term(e2), &e2.note, *i),
                // Tuples are pairs of the first part and the others.
                (_, TupT(xts)) => {
                    let rest = (0..*i).fold(term(e1), |rest, _| apply(".2", &[&rest]));
                    if *i > 0 && i + 1 == xts.len() { rest } else { apply(".1", &[&rest]) }
                }
                _ => unknown(&text(e)),
            },
            LenE(e) => apply(".length", &[&term(e)]),
            DotE(e, a) => apply(&field(a), &[&term(e)]),
            BinE(op, _, a, b) => {
                operation(self.condition_in(a, elements), sign_of(*op), self.condition_in(b, elements))
            }
            CmpE(op, _, a, b) => {
                operation(self.condition_in(a, elements), comparison(*op), self.condition_in(b, elements))
            }
            // A host function is a proposition over its arguments and then the result.
            MemE(a, b) => match &b.it {
                CallE(f, args) if self.is_host(&f.it) => {
                    let mut args = self.arguments(args, elements);
                    args.push(term(a));
                    call(word(&self.function(&f.it)), args)
                }
                _ => operation(term(a), "∈", term(b)),
            },
            CatE(a, b) if is_empty(a) => term(b),
            CatE(a, b) if is_empty(b) => term(a),
            CatE(a, b) => joined(term(a), term(b)),
            IdxE(a, i) => apply("at", &[&term(a), &term(i)]),
            SliceE(a, i, n) => slice(&term(a), &term(i), &term(n)),
            TupE(es) => call(vec![], es.iter().map(term).collect()),
            ListE(es) => sequence(es.iter().map(term).collect()),
            StrE(fields, _) => {
                let fields = fields.iter().map(|(a, e)| (names::atom(a), term(e))).collect();
                record(self.type_term(&e.note), "of", fields)
            }
            CompE(a, b) => {
                let (fields, other, is_first) = match (&a.it, &b.it) {
                    (StrE(fields, _), _) => (fields, term(b), true),
                    (_, StrE(fields, _)) => (fields, term(a), false),
                    _ => return joined(term(a), term(b)),
                };
                // The other record, with each field that is not empty put together with its own.
                if fields.iter().all(|(_, e)| is_empty(e)) {
                    return other;
                }
                let fields = fields.iter().filter(|(_, e)| !is_empty(e)).map(|(a, e)| {
                    let old = apply(&field(a), &[&other]);
                    let value = match (self.is_option(&e.note), is_first) {
                        (true, _) => term(e),
                        (_, true) => joined(term(e), old),
                        _ => joined(old, term(e)),
                    };
                    (names::atom(a), value)
                });
                record(other.clone(), "with", fields.collect())
            }
            UpdE(a, p, b) | ExtE(a, p, b) => {
                let mut path = Vec::new();
                let mut q = p;
                while let IdxP(p1, _) | SliceP(p1, _, _) | DotP(p1, _) = &q.it {
                    path.push(q);
                    q = p1;
                }
                path.reverse();
                let new = |old: Term| if matches!(e.it, ExtE(..)) { joined(old, term(b)) } else { term(b) };
                changed(term(a), &path, &term, &new)
            }
            CallE(x, args) => {
                let args = self.lang.with_extra(&x.it, args).unwrap_or_else(|_| args.to_vec());
                call(word(&self.function(&x.it)), self.arguments(&args, elements))
            }
            CaseE(op, content, _) => self.case_term(op, content, &e.note, elements),
            IterE(e1, ite) => self.iterated(e1, ite, elements),
        }
    }

    /// A value of the type with this case. The name of the case is with that of its type.
    fn case_term(&self, op: &Mixop, content: &Exp, typ: &Typ, elements: &Elements) -> Term {
        let r = self.lang.types.reduce(typ).unwrap_or_else(|_| typ.clone());
        let parts = components(content);
        if self.lang.types.is_own(&r).is_some() {
            return self.own_case(&parts[0], &r, elements).0;
        }
        let Ok((v, _)) = self.lang.types.variant(&r) else { return unknown(&spectec::print::typ(typ)) };
        let case = v.cases.iter().find(|c| c.op.same(op));
        let name = case.map_or_else(|| unknown(&v.lean), |c| word(&format!("{}.{}", v.lean, c.lean)));
        call(name, parts.iter().map(|e| self.term_in(e, elements)).collect())
    }

    /// The part `i` of what is in a value of a type with one case.
    fn content(&self, of: Term, typ: &Typ, i: usize) -> Term {
        let Ok(r) = self.lang.types.reduce(typ) else { return unknown(&spectec::print::typ(typ)) };
        if let Some(own) = self.lang.types.is_own(&r) {
            return own.read.map_or(of.clone(), |read| apply(read, &[&of]));
        }
        match self.lang.types.variant(&r).map(|(v, _)| v.cases.as_slice()) {
            Ok([case]) => apply(&format!(".{}", case.fields[i]), &[&of]),
            _ => unknown(&spectec::print::typ(typ)),
        }
    }

    /// A value of one of Lean's own types with this content, and whether every such content is one.
    fn own_case(&self, content: &Exp, r: &Typ, elements: &Elements) -> (Term, bool) {
        let term = |e: &Exp| self.term_in(e, elements);
        let (Some(own), VarT(_, args)) = (self.lang.types.is_own(r), &r.it) else { return (vec![], true) };
        if own.make.is_none() {
            return (term(content), true);
        }
        // What is the content of such a value is in range.
        let is_same = |t: &Typ| self.lang.types.reduce(t).is_ok_and(|t| eq_typ(&t, r));
        match &strip(content).it {
            ProjE(e1, 0) => {
                if let UncaseE(e2, _) = &e1.it
                    && is_same(&e2.note)
                {
                    return (term(e2), true);
                }
            }
            VarE(x) if !elements.contains_key(&x.it) && self.contents.get(&x.it).is_some_and(is_same) => {
                return (word(&names::var(&x.it)), true);
            }
            _ => {}
        }
        let typ = self.type_term(r);
        // A character that is written as its number.
        if own.lean == "Char"
            && let Some(z) = self.known_number(content).value
            && let Some(c) = character(&word(&z.to_string()))
        {
            return (c, true);
        }
        if matches!(own.lean, "uN" | "Byte" | "Bit") {
            let width = match (own.lean, args.first().map(|a| &a.it)) {
                ("Byte", _) => word("8"),
                ("Bit", _) => word("1"),
                (_, Some(ExpA(e))) => term(e),
                _ => vec![],
            };
            // A rest modulo 2^N, which is what Lean's function takes itself.
            if let BinE(BinOp::Mod, _, a, b) = &strip(content).it
                && let BinE(BinOp::Pow, _, two, w) = &strip(b).it
                && term(two) == word("2")
                && term(w) == width
                && self.known_number(a).typ == Nat
            {
                return (wrapped(&term(a), &typ), true);
            }
            // A literal, and 0 or 1 for a truth value.
            let bits = width.concat().parse::<u32>().ok();
            let fits = |z: &Z| {
                let below = |bits: u32| 1u64.checked_shl(bits).unwrap_or(u64::MAX);
                !z.is_neg() && z.to_u32().zip(bits).is_some_and(|(z, bits)| u64::from(z) < below(bits))
            };
            let is_truth = matches!(&strip(content).it, CallE(x, _) if &*x.it == "bool");
            if is_truth || self.known_number(content).value.as_ref().is_some_and(fits) {
                return (wrapped(&term(content), &typ), true);
            }
        }
        (fitted(&term(content), &typ), false)
    }

    /// The arguments of a function that are values or functions.
    fn arguments(&self, args: &[Arg], elements: &Elements) -> Vec<Term> {
        let of = |a: &Arg| match &a.it {
            ExpA(e) => Some(self.term_in(e, elements)),
            DefA(f) => Some(word(&self.function(&f.it))),
            _ => None,
        };
        args.iter().filter_map(of).collect()
    }

    /// What is a condition where the operation around it is one of conditions: a value of the type `bool` is one that is `true`.
    fn condition_in(&self, e: &Exp, elements: &Elements) -> Term {
        let is_condition = matches!(e.it, BoolE(_) | CmpE(..) | MemE(..) | UnE(..) | BinE(..));
        let term = self.term_in(e, elements);
        if matches!(e.note.it, BoolT) && !is_condition { operation(term, "=", word("true")) } else { term }
    }

    /// The variables of an iteration, as elements of what they range over.
    fn bound(&self, ite: &IterExp, elements: &Elements) -> Elements {
        let mut out = elements.clone();
        for (x, source) in &ite.vars {
            out.insert(x.it.clone(), element_of(&self.term_in(source, elements)));
        }
        if let (Some(x), Iter::ListN(n, _)) = (index(ite), &ite.iter) {
            let of = ite.vars.last().map_or(n, |(_, source)| source);
            out.insert(x.it.clone(), place_in(&self.term_in(of, elements)));
        }
        out
    }

    fn iterated(&self, e: &Exp, ite: &IterExp, elements: &Elements) -> Term {
        if let Some(source) = ranged_in(e, ite) {
            return self.term_in(&source, elements);
        }
        let each = self.term_in(e, &self.bound(ite, elements));
        match &ite.iter {
            // `NULL?` is any of two values, and a variable in Lean.
            Iter::Opt if ite.vars.is_empty() => word(ANY),
            Iter::ListN(n, None) if ite.vars.is_empty() => {
                apply("replicate", &[&self.term_in(n, elements), &each])
            }
            // `(eps)*` is any number of the same.
            Iter::List if ite.vars.is_empty() => apply("replicate", &[&word(COUNT), &each]),
            _ => mapped(self.over(ite, elements), each),
        }
    }

    /// What the variables of an iteration range over, as one sequence.
    fn over(&self, ite: &IterExp, elements: &Elements) -> Term {
        let mut sources: Vec<Term> = ite.vars.iter().map(|(_, xs)| self.term_in(xs, elements)).collect();
        if let Iter::ListN(n, Some(_)) = &ite.iter {
            match sources.last_mut() {
                Some(last) => *last = apply("zipIdx", &[last]),
                None => sources.push(apply("range", &[&self.term_in(n, elements)])),
            }
        }
        zipped(sources)
    }

    /// What a path leads to in `whole`.
    fn at(&self, whole: Term, p: &Path) -> Term {
        match &p.it {
            RootP => whole,
            DotP(p, a) => apply(&format!(".{}", names::atom(a)), &[&self.at(whole, p)]),
            IdxP(p, i) => apply("at", &[&self.at(whole, p), &self.term(i)]),
            SliceP(p, i, n) => slice(&self.at(whole, p), &self.term(i), &self.term(n)),
        }
    }

    fn is_option(&self, t: &Typ) -> bool {
        self.lang.types.reduce(t).is_ok_and(|t| matches!(&t.it, IterT(_, Iter::Opt)))
    }

    /// The name of the letter with this value: the variable whose content the value is.
    fn letter(&self, value: Option<&Exp>) -> Option<Term> {
        match value.map(|e| &strip(e).it) {
            Some(VarE(x)) if self.contents.contains_key(&x.it) => Some(word(&names::var(&x.it))),
            _ => None,
        }
    }

    /// The name of a grammar.
    fn grammar(&self, x: &Name) -> String {
        if self.local.contains(x) { names::def(x) } else { format!("Spec.{}", names::def(x)) }
    }

    /// The name of a function: one that the semantics leaves open is a field of its parameters.
    fn function(&self, x: &Name) -> String {
        match x {
            _ if self.lang.choices.contains(x) => format!("P.{}", names::def(x)),
            _ if self.is_host(x) => format!("H.{}", names::def(x)),
            _ => format!("Spec.{}", self.lang.function_name(x)),
        }
    }

    fn is_host(&self, x: &Name) -> bool {
        self.lang.funs.borrow().get(x) == Some(&Fun::Set)
    }

    /// The types of the variables.
    pub fn types(&self) -> BTreeMap<String, Term> {
        let of = |(x, t): &(Name, Typ)| (names::var(x), self.type_term(self.contents.get(x).unwrap_or(t)));
        self.typed.iter().map(of).collect()
    }

    pub fn type_term(&self, t: &Typ) -> Term {
        let types: &Types = &self.lang.types;
        match &t.it {
            BoolT => word("Bool"),
            NumT(Nat) => word("Nat"),
            NumT(Int) => word("Int"),
            NumT(Rat | Real) => word("Rat"),
            TextT => word("String"),
            TupT(xts) if xts.is_empty() => word("Unit"),
            // A tuple is a pair of the first part and the others.
            TupT(xts) => {
                let parts: Vec<Term> = xts.iter().map(|(_, t)| self.type_term(t)).collect();
                let pair = |rest: Term, first: Term| operation(first, "×", rest);
                parts.into_iter().rev().reduce(pair).unwrap_or_default()
            }
            IterT(t, Iter::Opt) => apply("Option", &[&self.type_term(t)]),
            IterT(t, _) => apply("List", &[&self.type_term(t)]),
            VarT(x, args) => {
                let name = match types.all.get(&x.it).map(|t| &t.kind) {
                    // A letter stands for its type.
                    Some(Defined::Inline(u)) => return self.type_term(u),
                    Some(_) => names::typ(&x.it),
                    // What is no type of the source is a parameter.
                    None => names::ident(&x.it),
                };
                let of = |a: &Arg| match &a.it {
                    TypA(t) => Some(self.type_term(t)),
                    ExpA(e) => Some(self.term(e)),
                    _ => None,
                };
                call(word(&name), args.iter().filter_map(of).collect())
            }
        }
    }

    // Numbers.

    fn number_type(&self, t: &Typ) -> Option<NumTyp> {
        match self.lang.types.reduce(t).ok()?.it {
            NumT(n) => Some(n),
            _ => None,
        }
    }

    /// What is known of the number, without what it takes for it to be defined.
    fn known_number(&self, e: &Exp) -> Number {
        let plain = |typ| Number { typ, value: None, of: None };
        let literal = |z: Z| Number { typ: if z.is_neg() { Int } else { Nat }, value: Some(z), of: None };
        match &e.it {
            CvtE(e1, _, _) | UnE(UnOp::Plus, _, e1) => self.known_number(e1),
            NumE(Num::Nat(n) | Num::Int(n)) => literal(n.clone()),
            UnE(UnOp::Minus, _, e1) => {
                let n = self.known_number(e1);
                match n.value {
                    Some(z) => literal(z.neg()),
                    None => plain(if n.typ == Rat { Rat } else { Int }),
                }
            }
            BinE(op, _, e1, e2) if !op.is_bool() => {
                let (a, b) = (self.known_number(e1), self.known_number(e2));
                if let (Some(x), Some(y)) = (&a.value, &b.value) {
                    let z = match op {
                        BinOp::Add => Some(x.add(y)),
                        BinOp::Sub => Some(x.sub(y)),
                        BinOp::Mul => Some(x.mul(y)),
                        BinOp::Div if !y.is_zero() && x.div_rem(y).1.is_zero() => Some(x.div_rem(y).0),
                        // A larger power stays one.
                        BinOp::Pow => y.to_u32().filter(|n| *n <= 6).map(|n| x.pow(n)),
                        _ => None,
                    };
                    if let Some(z) = z {
                        return literal(z);
                    }
                }
                let both = if a.typ.fits(b.typ) { b.typ } else { a.typ };
                let of = (both == Nat).then_some(*op);
                match op {
                    BinOp::Sub => Number { typ: if both == Nat { Int } else { both }, value: None, of },
                    BinOp::Div => Number { typ: Rat, value: None, of },
                    BinOp::Pow => plain(a.typ),
                    _ => plain(both),
                }
            }
            LenE(_) | SizeE(_) => plain(Nat),
            _ => match self.number_type(&e.note) {
                Some(Real) | None => plain(Rat),
                Some(typ) => plain(typ),
            },
        }
    }

    fn number(&mut self, e: &Exp) -> Number {
        let out = self.known_number(e);
        match &e.it {
            NumE(_) | SizeE(_) => {}
            CvtE(e1, _, _) | UnE(UnOp::Plus | UnOp::Minus, _, e1) => drop(self.number(e1)),
            BinE(op, _, e1, e2) if !op.is_bool() => {
                self.number(e1);
                let second = self.number(e2);
                let can_be_zero = second.value.as_ref().is_none_or(Z::is_zero);
                match op {
                    _ if out.value.is_some() => {}
                    BinOp::Div if can_be_zero => self.relate(self.term(e2), "≠", word("0")),
                    BinOp::Mod if can_be_zero => {
                        // A power of two is not 0.
                        let is_power = matches!(&strip(e2).it, BinE(BinOp::Pow, _, two, _)
                            if self.known_number(two).value.is_some_and(|z| z.to_u32() == Some(2)));
                        if !is_power {
                            self.relate(self.term(e2), "≠", word("0"));
                        }
                    }
                    BinOp::Pow => drop(self.convert(&second, Nat, e2)),
                    _ => {}
                }
            }
            LenE(e1) => self.values(std::slice::from_ref(e1)),
            _ => self.values(std::slice::from_ref(e)),
        }
        out
    }

    /// What it takes for a number to be one of the type. Says whether it is that the number is defined.
    fn convert(&mut self, n: &Number, typ: NumTyp, e: &Exp) -> bool {
        if n.typ.fits(typ) || n.value.is_some() {
            return false;
        }
        match (typ, n.of, &strip(e).it) {
            (Nat, Some(BinOp::Sub), BinE(_, _, a, b)) => self.relate(self.term(b), "≤", self.term(a)),
            (Nat, Some(BinOp::Div), BinE(_, _, a, b)) => self.relate(self.term(b), "∣", self.term(a)),
            _ => return self.defined(fitted(&self.term(e), &word(if typ == Nat { "Nat" } else { "Int" }))),
        }
        false
    }

    fn nat(&mut self, e: &Exp) {
        let n = self.number(e);
        self.convert(&n, Nat, e);
    }

    // Values. Each says whether its last condition is that the value itself is defined.

    fn value(&mut self, e: &Exp) -> bool {
        let is_number = match &e.it {
            CvtE(..) | NumE(_) | LenE(_) | SizeE(_) | UnE(UnOp::Plus | UnOp::Minus, ..) => true,
            BinE(op, ..) => !op.is_bool(),
            _ => false,
        };
        if is_number {
            let n = self.number(e);
            return self.number_type(&e.note).is_some_and(|typ| self.convert(&n, typ, e));
        }
        match &e.it {
            VarE(_) | BoolE(_) | TextE(_) | OptE(None) => return false,
            CmpE(..) | MemE(..) | BinE(..) | UnE(..) => drop(self.condition(e, false)),
            TupE(es) | ListE(es) => self.values(es),
            // The content of a sequence that is a type of its own is the sequence.
            ProjE(e1, 0) if matches!(&e1.it, UncaseE(e2, _) if self.is_sequence(e2)) => {
                let UncaseE(e2, _) = &e1.it else { return false };
                return self.value(e2);
            }
            // What the smaller type asks for, and the larger one.
            SubE(e1, _, large) if let CaseE(op, content, _) = &e1.it => {
                let is_defined = self.value(e1);
                self.proof(op, large, content);
                return is_defined;
            }
            ProjE(e1, _) | UncaseE(e1, _) | DotE(e1, _) | OptE(Some(e1)) | LiftE(e1) | SubE(e1, ..) => {
                self.values(std::slice::from_ref(e1));
            }
            TheE(e1) => {
                self.value(e1);
                return self.defined(self.term(e1));
            }
            CatE(e1, e2) => {
                let (a, b) = (self.value(e1), self.value(e2));
                return is_empty(e1) && b || is_empty(e2) && a;
            }
            IdxE(e1, e2) => {
                self.value(e1);
                self.nat(e2);
                return self.defined(self.term(e));
            }
            SliceE(e1, e2, e3) => {
                self.value(e1);
                self.nat(e2);
                self.nat(e3);
                let end = operation(self.term(e2), "+", self.term(e3));
                self.relate(end, "≤", apply(".length", &[&self.term(e1)]));
            }
            StrE(fields, _) => {
                for (_, e) in fields {
                    self.value(e);
                }
            }
            UpdE(e1, p, e2) | ExtE(e1, p, e2) => {
                self.value(e1);
                self.path(e1, p, matches!(e.it, UpdE(..)));
                self.value(e2);
            }
            CompE(e1, e2) => self.compose(e1, e2),
            CallE(x, args) => return self.call(e, x, args),
            IterE(e1, ite) => return self.iteration(e, e1, ite),
            CaseE(op, e1, _) => return self.case(op, &e.note, e1),
            CvtE(..) | NumE(_) | LenE(_) | SizeE(_) => unreachable!(),
        }
        false
    }

    pub fn values(&mut self, es: &[Exp]) {
        for e in es {
            self.value(e);
        }
    }

    fn is_sequence(&self, e: &Exp) -> bool {
        let t = self.lang.types.reduce(&e.note);
        t.is_ok_and(|t| self.lang.types.is_own(&t).is_some_and(|own| own.read.is_none()))
    }

    /// The last place of a path has to be there where it is replaced, and every other one where it is.
    fn path(&mut self, whole: &Exp, p: &Path, last: bool) {
        let length = |c: &Self, p: &Path| apply(".length", &[&c.at(c.term(whole), p)]);
        match &p.it {
            RootP => {}
            DotP(p1, _) => self.path(whole, p1, false),
            IdxP(p1, i) => {
                self.path(whole, p1, false);
                self.nat(i);
                if last {
                    self.relate(self.term(i), "<", length(self, p1));
                } else {
                    self.defined(self.at(self.term(whole), p));
                }
            }
            SliceP(p1, i, n) => {
                self.path(whole, p1, false);
                self.nat(i);
                self.nat(n);
                let end = operation(self.term(i), "+", self.term(n));
                self.relate(end, "≤", length(self, p1));
            }
        }
    }

    /// `e1 +++ e2`: an optional field can only be set where the other has none.
    fn compose(&mut self, e1: &Exp, e2: &Exp) {
        let (fields, other) = match (&e1.it, &e2.it) {
            (StrE(fields, _), _) => (fields, e2),
            (_, StrE(fields, _)) => (fields, e1),
            _ => return self.values(&[e1.clone(), e2.clone()]),
        };
        self.value(other);
        for (a, e) in fields.iter().filter(|(_, e)| !is_empty(e)) {
            self.value(e);
            if self.is_option(&e.note) {
                let old = apply(&format!(".{}", names::atom(a)), &[&self.term(other)]);
                self.relate(old, "=", word("none"));
            }
        }
    }

    fn call(&mut self, e: &Exp, x: &Id, args: &[Arg]) -> bool {
        if self.lang.choices.contains(&x.it) {
            return false;
        }
        let args = self.lang.with_extra(&x.it, args).unwrap_or_else(|_| args.to_vec());
        for a in &args {
            if let ExpA(e) = &a.it {
                self.value(e);
            }
        }
        let kind = self.lang.funs.borrow().get(&x.it).copied();
        match kind {
            Some(Fun::Partial) => return self.defined(self.term(e)),
            Some(Fun::Graph) => {
                let term = self.term(e);
                let says = term.join(" ");
                if self.known.insert(says.clone()) {
                    self.add(Kind::Holds, term, says);
                }
            }
            _ => {}
        }
        false
    }

    /// A value with a case: of one of Lean's own types, a number that has to fit.
    fn case(&mut self, op: &Mixop, typ: &Typ, content: &Exp) -> bool {
        let Ok(r) = self.lang.types.reduce(typ) else { return false };
        let Some(own) = self.lang.types.is_own(&r) else {
            self.value(content);
            self.proof(op, &r, content);
            return false;
        };
        let content = if let TupE(es) = &content.it { &es[0] } else { content };
        if own.make.is_none() {
            return self.value(content);
        }
        let VarT(_, args) = &r.it else { return false };
        for a in args {
            if let ExpA(e) = &a.it {
                self.number(e);
            }
        }
        let (term, fits) = self.own_case(content, &r, &self.elements);
        match &strip(content).it {
            // It is a value of the type itself.
            ProjE(e1, 0) if fits && arguments_of(&term, "wrapped").is_none() => {
                return if let UncaseE(e2, _) = &e1.it { self.value(e2) } else { false };
            }
            _ => drop(self.number(content)),
        }
        if fits {
            return false;
        }
        let n = self.number(content);
        self.convert(&n, if own.lean == "sN" { Int } else { Nat }, content);
        self.defined(term)
    }

    /// What a case with a condition needs: that it holds of what the type depends on and of the content.
    fn proof(&mut self, op: &Mixop, typ: &Typ, content: &Exp) {
        let Ok(r) = self.lang.types.reduce(typ) else { return };
        let Ok((v, s)) = self.lang.types.variant(&r) else { return };
        let Some(case) = v.cases.iter().find(|c| c.op.same(op)).filter(|c| c.has_proof()) else { return };
        let given = v.params.iter().filter_map(|p| match &p.it {
            ExpP(x, t) => Some(s.exp(&var(&x.it, t))),
            _ => None,
        });
        let parts = components(content);
        let all: Vec<Exp> = given.chain(parts).collect();
        let term = self.applied(&format!("{}.{}_ok", v.lean, case.lean), &all);
        let says = term.join(" ");
        self.add(Kind::Holds, term, says);
    }

    // Iterations.

    fn iteration(&mut self, whole: &Exp, e: &Exp, ite: &IterExp) -> bool {
        if let Some(source) = ranged_in(e, ite) {
            let is_new = self.value(&source);
            let xs = self.term(&source);
            self.length(&xs, &ite.iter);
            if let Some(it) = lost(e) {
                self.add(
                    Kind::Holds,
                    unknown("length"),
                    format!("the length of {it} under another iteration"),
                );
            }
            if let IterE(_, inner) = &e.it
                && let Iter::ListN(n, _) = &inner.iter
            {
                self.nat(n);
                let term = operation(apply(".length", &[&element_of(&xs)]), "=", self.term(n));
                let says = term.join(" ");
                let kind = Kind::Sign("=");
                self.put_each(xs, vec![Premise { kind, term, each: vec![] }], says);
            }
            return is_new;
        }
        if ite.vars.is_empty() && index(ite).is_none() {
            self.value(e);
            if let Iter::ListN(n, _) = &ite.iter {
                self.nat(n);
            }
            return false;
        }
        self.sources(ite);
        let mut inner = self.inner(ite);
        inner.value(e);
        !inner.all.is_empty() && self.defined(self.term(whole))
    }

    /// What the kind of an iteration says of the length of its sequence.
    fn length(&mut self, xs: &Term, it: &Iter) {
        match it {
            Iter::ListN(n, _) => {
                self.nat(n);
                let (length, n) = (apply(".length", &[xs]), self.term(n));
                if n != length {
                    self.relate(length, "=", n);
                }
            }
            Iter::List1 => self.relate(xs.clone(), "≠", sequence(vec![])),
            _ => {}
        }
    }

    /// That both sequences have one length, or that both values are there or not.
    fn as_long(&mut self, xs: &Term, ys: &Term, ite: &IterExp) {
        let measure = if matches!(ite.iter, Iter::Opt) { ".isSome" } else { ".length" };
        self.relate(apply(measure, &[xs]), "=", apply(measure, &[ys]));
    }

    /// The sequences of an iteration are of one length, which it may name.
    fn sources(&mut self, ite: &IterExp) {
        for (_, source) in &ite.vars {
            self.value(source);
        }
        let all: Vec<Term> = ite.vars.iter().map(|(_, source)| self.term(source)).collect();
        let Some((first, rest)) = all.split_first() else {
            if let Iter::ListN(n, _) = &ite.iter {
                self.nat(n);
            }
            return;
        };
        self.length(first, &ite.iter);
        rest.iter().for_each(|other| self.as_long(first, other, ite));
    }

    // Premises.

    /// A condition that the source writes, with its sign, or none if it is that a host function gives a value. Everything in it has to be
    /// defined, whatever its parts say.
    fn condition(&mut self, e: &Exp, whole: bool) -> (&'static str, Term) {
        match &e.it {
            UnE(UnOp::Not, _, e1) => {
                self.condition(e1, false);
                ("¬", self.term(e))
            }
            BinE(op, _, e1, e2) if op.is_bool() => {
                let whole = whole && *op == BinOp::And;
                let (_, a) = self.condition(e1, whole);
                let (_, b) = self.condition(e2, whole);
                (sign_of(*op), operation(a, sign_of(*op), b))
            }
            CmpE(op, _, e1, e2) => {
                if self.number_type(&e1.note).is_some() {
                    self.number(e1);
                    self.number(e2);
                } else {
                    // `x = y` for the `x` that a partial term gives is one condition: that the term gives `y`.
                    let first = self.value(e1);
                    let at = self.all.len();
                    let second = self.value(e2);
                    if *op == CmpOp::Eq && whole && (first || second) {
                        // It is not known for what comes after it.
                        let c = self.all.remove(if first { at - 1 } else { self.all.len() - 1 });
                        self.known.remove(&c.says);
                        let other = self.term(if first { e2 } else { e1 });
                        return ("=", operation(c.premise.term, "=", apply("some", &[&other])));
                    }
                }
                (comparison(*op), self.term(e))
            }
            MemE(e1, e2) => {
                if let CallE(f, args) = &e2.it
                    && self.is_host(&f.it)
                {
                    for a in args {
                        if let ExpA(e) = &a.it {
                            self.value(e);
                        }
                    }
                    self.value(e1);
                    return ("", self.term(e));
                }
                self.value(e2);
                self.value(e1);
                ("∈", self.term(e))
            }
            BoolE(_) => ("", self.term(e)),
            _ => {
                self.value(e);
                ("=", self.condition_in(e, &self.elements))
            }
        }
    }

    pub fn premise(&mut self, p: &Prem) {
        match &p.it {
            IfPr(e) => match &e.it {
                BinE(BinOp::And, _, e1, e2) => {
                    [e1, e2].into_iter().for_each(|e| self.premise(&ph(IfPr(e.clone()), p.at)));
                }
                BoolE(true) => {}
                _ => {
                    let (sign, term) = self.condition(e, true);
                    let says = term.join(" ");
                    self.add(if sign.is_empty() { Kind::Holds } else { Kind::Sign(sign) }, term, says);
                }
            },
            LetPr(_, e1, e2) => {
                let e = exp(CmpE(CmpOp::Eq, OpTyp::Bool, e1.clone(), e2.clone()), p.at, ph(BoolT, p.at));
                self.premise(&ph(IfPr(e), p.at));
            }
            RulePr(x, _, _, e) => {
                let es = components(e);
                self.values(&es);
                let term = self.applied(&format!("Spec.{}", names::def(&x.it)), &es);
                let says = term.join(" ");
                self.add(Kind::Holds, term, says);
            }
            // What it negates is a condition of its own, `otherwise`.
            ElsePr => {}
            IterPr(p1, ite) => {
                self.sources(ite);
                let mut inner = self.inner(ite);
                inner.premise(p1);
                let mut each: Vec<Premise> = inner.premises().cloned().collect();
                let says = spectec::print::prem(p);
                let over = self.over(ite, &self.elements);
                // A relation that is being defined cannot stand under `∃`, so what it needs to be defined is a condition of its
                // own, and then it holds of every value that is given a name.
                if is_relation(p1) && each.len() > 1 {
                    let last = each.split_off(each.len() - 1);
                    self.put_each(over.clone(), each.clone(), format!("defined {says}"));
                    each.retain(|p| p.kind == Kind::Defined);
                    each.iter_mut().for_each(|p| p.kind = Kind::Where);
                    each.extend(last);
                }
                self.put_each(over, each, says);
            }
        }
    }

    /// `otherwise`: that the proposition with this name does not hold of what the rule is chosen by.
    pub fn otherwise(&mut self, before: &str, inputs: &[Exp]) {
        self.denied(self.applied(before, inputs));
    }

    /// `otherwise`, with what does not hold.
    pub fn denied(&mut self, term: Term) {
        self.add(Kind::Sign("¬"), sign_before("¬", term), "otherwise".into());
    }

    fn typ(&mut self, t: &Typ) {
        match &t.it {
            VarT(_, args) => {
                for a in args {
                    match &a.it {
                        ExpA(e) => self.values(std::slice::from_ref(e)),
                        TypA(t) => self.typ(t),
                        _ => {}
                    }
                }
            }
            IterT(t1, _) => self.typ(t1),
            TupT(xts) => xts.iter().for_each(|(_, t)| self.typ(t)),
            _ => {}
        }
    }
}

/// `whole[i : n]`
fn slice(whole: &Term, i: &Term, n: &Term) -> Term {
    apply("take", &[&apply("drop", &[whole, i]), n])
}

/// `whole` with what the path leads to replaced by what `new` makes of it: each part of the path is a change of what is there.
fn changed(whole: Term, path: &[&Path], term: &dyn Fn(&Exp) -> Term, new: &dyn Fn(Term) -> Term) -> Term {
    let Some((first, rest)) = path.split_first() else { return new(whole) };
    let inside = |part: Term| changed(part, rest, term, new);
    match &first.it {
        RootP => whole,
        DotP(_, a) => {
            let part = apply(&format!(".{}", names::atom(a)), &[&whole]);
            record(whole, "with", vec![(names::atom(a), inside(part))])
        }
        IdxP(_, i) => {
            let i = term(i);
            apply("set", &[&whole, &i, &inside(apply("at", &[&whole, &i]))])
        }
        SliceP(_, i, n) => {
            let (i, n) = (term(i), term(n));
            let after = apply("drop", &[&whole, &operation(i.clone(), "+", n.clone())]);
            joined(joined(apply("take", &[&whole, &i]), inside(slice(&whole, &i, &n))), after)
        }
    }
}

/// Those of the sequences whose elements a premise is about. An element can be made of one of another sequence, which the premise is
/// not about then, unless it is what says that the element is defined.
fn used(all: &[Term], premise: &Premise) -> Vec<Term> {
    let elements: Vec<Term> = all.iter().map(element_of).collect();
    let mut order: Vec<usize> = (0..all.len()).collect();
    order.sort_by_key(|i| std::cmp::Reverse(elements[*i].len()));
    let (mut left, mut is_used) = (premise.clone(), vec![false; all.len()]);
    for i in order {
        is_used[i] = left.has(&elements[i]);
        if premise.kind != Kind::Defined || elements[i] != value(&premise.term) {
            left = left.without(&elements[i]);
        }
    }
    all.iter().zip(is_used).filter(|(_, is_used)| *is_used).map(|(xs, _)| xs.clone()).collect()
}

/// Whether nothing is in a sequence or an optional value that is written out.
fn is_empty(e: &Exp) -> bool {
    matches!(&e.it, ListE(es) if es.is_empty()) || matches!(e.it, OptE(None))
}

fn comparison(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "=",
        CmpOp::Ne => "≠",
        CmpOp::Lt => "<",
        CmpOp::Gt => ">",
        CmpOp::Le => "≤",
        CmpOp::Ge => "≥",
    }
}

fn sign_of(op: BinOp) -> &'static str {
    match op {
        BinOp::And => "∧",
        BinOp::Or => "∨",
        BinOp::Impl => "→",
        BinOp::Equiv => "↔",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Pow => "^",
    }
}

fn is_relation(p: &Prem) -> bool {
    match &p.it {
        RulePr(..) => true,
        IterPr(p1, _) => is_relation(p1),
        _ => false,
    }
}
