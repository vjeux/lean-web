//! Whether the generated text says what the source says. Examples hold most functions to the source; relations and grammars do not
//! compute, so for them this is what sees a mistake of the generator:
//!
//! - every definition is there, and every rule, clause and production has its constructor;
//! - each proposition is over values of the types that the source says;
//! - each constructor says exactly what its rule does: the same premises, the same conclusion, and variables of the same types.
//!   `conditions` works this out from the source, `constructors` reads it from the text, and both write it as `terms`;
//! - what `otherwise` negates has every rule before it whose left side can be the same;
//! - a clause that has a constructor for each case of a variable has them all.
//!
//! The functions that are propositions have it checked for each of their clauses. Of the other functions, and of types, it only sees
//! that they are there.
//!
//! `noticed` measures this check: it changes every constructor in one place at a time, at every word (`changes`), and counts the
//! changes that `missing` does not see.
//!
//! What both sides share, so that a mistake in it would go unseen: the reader of the source; the names of things (`names`); how types
//! reduce (`types`); how a rule is taken into its parts, and which of them it is chosen by (`con::components`, `rel::inputs`); which
//! variables are read from values of Lean's own types (`con::contents`, `gram::read`); and `Lang`, which knows the functions that are
//! partial or propositions, and the arguments that some of them get besides their own.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow};
use spectec::il::*;
use spectec::subst::Subst;

use super::changes::{Of, changes};
use super::con::{Contents, components, contents};
use super::conditions::Conditions;
use super::constructors::{self, Said, name_of};
use super::decl::members;
use super::exp::{Fun, Lang};
use super::gram::{self, Letter};
use super::hand::{self, Status};
use super::names;
use super::terms::{Premise, REST, Term, VALUE, call, joined, string_of, value_of, word};
use super::types::{Types, Variant};
use crate::source::Source;

/// Something that is defined in the text: the rest of its first line if it is a proposition, and the text of each constructor.
#[derive(Default)]
struct Defined {
    proposition: Option<String>,
    constructors: Vec<String>,
}

/// Everything that is defined in the text.
fn defined(text: &str) -> BTreeMap<&str, Defined> {
    const WORDS: &[&str] = &["def ", "abbrev ", "structure ", "inductive ", "opaque ", "@[reducible] def "];
    let mut there: BTreeMap<&str, Defined> = BTreeMap::new();
    let mut last = "";
    for line in text.lines() {
        let constructors = &mut there.entry(last).or_default().constructors;
        if line.starts_with("  | ") {
            constructors.push(String::new());
        }
        if line.starts_with("  ")
            && let Some(constructor) = constructors.last_mut()
        {
            constructor.push_str(line);
            constructor.push('\n');
        }
        let rest = WORDS.iter().find_map(|word| line.strip_prefix(word));
        // What the semantics leaves open is a field.
        let field = || line.strip_prefix("  ").filter(|line| line.contains(" : "));
        if let Some(name) = rest.or_else(field).and_then(|rest| rest.split(' ').next()) {
            let head =
                line.strip_prefix("inductive ").and_then(|l| l.strip_prefix(name)?.strip_suffix(" where"));
            let proposition = head.filter(|head| head.ends_with(" Prop")).map(str::to_string);
            there.insert(name, Defined { proposition, constructors: vec![] });
            if rest.is_some() {
                last = name;
            }
        }
    }
    there
}

/// What the source asks of a constructor.
struct Needs<'l> {
    conditions: Conditions<'l>,
    conclusion: Term,
}

impl Needs<'_> {
    fn read(&self, constructor: &str) -> Said {
        let c = &self.conditions;
        constructors::read(constructor, &c.variables(), &c.parameters(), &|f| c.is_graph(f))
    }

    /// Where the constructor does not say exactly what the source does.
    fn differences(&self, constructor: &str) -> Vec<String> {
        let said = self.read(constructor);
        let mut left: Vec<&(Premise, String)> = said.premises.iter().collect();
        let mut out = Vec::new();
        for p in self.conditions.premises() {
            match left.iter().position(|(there, _)| there == p) {
                Some(i) => drop(left.remove(i)),
                None => out.push(format!("nothing that says {p}")),
            }
        }
        out.extend(left.iter().map(|(p, text)| format!("`{text}`, {p}, which the source does not say")));
        if self.conclusion != said.conclusion {
            let (there, here) = (said.conclusion.join(" "), self.conclusion.join(" "));
            out.push(format!("the conclusion `{there}`, and not `{here}`"));
        }
        for (x, typ) in self.conditions.types() {
            match said.types.get(&x) {
                Some(there) if *there == typ => {}
                Some(there) => {
                    out.push(format!("`{x}` of the type `{}`, and not `{}`", there.join(" "), typ.join(" ")));
                }
                None => out.push(format!("no variable `{x}`")),
            }
        }
        out.extend(said.wrong);
        // What this check does not know is no agreement.
        let premises = self.conditions.premises().flat_map(|p| std::iter::once(p).chain(&p.each));
        let known = premises.map(|p| &p.term).chain([&self.conclusion]).flatten();
        out.extend(known.filter(|w| w.starts_with("«unknown")).map(|w| format!("in the source {w}")));
        out
    }
}

/// A rule, or a clause of a function that is a proposition: the parts that it is chosen by, the others, and its premises.
#[derive(Clone)]
struct Case {
    line: u32,
    quants: Vec<Param>,
    inputs: Vec<Exp>,
    outputs: Vec<Exp>,
    prems: Vec<Prem>,
}

/// Which case of its type a variable is.
type Chosen = BTreeMap<Name, usize>;

impl Case {
    fn is_otherwise(&self) -> bool {
        self.prems.iter().any(|p| matches!(p.it, ElsePr))
    }

    /// What `otherwise` negates of it. Where its own `otherwise` does not hold, another one before it applies.
    fn before(&self) -> Case {
        let prems = self.prems.iter().filter(|p| !matches!(p.it, ElsePr)).cloned().collect();
        Case { outputs: vec![], prems, ..self.clone() }
    }

    /// What it asks of this constructor of the proposition with this name.
    fn needs<'l>(&self, lang: &'l Lang, name: &str, constructor: &str) -> Needs<'l> {
        let mut numbers = Contents::new();
        self.inputs.iter().chain(&self.outputs).for_each(|e| contents(&lang.types, e, &mut numbers));
        let mut conditions = Conditions::new(lang, &[], &self.quants, numbers);
        conditions.values(&self.inputs);
        self.prems.iter().for_each(|p| conditions.premise(p));
        conditions.values(&self.outputs);
        if self.is_otherwise() {
            conditions.otherwise(&format!("{name}.before_{}", name_of(constructor)), &self.inputs);
        }
        let all: Vec<Exp> = self.inputs.iter().chain(&self.outputs).cloned().collect();
        Needs { conclusion: conditions.applied(name, &all), conditions }
    }

    /// The variables whose types have only names for their values, each with these names.
    fn named<'l>(&self, lang: &'l Lang) -> Vec<(&Id, Typ, &'l Variant)> {
        let typed =
            self.quants.iter().filter_map(|q| if let ExpP(x, t) = &q.it { Some((x, t)) } else { None });
        let types = &lang.types;
        typed.filter_map(|(x, t)| Some((x, types.reduce(t).ok()?, types.names_of(t).ok()??))).collect()
    }

    /// The cases that the constructor has in the places of variables. A clause can have a constructor for each.
    fn chosen(&self, lang: &Lang, name: &str, constructor: &str) -> Chosen {
        let needs = self.needs(lang, name, constructor);
        let said = needs.read(constructor);
        if said.conclusion.len() != needs.conclusion.len() {
            return Chosen::new();
        }
        let of = |(x, _, v): (&Id, Typ, &Variant)| {
            let place = needs.conclusion.iter().position(|w| *w == names::var(&x.it))?;
            let case = said.conclusion[place].rsplit('.').next()?;
            let is_bound = said.types.contains_key(&names::var(&x.it));
            let i = v.cases.iter().position(|c| c.lean == case).filter(|_| !is_bound)?;
            Some((x.it.clone(), i))
        };
        self.named(lang).into_iter().filter_map(of).collect()
    }

    /// The same with these cases for variables.
    fn with(&self, lang: &Lang, chosen: &Chosen) -> Case {
        let mut s = Subst::default();
        for (x, t, v) in self.named(lang) {
            if let Some(case) = chosen.get(&x.it).map(|i| &v.cases[*i]) {
                let nothing = exp(TupE(vec![]), x.at, case.con.typ.clone());
                s.add_var(x, exp(CaseE(case.op.clone(), nothing, true), x.at, t));
            }
        }
        let is_there = |q: &&Param| !matches!(&q.it, ExpP(x, _) if chosen.contains_key(&x.it));
        Case {
            line: self.line,
            quants: self.quants.iter().filter(is_there).map(|q| s.param(q)).collect(),
            inputs: self.inputs.iter().map(|e| s.exp(e)).collect(),
            outputs: self.outputs.iter().map(|e| s.exp(e)).collect(),
            prems: s.prems(&self.prems),
        }
    }

    /// What is wrong with these constructors, which are for this rule.
    fn wrong(&self, lang: &Lang, name: &str, constructors: &[&String], each: Visit) -> Vec<String> {
        let mut out = Vec::new();
        let mut there = Vec::new();
        for c in constructors {
            let chosen = self.chosen(lang, name, c);
            let needs = self.with(lang, &chosen).needs(lang, name, c);
            each(name, &needs, c);
            let wrong = needs.differences(c);
            if !wrong.is_empty() {
                out.push(format!("{} has {}", name_of(c), wrong.join("; ")));
            }
            there.push(chosen);
        }
        // Where one has a case for a variable, others have the other cases, but for those that no value can have.
        let mut all = vec![Chosen::new()];
        let named = self.named(lang);
        for (x, _, v) in named.iter().filter(|(x, ..)| there.iter().any(|chosen| chosen.contains_key(&x.it)))
        {
            let mut next = Vec::new();
            for chosen in &all {
                for i in 0..v.cases.len() {
                    let mut chosen = chosen.clone();
                    chosen.insert(x.it.clone(), i);
                    next.push(chosen);
                }
            }
            all = next;
        }
        for chosen in all.iter().filter(|_| !there.is_empty()) {
            let is_there = there.iter().any(|some| some.iter().all(|(x, i)| chosen.get(x) == Some(i)));
            if !is_there && self.with(lang, chosen).inputs.iter().all(|e| can_be(&lang.types, e)) {
                let show = |(x, _, v): &(&Id, Typ, &Variant)| {
                    Some(format!("{} = {}", names::var(&x.it), v.cases[*chosen.get(&x.it)?].lean))
                };
                let cases: Vec<String> = named.iter().filter_map(show).collect();
                out.push(format!("no constructor for {}", cases.join(", ")));
            }
        }
        out
    }
}

/// Whether the side conditions of the cases in a value can hold.
fn can_be(types: &Types, e: &Exp) -> bool {
    let mut out = true;
    super::types::walk(e, &mut |e| {
        let CaseE(op, content, _) = &e.it else { return };
        let Ok(t) = types.reduce(&e.note) else { return };
        let Ok((v, mut s)) = types.variant(&t) else { return };
        let Some(case) = v.cases.iter().find(|c| c.op.same(op)) else { return };
        case.parts().iter().zip(components(content)).for_each(|((x, _), e)| s.add_var(x, e));
        for p in &case.con.prems {
            if let IfPr(e) = &p.it {
                out &= !types.reduce_exp(&s.exp(e)).is_ok_and(|e| matches!(e.it, BoolE(false)));
            }
        }
    });
    out
}

/// What gets a constructor, with the name of what it is one of and what the source asks of it.
type Visit<'a> = &'a mut dyn FnMut(&str, &Needs, &str);

/// What the comparison noticed of constructors with one change each.
#[derive(Default)]
pub struct Noticed {
    pub constructors: usize,
    /// How many words no change is about.
    pub untouched: usize,
    /// How many changes of each kind there were, and how many of them it did not notice.
    pub of: BTreeMap<Of, (usize, usize)>,
    /// The ones that it did not notice.
    pub not: Vec<(Of, String)>,
}

impl Noticed {
    /// This and what was noticed of other constructors.
    fn add(&mut self, other: Noticed) {
        self.constructors += other.constructors;
        self.untouched += other.untouched;
        for (of, (all, missed)) in other.of {
            let n = self.of.entry(of).or_default();
            *n = (n.0 + all, n.1 + missed);
        }
        self.not.extend(other.not);
    }

    fn try_changes(&mut self, name: &str, needs: &Needs, constructor: &str) {
        self.constructors += 1;
        let names = needs.read(constructor).names;
        let variables = needs.conditions.variables();
        let is_same = |x: &str, y: &str| names.get(x).is_some_and(|of| names.get(y) == Some(of));
        let changes = changes(constructor, &is_same, &variables);
        self.untouched += changes.untouched;
        for c in changes.all {
            let n = self.of.entry(c.of).or_default();
            n.0 += 1;
            if needs.differences(&c.text).is_empty() {
                n.1 += 1;
                self.not.push((c.of, format!("{} of {name}: {}", name_of(constructor), c.what)));
            }
        }
    }
}

/// An element of a sequence, or any number of elements of some type.
enum Part {
    One(Exp),
    Any(Typ),
}

fn sequence(e: &Exp) -> Vec<Part> {
    let element = |t: &Typ| if let IterT(t1, _) = &t.it { t1.clone() } else { t.clone() };
    match &e.it {
        ListE(es) => es.iter().cloned().map(Part::One).collect(),
        CatE(e1, e2) => sequence(e1).into_iter().chain(sequence(e2)).collect(),
        // `val*` among instructions has values only.
        IterE(e1, _) => match &e1.it {
            SubE(_, small, _) => vec![Part::Any(small.clone())],
            _ => vec![Part::Any(e1.note.clone())],
        },
        SubE(e1, ..) => sequence(e1),
        _ => vec![Part::Any(element(&e.note))],
    }
}

/// Whether something can be both. The generator has a function of its own for this (`rel::apart`); the two have to agree, since a
/// rule that is left out of what `otherwise` negates would let a later one apply where it does not.
fn can_be_both(types: &Types, a: &Exp, b: &Exp) -> bool {
    // Whether a value of the type can be this case.
    let has = |t: &Typ, e: &Exp| match (&e.it, types.reduce(t).and_then(|t| Ok(types.variant(&t)?.0))) {
        (CaseE(op, ..), Ok(v)) => v.cases.iter().any(|c| c.op.same(op)),
        _ => true,
    };
    match (&a.it, &b.it) {
        (SubE(a1, ..), _) if matches!(a1.it, CaseE(..)) => can_be_both(types, a1, b),
        (_, SubE(b1, ..)) if matches!(b1.it, CaseE(..)) => can_be_both(types, a, b1),
        (SubE(_, small, _), CaseE(..)) => has(small, b),
        (CaseE(..), SubE(_, small, _)) => has(small, a),
        (CaseE(o1, a1, _), CaseE(o2, b1, _)) => o1.same(o2) && can_be_both(types, a1, b1),
        (TupE(xs), TupE(ys)) => xs.iter().zip(ys).all(|(x, y)| can_be_both(types, x, y)),
        (OptE(x), OptE(y)) => match (x, y) {
            (Some(x), Some(y)) => can_be_both(types, x, y),
            (None, None) => true,
            _ => false,
        },
        (ListE(_) | CatE(..), ListE(_) | CatE(..)) => {
            let (xs, ys) = (sequence(a), sequence(b));
            let known = |parts: &[Part]| -> Vec<Exp> {
                parts
                    .iter()
                    .filter_map(|p| if let Part::One(e) = p { Some(e.clone()) } else { None })
                    .collect()
            };
            let (all_x, all_y) = (known(&xs), known(&ys));
            if all_x.len() == xs.len() && all_y.len() == ys.len() {
                return xs.len() == ys.len()
                    && all_x.iter().zip(&all_y).all(|(x, y)| can_be_both(types, x, y));
            }
            // One that is known has to be somewhere in the other.
            let somewhere = |x: &Exp, parts: &[Part]| {
                parts.iter().any(|p| match p {
                    Part::One(y) => can_be_both(types, x, y),
                    Part::Any(t) => has(t, x),
                })
            };
            all_x.iter().all(|x| somewhere(x, &ys))
                && all_y.iter().all(|y| somewhere(y, &xs))
                && (all_x.len() < xs.len() || all_y.len() <= xs.len())
                && (all_y.len() < ys.len() || all_x.len() <= ys.len())
        }
        _ => true,
    }
}

/// What a production asks for, as the constructor with this name. It has the grammars and the values that the grammar is given, the string, and the value, unless
/// every value is `()`. With `before`, the name of a later one that is only for what none before it derives, it says of a string without a value that this one
/// derives it.
fn production<'l>(
    lang: &'l Lang,
    g: &Grammar,
    p: &Prod,
    (constructor, before): (&str, Option<&str>),
    alternatives: &mut Alternatives,
) -> Needs<'l> {
    let p = &gram::implicit(p, g.typ);
    let mut numbers = Contents::new();
    gram::read(&lang.types, &p.sym, g.format, &mut numbers);
    let conditions = Conditions::new(lang, g.params, &p.quants, numbers);
    let mut conditions = conditions.of_grammar(g.format, &g.name, alternatives);
    let string = conditions.symbol(&p.sym, None);
    p.prems.iter().for_each(|p| conditions.premise(p));
    let value = if gram::is_unit(g.typ) || before.is_some() { &[] } else { std::slice::from_ref(&p.exp) };
    conditions.values(value);
    alternatives.clone_from(&conditions.alternatives);
    let value = value.iter().map(|e| conditions.term(e)).collect();
    if let Some(later) = before {
        return Needs { conclusion: g.holds(&g.before(later), string, value), conditions };
    }
    if gram::is_otherwise(p) {
        conditions.denied(g.holds(&g.before(constructor), string.clone(), vec![]));
    }
    Needs { conclusion: g.holds(&g.name, string, value), conditions }
}

/// The propositions for alternatives inside of a grammar's symbols.
type Alternatives = Vec<(String, Vec<Sym>)>;

/// A grammar, with its name in Lean.
struct Grammar<'a> {
    name: String,
    id: &'a Id,
    format: Letter,
    params: &'a [Param],
    typ: &'a Typ,
}

impl Grammar<'_> {
    /// That a proposition with the parameters of this one holds of a string and a value, if there is one.
    fn holds(&self, name: &str, string: Term, value: Vec<Term>) -> Term {
        let grammar = |p: &Param| if let GramP(x, ..) = &p.it { Some(names::def(&x.it)) } else { None };
        let of = |p: &Param| if let ExpP(x, _) = &p.it { Some(names::var(&x.it)) } else { None };
        let given = self.params.iter().filter_map(grammar).chain(self.params.iter().filter_map(of));
        call(word(name), given.map(|x| word(&x)).chain([string]).chain(value).collect())
    }

    /// The name of the proposition that a production before the one with this name derives something.
    fn before(&self, constructor: &str) -> String {
        format!("{}.before_{constructor}", self.name)
    }

    /// The equations that say what one phrase stands for, or those for several.
    fn equations<'d>(&self, d: &'d DefK, several: bool) -> Vec<&'d Abbrev> {
        let GramD(.., abbrevs) = d else { return vec![] };
        abbrevs.iter().filter(|a| gram::is_several(self.id, a) == several).collect()
    }

    /// What an equation asks for: that what is on its right side is derived, for what is on its left side to be.
    fn equation<'l>(&self, lang: &'l Lang, a: &Abbrev, alternatives: &mut Alternatives) -> Needs<'l> {
        let mut numbers = Contents::new();
        gram::read(&lang.types, &a.left, self.format, &mut numbers);
        gram::read(&lang.types, &a.right, self.format, &mut numbers);
        let conditions = Conditions::new(lang, self.params, &a.quants, numbers);
        let mut conditions = conditions.of_grammar(self.format, &self.name, alternatives);
        let left = conditions.symbol(&a.left, None);
        a.prems.iter().for_each(|p| conditions.premise(p));
        conditions.is_right = true;
        let right = conditions.symbol(&a.right, None);
        alternatives.clone_from(&conditions.alternatives);
        let is_several = gram::is_several(self.id, a);
        let value = if gram::is_unit(self.typ) && !is_several { vec![] } else { vec![word(VALUE)] };
        let (name, of, left, right) = if is_several {
            let many = format!("{}.many", self.name);
            (many.clone(), many, joined(left, word(REST)), joined(right, word(REST)))
        } else {
            (
                self.name.clone(),
                gram::expansion(&self.id.it).map_or(self.name.clone(), |x| format!("Spec.{x}")),
                left,
                right,
            )
        };
        conditions.holds(self.holds(&of, right, value.clone()));
        Needs { conclusion: self.holds(&name, left, value), conditions }
    }

    /// What the two constructors for any number of phrases ask for.
    fn sequences<'l>(&self, lang: &'l Lang) -> [Needs<'l>; 2] {
        let empty = || Conditions::new(lang, self.params, &[], Contents::new());
        let many = format!("{}.many", self.name);
        let nothing = super::terms::sequence(vec![]);
        let nil =
            Needs { conclusion: self.holds(&many, nothing.clone(), vec![nothing]), conditions: empty() };
        let (first, rest) = (string_of(&self.name, 1), string_of(&many, 2));
        let mut conditions = empty();
        conditions.holds(self.holds(&self.name, first.clone(), vec![value_of(1)]));
        conditions.holds(self.holds(&many, rest.clone(), vec![value_of(2)]));
        let values = joined(super::terms::sequence(vec![value_of(1)]), value_of(2));
        [nil, Needs { conclusion: self.holds(&many, joined(first, rest), vec![values]), conditions }]
    }

    /// The grammar as `d` has it, or what the proposition with this name is of: any number of its phrases, or alternatives, which
    /// have no parameters and no value.
    fn of(&self, d: &DefK, name: &str) -> DefK {
        let GramD(x, params, typ, ..) = d else { return HintD(HintSort::Gram, self.id.clone(), vec![]) };
        let unit = || ph(TupT(vec![]), NO_REGION);
        let (params, typ) = match name.strip_prefix(&self.name) {
            Some("") => (params.clone(), typ.clone()),
            Some(".many") => (params.clone(), ph(IterT(typ.clone(), Iter::List), NO_REGION)),
            Some(rest) if rest.starts_with(".before_") => (params.clone(), unit()),
            _ => (vec![], unit()),
        };
        GramD(x.clone(), params, typ, vec![], vec![])
    }

    /// What an alternative inside of a symbol asks for.
    fn alternative<'l>(&self, lang: &'l Lang, name: &str, g: &Sym) -> Needs<'l> {
        let conditions = Conditions::new(lang, &[], &[], Contents::new());
        let mut conditions = conditions.of_grammar(self.format, &self.name, &[]);
        let string = conditions.symbol(g, None);
        Needs { conclusion: call(word(name), vec![string]), conditions }
    }
}

/// Where a proposition is over something else than the source says. `head` is the text after its name.
fn over(lang: &Lang, d: &DefK, head: &str) -> Vec<String> {
    let letter = match d {
        GramD(x, ..) if lang.letter(&x.it) == Letter::Token => ph(TextT, NO_REGION),
        GramD(x, ..) if lang.letter(&x.it) == Letter::Char => {
            ph(VarT(id("char", NO_REGION), vec![]), NO_REGION)
        }
        _ => ph(VarT(id("byte", NO_REGION), vec![]), NO_REGION),
    };
    let letters = ph(IterT(letter, Iter::List), NO_REGION);
    let value = |t: &Typ| (!matches!(&t.it, TupT(xts) if xts.is_empty())).then(|| t.clone());
    let (given, types): (&[Param], Vec<Typ>) = match d {
        RelD(_, _, _, typ, _) => (
            &[],
            if let TupT(xts) = &typ.it {
                xts.iter().map(|(_, t)| t.clone()).collect()
            } else {
                vec![typ.clone()]
            },
        ),
        DecD(_, params, typ, _) => (params, vec![typ.clone()]),
        GramD(_, params, typ, ..) => (params, [letters.clone()].into_iter().chain(value(typ)).collect()),
        _ => return vec![],
    };
    let source = Conditions::new(lang, given, &[], Contents::new());
    let grammars = given
        .iter()
        .filter_map(|p| if let GramP(_, _, t) = &p.it { Some([letters.clone(), t.clone()]) } else { None });
    let values = given.iter().filter_map(|p| if let ExpP(_, t) = &p.it { Some(t.clone()) } else { None });
    let all = grammars.flatten().chain(values).chain(types);
    let all: Vec<Term> = all.map(|t| source.type_term(&t)).collect();
    let there = constructors::arguments(head, &source.parameters());
    if there == all {
        return vec![];
    }
    let show = |all: &[Term]| all.iter().map(|t| t.join(" ")).collect::<Vec<_>>().join(", ");
    vec![format!("over {}, and not {}", show(&there), show(&all))]
}

/// The cases of a definition that is a proposition.
fn cases(d: &Def) -> Vec<Case> {
    match &d.it {
        RelD(_, _, op, _, rules) => {
            let case = |r: &'_ Rule| {
                let mut inputs = components(&r.exp);
                let outputs = inputs.split_off(super::rel::inputs(op, inputs.len()));
                (r.at.left.line, inputs, outputs)
            };
            let all = rules.iter().map(|r| (case(r), r));
            all.map(|((line, inputs, outputs), r)| Case {
                line,
                quants: r.quants.clone(),
                inputs,
                outputs,
                prems: r.prems.clone(),
            })
            .collect()
        }
        DecD(_, _, _, clauses) => clauses
            .iter()
            .map(|c| {
                let of = |a: &Arg| if let ExpA(e) = &a.it { Some(e.clone()) } else { None };
                let inputs = c.args.iter().filter_map(of).collect();
                Case {
                    line: c.at.left.line,
                    quants: c.quants.clone(),
                    inputs,
                    outputs: vec![c.exp.clone()],
                    prems: c.prems.clone(),
                }
            })
            .collect(),
        _ => vec![],
    }
}

/// What is wrong with the proposition behind the `otherwise` of `cases[i]`, whose constructor is `constructor`. The cases have the
/// constructors with the names that `is` finds.
fn before(
    lang: &Lang,
    there: &BTreeMap<&str, Defined>,
    name: &str,
    (cases, i): (&[Case], usize),
    constructor: &str,
    is: &dyn Fn(usize, &str) -> bool,
    each: Visit,
) -> Vec<String> {
    let whole = name;
    let name = format!("{name}.before_{}", name_of(constructor));
    let mut out = Vec::new();
    let Some(Defined { proposition: Some(head), constructors }) = there.get(name.as_str()) else {
        out.push(format!("{name} is not there"));
        return out;
    };
    let whole = there.get(whole).and_then(|d| d.proposition.as_deref()).unwrap_or_default();
    let (mine, mut all) = (constructors::arguments(head, &[]), constructors::arguments(whole, &[]));
    all.truncate(cases[i].inputs.len());
    if mine != all {
        out.push(format!("{name} is not over what the rule is chosen by"));
    }
    for c in constructors.iter().filter(|c| !(0..i).any(|j| is(j, name_of(c)))) {
        out.push(format!("{name} has {}, which is not before it", name_of(c)));
    }
    for (j, case) in cases[..i].iter().enumerate() {
        let mine: Vec<&String> = constructors.iter().filter(|c| is(j, name_of(c))).collect();
        let both = case.inputs.iter().zip(&cases[i].inputs).all(|(a, b)| can_be_both(&lang.types, a, b));
        if both && mine.is_empty() {
            out.push(format!("{name} has nothing of line {}", case.line));
        }
        let wrong = case.before().wrong(lang, &name, &mine, each);
        out.extend(wrong.into_iter().map(|what| format!("{name}: {what}")));
    }
    out
}

/// The definitions that should be in the text and are not, and the propositions that have not a constructor for each rule or
/// production, with all that it says.
pub fn missing(source: &Source, lang: &Lang, text: &str) -> Vec<String> {
    look(source, lang, text, &mut |_, _, _| {})
}

/// What `missing` notices of single changes in the text.
#[cfg(test)]
pub fn noticed(source: &Source, lang: &Lang, text: &str) -> Noticed {
    all(noticed_of(source, lang, text, (0, 1)))
}

/// What `missing` notices of single changes in every `n`th constructor from the `first` on, each with its place among all.
fn noticed_of(source: &Source, lang: &Lang, text: &str, (first, n): (usize, usize)) -> Vec<(usize, Noticed)> {
    let mut out = Vec::new();
    let mut place = 0;
    look(source, lang, text, &mut |name, needs, constructor| {
        if place % n == first {
            let mut one = Noticed::default();
            one.try_changes(name, needs, constructor);
            out.push((place, one));
        }
        place += 1;
    });
    out
}

/// What was noticed of the constructors one by one, in their order.
fn all(mut parts: Vec<(usize, Noticed)>) -> Noticed {
    parts.sort_by_key(|(place, _)| *place);
    let mut out = Noticed::default();
    parts.into_iter().for_each(|(_, one)| out.add(one));
    out
}

/// How many threads look for changes that `missing` does not notice.
const THREADS: usize = 8;

/// What `missing` notices of single changes in the text, by several threads. What is known of the language stays in one thread, so each
/// has its own from the source that `again` reads.
pub fn noticed_at_once(again: super::Again, text: &str) -> Result<Noticed> {
    let of_thread = |first: usize| {
        let source = again()?;
        let mut lang = Lang::new(&source)?;
        super::decl::written(&source, &mut lang)?;
        Ok(noticed_of(&source, &lang, text, (first, THREADS)))
    };
    let parts: Vec<Result<Vec<(usize, Noticed)>>> = std::thread::scope(|scope| {
        let start = |first: usize| {
            let thread = std::thread::Builder::new().stack_size(super::STACK);
            thread.spawn_scoped(scope, move || of_thread(first)).context("a thread")
        };
        let running: Vec<_> = (0..THREADS).map(start).collect();
        running.into_iter().map(|one| one?.join().map_err(|_| anyhow!("it panicked"))?).collect()
    });
    Ok(all(parts.into_iter().collect::<Result<Vec<_>>>()?.into_iter().flatten().collect()))
}

/// What `missing` says; `each` gets every constructor.
fn look(source: &Source, lang: &Lang, text: &str, each: Visit) -> Vec<String> {
    let there = defined(text);
    let mut out = Vec::new();
    for d in source.defs.iter().flat_map(members) {
        let path = &source.files.0[usize::from(d.at.left.file)];
        let Some(status) = hand::status(&d.it, path) else { continue };
        let name = match (&d.it, status) {
            (_, Status::LeftOut(_)) | (GramD(..), Status::NotYet(_)) | (TypD(..), Status::Replaced(_)) => {
                continue;
            }
            (TypD(x, ..), _) => names::typ(&x.it),
            (DecD(x, _, _, clauses), _) if clauses.is_empty() && super::is_open(x, &d.it) => {
                names::def(&x.it)
            }
            // It has no clauses, and what uses it would not build without it.
            (DecD(x, ..), Status::Replaced(_)) if hand::number(&x.it).is_some() => continue,
            (DecD(x, ..), Status::Replaced(_)) => format!("Spec.{}_clauses", lang.function_name(&x.it)),
            (DecD(x, ..), _) => format!("Spec.{}", lang.function_name(&x.it)),
            (RelD(x, ..) | GramD(x, ..), _) => format!("Spec.{}", names::def(&x.it)),
            _ => continue,
        };
        let mut say = |line: u32, what: String| out.push(format!("{path} line {line}: {what}"));
        let line = d.at.left.line;
        let Some(Defined { proposition, constructors }) = there.get(name.as_str()) else {
            say(line, format!("{name} is not there"));
            continue;
        };
        let Some(head) = proposition else {
            let is_graph = matches!(&d.it, DecD(x, ..) if lang.funs.borrow().get(&x.it) == Some(&Fun::Graph));
            if is_graph || matches!(d.it, RelD(..) | GramD(..)) || matches!(status, Status::Replaced(_)) {
                say(line, format!("{name} is no proposition"));
            }
            continue;
        };
        over(lang, &d.it, head).into_iter().for_each(|w| say(line, format!("{name} is {w}")));
        let count = |say: &mut dyn FnMut(u32, String), wanted: usize| {
            if constructors.len() != wanted {
                say(line, format!("{name} has {} constructors, and not {wanted}", constructors.len()));
            }
            constructors.len() == wanted
        };
        if let GramD(id, params, typ, prods, _) = &d.it {
            let g = Grammar { name: name.clone(), id, format: lang.letter(&id.it), params, typ };
            let mut alternatives = Alternatives::new();
            let (one, several) = (g.equations(&d.it, false), g.equations(&d.it, true));
            let mut all: Vec<(String, u32, Needs)> = Vec::new();
            let named = |i: usize| constructors.get(i).map_or("", |c| name_of(c));
            for (i, p) in prods.iter().enumerate() {
                let needs = production(lang, &g, p, (named(i), None), &mut alternatives);
                all.push((name.clone(), p.at.left.line, needs));
            }
            for (i, p) in prods.iter().enumerate().filter(|(_, p)| gram::is_otherwise(p)) {
                for (j, q) in prods[..i].iter().enumerate().filter(|(_, q)| gram::can_be_both(&q.sym, &p.sym))
                {
                    let needs = production(lang, &g, q, (named(j), Some(named(i))), &mut alternatives);
                    all.push((g.before(named(i)), q.at.left.line, needs));
                }
            }
            for a in one {
                all.push((name.clone(), a.at.left.line, g.equation(lang, a, &mut alternatives)));
            }
            if all.is_empty() {
                say(line, format!("{name} has no rule, so it derives nothing"));
            }
            if !several.is_empty() {
                let many = format!("{name}.many");
                all.extend(g.sequences(lang).map(|needs| (many.clone(), line, needs)));
                for a in several {
                    all.push((many.clone(), a.at.left.line, g.equation(lang, a, &mut alternatives)));
                }
            }
            for (name, gs) in alternatives {
                all.extend(gs.iter().map(|h| (name.clone(), h.at.left.line, g.alternative(lang, &name, h))));
            }
            let mut names: Vec<&String> = all.iter().map(|(name, ..)| name).collect();
            let mut seen = BTreeSet::new();
            names.retain(|name| seen.insert(*name));
            for name in names {
                let mine: Vec<&(String, u32, Needs)> = all.iter().filter(|(of, ..)| of == name).collect();
                let empty = Defined::default();
                let Defined { proposition, constructors } = there.get(name.as_str()).unwrap_or(&empty);
                let head = proposition.as_deref().unwrap_or_default();
                over(lang, &g.of(&d.it, name), head)
                    .into_iter()
                    .for_each(|w| say(line, format!("{name} is {w}")));
                if constructors.len() != mine.len() {
                    say(
                        line,
                        format!("{name} has {} constructors, and not {}", constructors.len(), mine.len()),
                    );
                    continue;
                }
                for (constructor, (_, line, needs)) in constructors.iter().zip(mine) {
                    each(name, needs, constructor);
                    let wrong = needs.differences(constructor);
                    if !wrong.is_empty() {
                        say(*line, format!("{name}: {} has {}", name_of(constructor), wrong.join("; ")));
                    }
                }
            }
            continue;
        }
        let cases = cases(d);
        let is_relation = matches!(d.it, RelD(..));
        if is_relation && !count(&mut say, cases.len()) {
            continue;
        }
        // A rule has one constructor, in their order; a clause has one, or one for each kind of value that it is for.
        let is = |i: usize, name: &str| {
            if is_relation {
                return name_of(&constructors[i]) == name;
            }
            let clause = name.strip_prefix(&format!("clause_{}", i + 1));
            clause.is_some_and(|rest| rest.is_empty() || rest.starts_with('_'))
        };
        for c in constructors.iter().filter(|c| !(0..cases.len()).any(|i| is(i, name_of(c)))) {
            say(line, format!("{name} has {}, which is of no clause", name_of(c)));
        }
        for (i, case) in cases.iter().enumerate() {
            let mine: Vec<&String> = constructors.iter().filter(|c| is(i, name_of(c))).collect();
            if mine.is_empty() {
                say(case.line, format!("{name} has no constructor for it"));
            }
            let wrong = case.wrong(lang, &name, &mine, each);
            wrong.into_iter().for_each(|what| say(case.line, format!("{name}: {what}")));
            for constructor in mine.iter().filter(|_| case.is_otherwise()) {
                let wrong = before(lang, &there, &name, (&cases, i), constructor, &is, each);
                wrong.into_iter().for_each(|what| say(case.line, what));
            }
        }
    }
    out
}
