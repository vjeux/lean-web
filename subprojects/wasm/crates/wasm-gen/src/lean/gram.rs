//! Grammars as inductive propositions: `G s v` if the string `s` stands for the value `v`, with a constructor for
//! each production. A grammar whose values are all the same, `()`, is a proposition over the string alone.
//!
//! A constructor has a variable for the string of each symbol that is a grammar. Under an iteration it is a list of
//! strings, and so is every value that is not written down: nothing is hidden behind an `∃`, under which the grammar
//! that is being defined could not stand.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, bail, ensure};
use spectec::il::*;
use spectec::subst::Subst;

use super::con::{Builder, Contents, Item, contents};
use super::exp::{Cx, Lang, Var, app, hint, identifiers, infix, operand, paren, strip};
use super::names;
use super::types::*;

/// The grammar of the instructions in the binary format, from which their rows come (`opcodes.rs`).
const INSTRUCTIONS: &str = "Binstr";

/// The grammar of the plain instructions in the text format, from which their rows come (`keywords.rs`).
const PLAIN: &str = "Tplaininstr_";

/// What the strings of a grammar are made of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Letter {
    Byte,
    Char,
    /// A token of the text format, with the characters that it is written with.
    Token,
}

impl Letter {
    /// The type of the source.
    fn name(self) -> &'static str {
        match self {
            Letter::Byte => "byte",
            Letter::Char | Letter::Token => "char",
        }
    }

    fn typ(self, at: Region) -> Typ {
        ph(VarT(id(self.name(), at), vec![]), at)
    }

    /// The type of the strings in Lean.
    pub fn strings(self) -> &'static str {
        match self {
            Letter::Byte => "List Byte",
            Letter::Char => "List Char",
            Letter::Token => "List String",
        }
    }

    /// The last letter.
    fn last(self) -> u32 {
        match self {
            Letter::Byte => 0xFF,
            Letter::Char | Letter::Token => 0x10FFFF,
        }
    }

    fn literal(self, n: u32) -> String {
        match self {
            Letter::Byte => format!("0x{n:02X}"),
            Letter::Char | Letter::Token => format!("Char.ofNat 0x{n:02X}"),
        }
    }
}

/// The name that the reader gives to the value of a production without one.
const IMPLICIT: &str = "<implicit-prod-result>";

/// The production, with what the source means by one that says no value: its value is that of its symbol, and in a grammar without
/// values what the symbol gives is no condition. The reader makes `[v]:G*` of `G*`, as the official tool does, which would be one
/// phrase and not any number of them.
pub fn implicit(p: &Prod, typ: &Typ) -> Prod {
    let mut out = p.clone();
    let AttrG(e, g) = &p.sym.it else { return out };
    if !super::types::vars(e).iter().any(|(x, _)| **x == *IMPLICIT) {
        return out;
    }
    if is_unit(typ) {
        out.sym = g.clone();
        out.quants.retain(|q| !matches!(&q.it, ExpP(x, _) if *x.it == *IMPLICIT));
    } else if !matches!(e.it, VarE(_)) {
        let all = exp(VarE(id(IMPLICIT, e.at)), e.at, typ.clone());
        out.sym = ph(AttrG(all.clone(), g.clone()), p.sym.at);
        out.exp = all;
        out.quants = vec![ph(ExpP(id(IMPLICIT, e.at), typ.clone()), e.at)];
    }
    out
}

pub struct Gram<'a> {
    pub letter: Letter,
    /// The equations, each of which says that one string stands for another.
    pub abbrevs: &'a [Abbrev],
    pub id: &'a Id,
    pub params: &'a [Param],
    pub typ: &'a Typ,
    pub prods: &'a [Prod],
}

/// A list, and the name for one of its elements.
struct Source {
    element: String,
    list: String,
}

pub fn is_unit(t: &Typ) -> bool {
    matches!(&t.it, TupT(xts) if xts.is_empty())
}

/// `∀ x y, (x, y) ∈ List.zip xs ys → body`, over the lists whose elements `body` has.
fn each(sources: &[Source], opt: bool, body: &str) -> Result<String> {
    let (pattern, all) = zipped(sources, opt, body).with_context(|| format!("{body} under an iteration"))?;
    Ok(match pattern.strip_prefix('(') {
        None => format!("∀ {pattern} ∈ {}, {body}", operand(&all, 50)),
        Some(names) => {
            let names = names.trim_end_matches(')').replace(',', "");
            format!("∀ {names}, {pattern} ∈ {} → {}", operand(&all, 50), operand(body, 25))
        }
    })
}

/// The lists whose elements a term has, as one list with a pattern for its elements.
fn zipped(sources: &[Source], opt: bool, term: &str) -> Option<(String, String)> {
    let words = identifiers(term);
    let used: Vec<&Source> = sources.iter().filter(|s| words.contains(&s.element)).collect();
    let (last, before) = used.split_last()?;
    let zip = if opt { "zip?" } else { "List.zip" };
    let all = before
        .iter()
        .rev()
        .fold(last.list.clone(), |all, s| format!("{zip} {} {}", paren(&s.list), paren(&all)));
    let names: Vec<&str> = used.iter().map(|s| s.element.as_str()).collect();
    Some((if let [x] = names[..] { x.to_string() } else { format!("({})", names.join(", ")) }, all))
}

/// The string of a symbol on the left side of an equation, or of one that was there before on the right side: the same symbol has the
/// same string. "If the same meta variable or non-terminal symbol appears multiple times in a production, then all those occurrences
/// must have the same instantiation" (`text/conventions.rst`).
#[derive(Clone, Debug)]
struct Known {
    symbol: String,
    value: Option<String>,
    /// The kinds of the iterations around it, from the outside in, and the string, or the sequence of these.
    iterations: Vec<String>,
    term: String,
}

/// The kind of an iteration.
fn kind(ite: &IterExp) -> String {
    spectec::print::iter(&ite.iter)
}

/// The kind of an iteration, with what its variables range over.
fn whole(ite: &IterExp) -> String {
    let over = |(x, e): &(Id, Exp)| format!(" {} <- {}", x.it, spectec::print::exp(e));
    kind(ite) + &ite.vars.iter().map(over).collect::<String>()
}

/// Translates the symbols of a production.
struct Symbols<'b, 'l> {
    b: &'b mut Builder<'l>,
    /// The parameters that are grammars, with the types of their values.
    local: &'b Map<(String, Typ)>,
    letter: Letter,
    /// The grammar that this is of, and the relations for its alternatives inside of a symbol.
    name: &'b str,
    alternatives: &'b mut Vec<String>,
    known: Vec<Known>,
    /// Whether this is the right side of an equation.
    is_right: bool,
}

impl<'l> Symbols<'_, 'l> {
    fn lang(&self) -> &'l Lang {
        self.b.cx.lang
    }

    /// A grammar as a proposition over a string and a value, and the type of the value.
    fn grammar(&mut self, x: &Id, args: &[Arg]) -> Result<(String, Typ)> {
        if let Some((name, t)) = self.local.get(&x.it) {
            ensure!(args.is_empty(), "arguments of the parameter {}", x.it);
            return Ok((name.clone(), t.clone()));
        }
        let g = self.lang().types.env.find_gram(x).map_err(|e| anyhow!("{e}"))?;
        let mut s = Subst::default();
        // Grammars come first, and types are found from them.
        let (mut front, mut back) = (Vec::new(), Vec::new());
        for (p, a) in g.params.iter().zip(args) {
            match (&p.it, &a.it) {
                (ExpP(x, t), ExpA(e)) => {
                    back.push(self.b.cx.exp_as(e, &s.typ(t))?);
                    s.add_var(x, e.clone());
                }
                (TypP(x), TypA(t)) => s.add_typ(x, t.clone()),
                (GramP(x, ps, _), GramA(g)) => {
                    let VarG(y, args) = &g.it else {
                        bail!("the grammar {} as an argument", spectec::print::sym(g))
                    };
                    ensure!(ps.is_empty(), "a parameter with parameters");
                    front.push(self.grammar(y, args)?.0);
                    s.add_gram(x, g.clone());
                }
                _ => bail!("an argument of the grammar {}", x.it),
            }
        }
        front.append(&mut back);
        Ok((app(&format!("Spec.{}", names::def(&x.it)), &front), s.typ(&g.typ)))
    }

    /// The type of the values of a grammar.
    fn values_of(&self, x: &Id, args: &[Arg]) -> Result<Typ> {
        if let Some((_, t)) = self.local.get(&x.it) {
            return Ok(t.clone());
        }
        let g = self.lang().types.env.find_gram(x).map_err(|e| anyhow!("{e}"))?;
        let mut s = Subst::default();
        for (p, a) in g.params.iter().zip(args) {
            match (&p.it, &a.it) {
                (ExpP(x, _), ExpA(e)) => s.add_var(x, e.clone()),
                (TypP(x), TypA(t)) => s.add_typ(x, t.clone()),
                (GramP(x, ..), GramA(g)) => s.add_gram(x, g.clone()),
                _ => bail!("an argument of the grammar {}", x.it),
            }
        }
        Ok(s.typ(&g.typ))
    }

    /// The type of the values of a symbol.
    fn typ(&mut self, g: &Sym) -> Result<Typ> {
        Ok(match &g.it {
            VarG(x, args) => self.values_of(x, args)?,
            NumG(_) | RangeG(..) => nat_t(g.at),
            IterG(g1, ite) => {
                let mut b = Builder { cx: self.b.cx.inner(), items: vec![] };
                self.elements(ite, &mut b.cx)?;
                let t = self.with(&mut b).typ(g1)?;
                sequence(&t, if matches!(ite.iter, Iter::Opt) { Iter::Opt } else { Iter::List })
            }
            AttrG(_, g1) => self.typ(g1)?,
            EpsG | SeqG(_) | TextG(_) | AltG(_) => unit_t(g.at),
        })
    }

    /// The same for what is said of each element.
    fn with<'c>(&'c mut self, b: &'c mut Builder<'l>) -> Symbols<'c, 'l> {
        Symbols {
            b,
            local: self.local,
            letter: self.letter,
            name: self.name,
            alternatives: self.alternatives,
            known: vec![],
            is_right: self.is_right,
        }
    }

    /// The string of a symbol that is known, on the right side of an equation.
    fn again(&self, symbol: &str, value: Option<&str>) -> Result<Option<String>> {
        if !self.is_right {
            return Ok(None);
        }
        let all = || self.known.iter().filter(|k| k.symbol == symbol && k.iterations.is_empty());
        // With a value it is the one that has it.
        let found: Vec<&Known> = all().filter(|k| value.is_none() || k.value.as_deref() == value).collect();
        ensure!(found.len() == 1 || all().count() == 0, "which {symbol} is meant");
        Ok(found.first().map(|k| k.term.clone()))
    }

    fn know(&mut self, symbol: String, value: Option<String>, term: &str) {
        self.known.push(Known { symbol, value, iterations: vec![], term: term.to_string() });
    }

    /// Alternatives inside of a symbol: a relation of their own, with a constructor for each.
    fn alternatives(&mut self, gs: &[Sym]) -> Result<String> {
        ensure!(
            self.local.is_empty() && self.letter == Letter::Char,
            "alternatives in a grammar with parameters"
        );
        let name = format!("{}.or{}", self.name, self.alternatives.len() + 1);
        let at = self.alternatives.len();
        self.alternatives.push(String::new());
        let mut out =
            format!("/-- Alternatives in `{}` -/\ninductive {name} : List Char → Prop where\n", self.name);
        for (i, g) in gs.iter().enumerate() {
            let mut b = Builder::new(self.lang());
            let s = self.with(&mut b).symbol(g, None)?;
            b.drain()?;
            out += &b.finish(&format!("case_{}", i + 1), app(&name, &[s])).text();
        }
        self.alternatives[at] = out;
        Ok(name)
    }

    /// The variables that an iteration names, bound in `inner` to the elements of their sequences.
    fn elements(&mut self, ite: &IterExp, inner: &mut Cx<'l>) -> Result<Vec<Source>> {
        let mut out = Vec::new();
        for (x, source) in &ite.vars {
            let (list, t) = self.b.cx.exp(source)?;
            let t1 = element(&self.lang().types.reduce(&t)?)?.0;
            out.push(Source { element: inner.bind(&x.it, &t1), list });
        }
        Ok(out)
    }

    /// The string that a symbol derives, with everything that has to hold of it. `value` is the value it has to have.
    fn symbol(&mut self, g: &Sym, value: Option<String>) -> Result<String> {
        self.symbol_of(g, value, None)
    }

    /// The same. `written` is the value as the source writes it.
    fn symbol_of(&mut self, g: &Sym, value: Option<String>, written: Option<String>) -> Result<String> {
        Ok(match &g.it {
            EpsG => "[]".into(),
            NumG(n) => {
                if let Some(v) = value {
                    self.b.premise(infix(&v, "=", &n.to_string(), 50, true));
                }
                format!("[{}]", self.letter.literal(*n))
            }
            TextG(s) if self.letter == Letter::Token => {
                self.lang().words.borrow_mut().insert(String::from_utf8_lossy(s).into_owned());
                format!("[{}]", literal(s))
            }
            TextG(s) if s.is_empty() => "[]".into(),
            TextG(s) => format!("{}.toList", literal(s)),
            AltG(gs) => {
                let f = self.alternatives(gs)?;
                let s = self.b.cx.fresh("bs");
                self.b.items.push(Item::Binder(
                    s.clone(),
                    format!("List {}", self.b.cx.typ(&self.letter.typ(g.at))?),
                ));
                self.b.premise(app(&f, std::slice::from_ref(&s)));
                s
            }
            SeqG(gs) => {
                let mut all: Vec<String> = Vec::new();
                for g in gs {
                    let s = self.symbol(g, None)?;
                    match (all.last_mut(), s.strip_prefix('[')) {
                        _ if s == "[]" => {}
                        // Letters that follow each other are one list.
                        (Some(last), Some(rest)) if last.starts_with('[') => {
                            *last = format!("{}, {rest}", last.trim_end_matches(']'));
                        }
                        _ => all.push(s),
                    }
                }
                let sum = |a: String, b: String| infix(&a, "++", &b, 65, true);
                all.into_iter().reduce(sum).unwrap_or_else(|| "[]".into())
            }
            RangeG(a, b) => {
                let (NumG(a), NumG(b)) = (&a.it, &b.it) else { bail!("a range of what is no letter") };
                let letter = self.letter.typ(g.at);
                // A value that is read from a letter says which one it is.
                let known =
                    self.b.cx.reads.iter().find(|(t, _, u)| Some(t) == value.as_ref() && eq_typ(u, &letter));
                let x = match known {
                    Some((_, x, _)) => x.clone(),
                    None => {
                        let x = self.b.cx.fresh("b");
                        self.b.items.push(Item::Binder(x.clone(), self.b.cx.typ(&letter)?));
                        if let Some(v) = value {
                            self.b.premise(format!("{x}.toNat = {}", operand(&v, 50)));
                        }
                        x
                    }
                };
                let read = if self.letter == Letter::Char { format!("{x}.toNat") } else { x.clone() };
                if *a > 0 {
                    self.b.premise(format!("0x{a:02X} ≤ {read}"));
                }
                if *b < self.letter.last() {
                    self.b.premise(format!("{read} ≤ 0x{b:02X}"));
                }
                format!("[{x}]")
            }
            VarG(x, args) => {
                let symbol = spectec::print::sym(g);
                if let Some(s) = self.again(&symbol, written.as_deref())? {
                    return Ok(s);
                }
                if args.iter().any(|a| matches!(&a.it, GramA(g) if self.phrases(g).is_some())) {
                    let s = self.written_out(x, args, value)?;
                    self.know(symbol, written, &s);
                    return Ok(s);
                }
                let (f, t) = self.grammar(x, args)?;
                self.b.drain()?;
                let s = self.b.cx.fresh("bs");
                self.know(symbol, written, &s);
                self.b.items.push(Item::Binder(s.clone(), self.letter.strings().into()));
                let mut all = vec![s.clone()];
                if !is_unit(&t) {
                    all.push(match value {
                        Some(v) => v,
                        None => {
                            let v = self.b.cx.fresh(&hint(&t));
                            self.b.items.push(Item::Binder(v.clone(), self.b.cx.typ(&t)?));
                            v
                        }
                    });
                }
                // Among tokens, what a grammar of characters derives is one token, or nothing.
                let is_lexeme = self.letter == Letter::Token && self.lang().letter(&x.it) == Letter::Char;
                if is_lexeme {
                    all.insert(0, f);
                    self.b.premise(app("Lexeme", &all));
                } else {
                    self.b.premise(app(&f, &all));
                }
                self.b.cx.sizes.push((spectec::print::sym(g), s.clone()));
                s
            }
            AttrG(e, g1) => {
                let written = spectec::print::exp(e);
                let symbol = match &g1.it {
                    IterG(g2, ite) if self.phrases(g2).is_some() => {
                        spectec::print::sym(bare(g2)) + &kind(ite)
                    }
                    _ => spectec::print::sym(g1),
                };
                if let Some(s) = self.again(&symbol, Some(&written))? {
                    return Ok(s);
                }
                let t = self.typ(g1)?;
                let v = self.b.cx.exp_as(e, &t)?;
                self.b.drain()?;
                let s = self.symbol_of(g1, Some(v), Some(written.clone()))?;
                if matches!(&g1.it, IterG(g2, _) if self.phrases(g2).is_none()) {
                    self.know(symbol, Some(written), &s);
                }
                s
            }
            IterG(g1, ite) if self.phrases(g1).is_some() => self.several(g1, ite, value, written)?,
            IterG(g1, ite) => self.iteration(g1, ite, value)?,
        })
    }

    /// The grammar of a symbol, if it has an abbreviation that stands for several phrases.
    fn phrases<'g>(&self, g: &'g Sym) -> Option<(&'g Id, &'g [Arg])> {
        let VarG(x, args) = &bare(g).it else { return None };
        self.lang().phrases.contains(&x.it).then_some((x, args.as_slice()))
    }

    /// Any number of phrases of a grammar that has an abbreviation for several of them: their string is one, and the relation for
    /// sequences says what it stands for.
    fn several(
        &mut self,
        g: &Sym,
        ite: &IterExp,
        value: Option<String>,
        written: Option<String>,
    ) -> Result<String> {
        let (x, args) = self.phrases(g).context("phrases")?;
        let symbol = spectec::print::sym(bare(g)) + &kind(ite);
        let written = written.or_else(|| match &g.it {
            AttrG(e, _) => Some(spectec::print::exp(e) + &kind(ite)),
            _ => None,
        });
        if let Some(s) = self.again(&symbol, written.as_deref())? {
            return Ok(s);
        }
        let (f, t) = self.grammar(x, args)?;
        let out = if matches!(ite.iter, Iter::Opt) { Iter::Opt } else { Iter::List };
        ensure!(matches!(ite.iter, Iter::Opt | Iter::List), "{symbol}");
        let all = sequence(&t, out);
        let values = match (&g.it, value) {
            // The values are what the attribute is for each.
            (AttrG(e, _), None) => {
                let whole = exp(IterE(e.clone(), ite.clone()), g.at, all.clone());
                self.b.cx.exp_as(&whole, &all)?
            }
            (_, Some(v)) => v,
            _ => {
                let v = self.b.cx.fresh(&hint(&all));
                let typ = self.b.cx.typ(&all)?;
                self.b.items.push(Item::Binder(v.clone(), typ));
                v
            }
        };
        self.b.drain()?;
        let s = self.b.cx.fresh("bs");
        self.b.items.push(Item::Binder(s.clone(), self.letter.strings().into()));
        // One phrase at most: the sequence has one value or none.
        let values =
            if matches!(ite.iter, Iter::Opt) { format!("{}.toList", paren(&values)) } else { values };
        let (name, given) = f.split_once(' ').map_or((f.as_str(), ""), |(name, given)| (name, given));
        let head = if given.is_empty() { format!("{name}.many") } else { format!("{name}.many {given}") };
        self.b.premise(app(&head, &[s.clone(), values]));
        self.know(symbol, written, &s);
        Ok(s)
    }

    /// A grammar with a parameter, given one that has an abbreviation for several phrases: its production, with that in the place of the
    /// parameter.
    fn written_out(&mut self, x: &Id, args: &[Arg], value: Option<String>) -> Result<String> {
        let g = self.lang().types.env.find_gram(x).map_err(|e| anyhow!("{e}"))?;
        let [p] = g.prods.as_slice() else { bail!("the production of {}", x.it) };
        let mut s = Subst::default();
        for (p, a) in g.params.iter().zip(args) {
            match (&p.it, &a.it) {
                (TypP(x), TypA(t)) => s.add_typ(x, t.clone()),
                (GramP(x, ..), GramA(g)) => s.add_gram(x, g.clone()),
                _ => bail!("an argument of the grammar {}", x.it),
            }
        }
        // The value is the one variable of the production.
        let [q] = p.quants.as_slice() else { bail!("the variables of {}", x.it) };
        let q = s.param(q);
        let ExpP(y, t) = &q.it else { bail!("the variable of {}", x.it) };
        let is_value = matches!(&p.exp.it, IterE(e, ite) if ranged_in(e, ite).is_some_and(|e| matches!(&e.it, VarE(z) if z.it == y.it)));
        ensure!(is_value && !self.b.cx.vars.contains_key(&y.it), "the value of {}", x.it);
        let term = match value {
            Some(v) => v,
            None => {
                let v = self.b.cx.fresh(&hint(t));
                let typ = self.b.cx.typ(t)?;
                self.b.items.push(Item::Binder(v.clone(), typ));
                v
            }
        };
        self.b.cx.vars.insert(y.it.clone(), Var { term, typ: t.clone() });
        let string = self.symbol(&s.sym(&p.sym), None)?;
        self.b.premises(&s.prems(&p.prems))?;
        self.b.cx.vars.remove(&y.it);
        Ok(string)
    }

    fn iteration(&mut self, g: &Sym, ite: &IterExp, value: Option<String>) -> Result<String> {
        ensure!(
            !self.is_right || value.is_none(),
            "a value for each on the right side, which the left side has not"
        );
        let opt = matches!(ite.iter, Iter::Opt);
        let mut inner = Builder { cx: self.b.cx.inner(), items: vec![] };
        let mut sources = self.elements(ite, &mut inner.cx)?;
        self.b.drain()?;
        // The value is a sequence, with a value for each string.
        let one = match value {
            Some(list) => {
                let t = self.with(&mut inner).typ(g)?;
                let element = inner.cx.fresh(&hint(&t));
                sources.push(Source { element: element.clone(), list });
                Some(element)
            }
            None => None,
        };
        // On the right side of an equation, the elements of what is known.
        let mut known = Vec::new();
        for k in self.known.iter().filter(|k| self.is_right && k.iterations.first() == Some(&whole(ite))) {
            let element = inner.cx.fresh("bs");
            sources.push(Source { element: element.clone(), list: k.term.clone() });
            known.push(Known { iterations: k.iterations[1..].to_vec(), term: element, ..k.clone() });
        }
        let (inside, first_known) = (known.len(), sources.len() - known.len());
        // The same symbol can be there outside of the iteration too: then only its value says which one is meant.
        known.extend(self.known.iter().filter(|k| self.is_right && k.iterations.is_empty()).cloned());
        let before = known.len();
        let mut symbols = self.with(&mut inner);
        symbols.known = known;
        let s = symbols.symbol(g, one)?;
        let new_known = symbols.known.split_off(before);
        self.b.cx.leave(&inner.cx);
        // What is new for each element is a list outside.
        let mut premises = Vec::new();
        for item in inner.items {
            match item {
                Item::Binder(x, t) => {
                    let list = self.b.cx.fresh(&format!("{x}{}", if opt { "?" } else { "*" }));
                    let t = app(if opt { "Option" } else { "List" }, &[t]);
                    self.b.items.push(Item::Binder(list.clone(), t));
                    for k in new_known.iter().filter(|k| k.term == x) {
                        let iterations = [vec![whole(ite)], k.iterations.clone()].concat();
                        self.known.push(Known { iterations, term: list.clone(), ..k.clone() });
                    }
                    sources.push(Source { element: x, list });
                }
                Item::Premise(p) => premises.push(p),
                Item::Proof(..) => bail!("a proof for each element"),
            }
        }
        // What is known has the lengths that the left side says.
        if self.is_right {
            ensure!(
                premises.is_empty() && sources.len() == first_known + inside,
                "a new symbol for each on the right side"
            );
            let (pattern, all) = zipped(&sources, opt, &s).context("an iteration of one string")?;
            let strings =
                if pattern == s { all } else { format!("{}.map fun {pattern} => {s}", paren(&all)) };
            return Ok(format!("{}.{}", paren(&strings), if opt { "getD []" } else { "flatten" }));
        }
        // A text that is there any number of times is told by how often it is.
        if sources.is_empty() {
            let n = self.b.cx.fresh("k");
            self.b.items.push(Item::Binder(n.clone(), "Nat".into()));
            match &ite.iter {
                Iter::Opt => self.b.premise(format!("{n} ≤ 1")),
                Iter::List1 => self.b.premise(format!("{n} ≠ 0")),
                Iter::List => {}
                Iter::ListN(..) => bail!("a text that is there so many times"),
            }
            return Ok(format!("(List.replicate {n} {}).flatten", paren(&s)));
        }
        let first = sources.first().context("an iteration of what has no variable")?.list.clone();
        match &ite.iter {
            Iter::ListN(n, x) => {
                ensure!(x.is_none(), "an iteration of a symbol with an index");
                let n = self.b.cx.exp_nat(n)?;
                self.b.drain()?;
                self.b.premise(format!("{}.length = {n}", paren(&first)));
            }
            Iter::List1 => self.b.premise(format!("{} ≠ []", operand(&first, 50))),
            Iter::Opt | Iter::List => {}
        }
        let measure = |xs: &str| format!("{}.{}", paren(xs), if opt { "isSome" } else { "length" });
        for other in &sources[1..] {
            self.b.premise(format!("{} = {}", measure(&first), measure(&other.list)));
        }
        for p in premises {
            self.b.premise(each(&sources, opt, &p)?);
        }
        let (pattern, all) = zipped(&sources, opt, &s).context("an iteration of one string")?;
        let strings = if pattern == s { all } else { format!("{}.map fun {pattern} => {s}", paren(&all)) };
        Ok(format!("{}.{}", paren(&strings), if opt { "getD []" } else { "flatten" }))
    }
}

/// A symbol without the value that the source gives it.
fn bare(g: &Sym) -> &Sym {
    if let AttrG(_, g1) = &g.it { g1 } else { g }
}

/// A text of the source as a string of Lean.
fn literal(s: &spectec::source::Bytes) -> String {
    let mut out = String::from("\"");
    for c in String::from_utf8_lossy(s).chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            _ => out.push(c),
        }
    }
    out + "\""
}

/// The variables that a symbol reads as numbers from values of Lean's own types.
pub fn read(types: &Types, g: &Sym, letter: Letter, out: &mut Contents) {
    match &g.it {
        AttrG(e, g1) => {
            if let (VarE(x), RangeG(..)) = (&strip(e).it, &g1.it) {
                out.insert(x.it.clone(), letter.typ(g.at));
            }
            contents(types, e, out);
            read(types, g1, letter, out);
        }
        SeqG(gs) | AltG(gs) => gs.iter().for_each(|g| read(types, g, letter, out)),
        IterG(g1, _) => read(types, g1, letter, out),
        _ => {}
    }
}

/// The words of a value that tell which production it comes from: its cases and its numbers, from the outside in.
fn words(e: &Exp, out: &mut Vec<String>) {
    match &e.it {
        CaseE(op, e1, _) => {
            let name = names::case(op);
            if name != "mk" {
                out.push(name);
            }
            words(e1, out);
        }
        NumE(Num::Nat(n)) => out.push(n.to_string()),
        SubE(e1, ..) | OptE(Some(e1)) | CvtE(e1, ..) | IterE(e1, _) => words(e1, out),
        TupE(es) | ListE(es) => es.iter().for_each(|e| words(e, out)),
        CatE(e1, e2) => [e1, e2].into_iter().for_each(|e| words(e, out)),
        _ => {}
    }
}

/// The last grammar that a symbol has in it.
fn last_grammar(g: &Sym) -> Option<&Id> {
    match &g.it {
        VarG(x, _) => Some(x),
        SeqG(gs) => gs.iter().rev().find_map(last_grammar),
        AttrG(_, g1) | IterG(g1, _) => last_grammar(g1),
        _ => None,
    }
}

/// A name for a production, from its value or from what it is made of.
fn production(p: &Prod, single: bool) -> String {
    let mut all = Vec::new();
    words(&p.exp, &mut all);
    all.retain(|w| w.starts_with(|c: char| c.is_ascii_alphanumeric()));
    let name = all.join("_");
    if single {
        "mk".into()
    } else if name.starts_with(|c: char| c.is_ascii_alphabetic()) {
        names::rule(&name)
    } else {
        // The grammar's name without the letter for its format.
        last_grammar(&p.sym)
            .map_or("mk".into(), |x| names::rule(x.it.trim_end_matches('_').get(1..).unwrap_or("mk")))
    }
}

/// Grammars that need each other, or one.
pub fn grammars(lang: &Lang, grams: &[Gram]) -> Result<Vec<String>> {
    let mut out = Vec::new();
    for g in grams {
        let (text, mut alternatives) = inductive(lang, g).with_context(|| g.id.it.to_string())?;
        ensure!(
            grams.len() == 1 || !g.prods.iter().any(is_otherwise),
            "an `otherwise` in grammars that need each other"
        );
        out.push(text);
        out.append(&mut alternatives);
    }
    Ok(vec![if out.len() == 1 { out.remove(0) } else { format!("mutual\n{}end\n", out.join("\n")) }])
}

fn inductive(lang: &Lang, g: &Gram) -> Result<(String, Vec<String>)> {
    let mut alternatives = Vec::new();
    let name = format!("Spec.{}", names::def(&g.id.it));
    let mut local: Map<(String, Typ)> = Map::new();
    let mut cx = Cx::new(lang);
    let bytes = g.letter.strings();
    // Types and grammars stay the same in a recursion, and values need not.
    let (mut head, mut from) = (String::new(), String::new());
    let mut fixed: Vec<String> = Vec::new();
    for p in g.params {
        match &p.it {
            TypP(x) => head += &format!(" {{{} : Type}}", names::ident(&x.it)),
            GramP(x, ps, t) => {
                ensure!(ps.is_empty(), "a parameter with parameters");
                let name = names::def(&x.it);
                head += &format!(" ({name} : {bytes} → {} → Prop)", operand(&cx.typ(t)?, 25));
                local.insert(x.it.clone(), (name.clone(), t.clone()));
                fixed.push(name);
            }
            ExpP(x, t) => {
                let typ = cx.typ(t)?;
                from += &format!("({} : {typ}) → ", cx.bind(&x.it, t));
            }
            DefP(..) => bail!("a grammar over a function"),
        }
    }
    let result =
        if is_unit(g.typ) { String::new() } else { format!("{} → ", operand(&cx.typ(g.typ)?, 25)) };
    let mut out =
        format!("/-- `{}` -/\ninductive {name}{head} : {from}{bytes} → {result}Prop where\n", g.id.it);
    let mut taken: BTreeMap<String, usize> = BTreeMap::new();
    let all: BTreeSet<String> = g.prods.iter().map(|p| production(p, false)).collect();
    let prods: Vec<Prod> = g.prods.iter().map(|p| implicit(p, g.typ)).collect();
    // What a production says, and that one before another applies, which says nothing of the value.
    let says =
        |p: &Prod, relation: &str, is_before: bool, b: &mut Builder, alternatives: &mut Vec<String>| {
            let exps: Vec<Param> = g.params.iter().filter(|p| matches!(p.it, ExpP(..))).cloned().collect();
            b.quantify(&exps, &Contents::new())?;
            let mut args = fixed.clone();
            for p in &exps {
                if let ExpP(x, _) = &p.it {
                    args.push(b.cx.vars[&x.it].term.clone());
                }
            }
            let mut numbers = Contents::new();
            read(&lang.types, &p.sym, g.letter, &mut numbers);
            b.quantify(&p.quants, &numbers)?;
            let mut symbols = Symbols {
                b,
                local: &local,
                letter: g.letter,
                name: &name,
                alternatives,
                known: vec![],
                is_right: false,
            };
            let s = symbols.symbol(&p.sym, None)?;
            b.premises(&p.prems)?;
            args.push(s);
            if !is_unit(g.typ) && !is_before {
                let v = b.cx.exp_as(&p.exp, g.typ)?;
                b.drain()?;
                args.push(v);
            }
            anyhow::Ok(app(relation, &args))
        };
    let mut first = String::new();
    let mut named: Vec<(String, &Prod)> = Vec::new();
    for p in &prods {
        let base = production(p, g.prods.len() == 1);
        let n = taken.entry(base.clone()).and_modify(|n| *n += 1).or_insert(1);
        while *n > 1 && all.contains(&format!("{}_{n}", base)) {
            *n += 1;
        }
        let con = if *n == 1 { base.clone() } else { format!("{}_{n}", base) };
        let here = || format!("line {}, {con}", p.at.left.line);
        let mut b = Builder::new(lang);
        let conclusion = says(p, &name, false, &mut b, &mut alternatives).with_context(here)?;
        if is_otherwise(p) {
            let other = format!("{name}.before_{con}");
            let before = named.iter().filter(|(_, q)| can_be_both(&q.sym, &p.sym));
            let mut text = String::new();
            for (con, q) in before {
                let mut b = Builder::new(lang);
                let conclusion = says(q, &other, true, &mut b, &mut alternatives).with_context(here)?;
                text += &b.finish(con, conclusion).text();
            }
            ensure!(!text.is_empty(), "an `otherwise` after nothing");
            first += &format!(
                "/-- A production before `{con}` derives this. -/\ninductive {other}{head} : {from}{bytes} → Prop where\n{text}\n"
            );
            // The same arguments but the value, which comes last.
            let without = if is_unit(g.typ) { conclusion.as_str() } else { without_value(&conclusion) };
            b.premise(format!("¬ {other}{}", without.strip_prefix(&name).unwrap_or_default()));
        }
        named.push((con.clone(), p));
        let con = b.finish(&con, conclusion);
        out += &con.text();
        if &*g.id.it == INSTRUCTIONS {
            lang.instructions.borrow_mut().push(con);
        } else if &*g.id.it == PLAIN {
            lang.keywords.borrow_mut().push(con);
        }
    }
    // The equations, those for one phrase and those for several.
    let mut many = String::new();
    for a in g.abbrevs {
        let several = is_several(g.id, a);
        let base = abbreviation(a);
        let n = taken.entry(base.clone()).and_modify(|n| *n += 1).or_insert(1);
        let con = if *n == 1 { base } else { format!("{base}_{n}") };
        let here = || format!("line {}, {con}", a.at.left.line);
        let mut b = Builder::new(lang);
        let exps: Vec<Param> = g.params.iter().filter(|p| matches!(p.it, ExpP(..))).cloned().collect();
        b.quantify(&exps, &Contents::new())?;
        let mut args = fixed.clone();
        args.extend(
            exps.iter().filter_map(|p| {
                if let ExpP(x, _) = &p.it { Some(b.cx.vars[&x.it].term.clone()) } else { None }
            }),
        );
        let mut numbers = Contents::new();
        read(&lang.types, &a.left, g.letter, &mut numbers);
        read(&lang.types, &a.right, g.letter, &mut numbers);
        b.quantify(&a.quants, &numbers).with_context(here)?;
        let mut symbols = Symbols {
            b: &mut b,
            local: &local,
            letter: g.letter,
            name: &name,
            alternatives: &mut alternatives,
            known: vec![],
            is_right: false,
        };
        let left = symbols.symbol(&a.left, None).with_context(here)?;
        symbols.b.premises(&a.prems).with_context(here)?;
        symbols.is_right = true;
        let right = symbols.symbol(&a.right, None).with_context(here)?;
        b.drain()?;
        // What the right side stands for, the left side does.
        let mut value = Vec::new();
        if !is_unit(g.typ) || several {
            let t = if several { sequence(g.typ, Iter::List) } else { g.typ.clone() };
            let v = b.cx.fresh(&hint(&t));
            let typ = b.cx.typ(&t)?;
            b.items.push(Item::Binder(v.clone(), typ));
            value.push(v);
        }
        if several {
            let rest = b.cx.fresh("rest");
            b.items.push(Item::Binder(rest.clone(), bytes.into()));
            let whole = |s: &str| infix(s, "++", &rest, 65, true);
            let of = |s: &str| {
                app(&format!("{name}.many"), &[args.clone(), vec![whole(s)], value.clone()].concat())
            };
            b.premise(of(&right));
            many += &b.finish(&con, of(&left)).text();
        } else {
            let of = |f: &str, s: &str| app(f, &[args.clone(), vec![s.to_string()], value.clone()].concat());
            b.premise(of(&expansion(&g.id.it).map_or(name.clone(), |x| format!("Spec.{x}")), &right));
            let con = b.finish(&con, of(&name, &left));
            out += &con.text();
            if &*g.id.it == PLAIN {
                lang.abbreviations.borrow_mut().push(con);
            }
        }
    }
    if lang.phrases.contains(&g.id.it) {
        let t = operand(&cx.typ(&sequence(g.typ, Iter::List))?, 25);
        let names: Vec<String> = g
            .params
            .iter()
            .filter_map(|p| if let ExpP(x, _) = &p.it { Some(names::var(&x.it)) } else { None })
            .collect();
        let binders: String = from
            .split(" → ")
            .filter(|b| !b.is_empty())
            .map(|b| format!(" {{{}}}", b.trim_matches(['(', ')'])))
            .collect();
        let one = operand(&cx.typ(g.typ)?, 25);
        let given: String = names.iter().map(|x| format!(" {x}")).collect();
        alternatives.push(format!(
            "/-- Any number of `{}`, some of which can be written as one. -/\ninductive {name}.many{head} : {from}{bytes} → {t} → Prop where\n  | nil{binders} :\n      {name}.many{given} [] []\n  | cons{binders} {{first rest : {bytes}}} {{value : {one}}} {{values : {t}}} :\n      {name}{given} first value →\n      {name}.many{given} rest values →\n      {name}.many{given} (first ++ rest) ([value] ++ values)\n{many}",
            g.id.it
        ));
    }
    ensure!(
        first.is_empty() || g.abbrevs.iter().all(|a| !is_several(g.id, a)),
        "an `otherwise` among phrases"
    );
    Ok((first + &out, alternatives))
}

/// Whether a production is only for what none before it derives: "is not regarded as an abbreviation …, but is parsed directly" (`text/instructions.rst`).
pub fn is_otherwise(p: &Prod) -> bool {
    p.prems.iter().any(|p| matches!(p.it, ElsePr))
}

/// Whether two symbols can derive one string, as far as their first words tell.
pub fn can_be_both(a: &Sym, b: &Sym) -> bool {
    fn first(g: &Sym) -> Option<&[u8]> {
        match &g.it {
            TextG(s) => Some(s),
            SeqG(gs) => gs.first().and_then(first),
            AttrG(_, g1) => first(g1),
            _ => None,
        }
    }
    !matches!((first(a), first(b)), (Some(a), Some(b)) if a != b)
}

/// An application without its last argument.
fn without_value(term: &str) -> &str {
    let mut depth = 0;
    let at = term.char_indices().rev().find(|(_, c)| {
        depth += i32::from(")]}⟩".contains(*c)) - i32::from("([{⟨".contains(*c));
        depth == 0 && *c == ' '
    });
    at.map_or(term, |(at, _)| &term[..at])
}

/// The grammar that derives what the abbreviations of this one stand for, if it is another one.
pub fn expansion(x: &str) -> Option<&'static str> {
    match x {
        // "The set of all phrases defined by the following abbreviations recursively forms the auxiliary syntactic class `foldedinstr`.
        // Such a folded instruction can appear anywhere a regular instruction can" (`text/instructions.rst`): each stands for a
        // sequence of instructions.
        "Tfoldedinstr_" => Some("Tinstrs_"),
        // A declaration with an export, data or elements in it stands for several, by the correction `wasm-inline-declarations`.
        "Texporttag_" | "Texportglobal_" | "Texportmem_" | "Texporttable_" | "Texportfunc_" | "Tdatamem_"
        | "Telemtable_" | "Timports_" => Some("Tdecldots_"),
        _ => None,
    }
}

/// Whether an equation stands for several phrases of its own grammar, `(param t*)` for as many parameters. One whose right side
/// another grammar derives stands for several phrases of that one, and is one phrase itself: an import with several items.
pub fn is_several(x: &Id, a: &Abbrev) -> bool {
    matches!(a.right.it, IterG(..)) && expansion(&x.it).is_none()
}

/// A name for an equation, from the first word on its left side.
fn abbreviation(a: &Abbrev) -> String {
    fn first(g: &Sym) -> Option<String> {
        match &g.it {
            TextG(s) => Some(String::from_utf8_lossy(s).to_string())
                .filter(|s| s.starts_with(|c: char| c.is_ascii_alphabetic())),
            VarG(x, _) => Some(x.it.trim_end_matches('_')[1..].to_string()),
            SeqG(gs) => gs.iter().find_map(first),
            AttrG(_, g1) | IterG(g1, _) => first(g1),
            _ => None,
        }
    }
    let name = first(&a.left).map_or(String::new(), |w| format!("_{}", w.replace(['.', '='], "_")));
    format!("abbrev{name}")
}
