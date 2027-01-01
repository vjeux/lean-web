//! Which alternative of the grammar a rule, an early error or a test of a Parse Node is about.

use std::collections::BTreeMap;

use crate::grammar::{self, Alternative, Production, Symbol};
use anyhow::{Context, Result, ensure};

use crate::code::{Code, atom, name};

/// The alternative that a rule's production is, and what the rule asks of its optional children.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    /// `IfStatement.2`: the nonterminal and the position of the alternative, from 1.
    pub alternative: String,
    /// The optional children the rule writes out (true) or leaves out (false), by their position
    /// among the children, from 0. Those written with their `?` are not listed.
    pub optionals: Vec<(usize, bool)>,
}

impl Case {
    /// The id of a definition for this case: `BoundNames@LexicalDeclaration.1`, with `+2` or `-2`
    /// when child 2 has to be there or not.
    pub fn id_of(&self, operation: &str) -> String {
        let mut id = format!("{operation}@{}", self.alternative);
        for (i, present) in &self.optionals {
            id += &format!("{}{i}", if *present { '+' } else { '-' });
        }
        id
    }

    /// The field `optionals` of the case, when it asks for something.
    pub fn optionals_field(&self) -> Option<(&'static str, Code)> {
        let pairs = self.optionals.iter().map(|(i, b)| atom(format!("({i}, {b})"))).collect();
        (!self.optionals.is_empty()).then_some(("optionals", Code::List(pairs)))
    }
}

/// The id of an alternative.
pub fn alternative_id(nt: &str, index: usize) -> String {
    format!("{nt}.{}", index + 1)
}

/// The alternatives of every production, by nonterminal and grammar.
pub struct Alternatives {
    all: BTreeMap<(String, String), Vec<Alternative>>,
    /// The grammatical parameters of each nonterminal (§5.1.5).
    params: BTreeMap<String, Vec<String>>,
}

/// The parts of a right-hand side that have a child in a Parse Node.
fn children(symbols: &[Symbol]) -> Vec<&Symbol> {
    symbols
        .iter()
        .filter(|s| {
            !matches!(s, Symbol::NoLineTerminator | Symbol::Lookahead(..) | Symbol::OnlyIf(_) | Symbol::Empty)
        })
        .collect()
}

/// Whether two symbols are the same but for arguments.
fn same_symbol(a: &Symbol, b: &Symbol) -> bool {
    match (a, b) {
        (Symbol::Nonterminal(a, _), Symbol::Nonterminal(b, _)) => a == b,
        (Symbol::ButNot(a, xs, _), Symbol::ButNot(b, ys, _)) => {
            same_symbol(a, b) && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same_symbol(x, y))
        }
        (Symbol::Optional(a), Symbol::Optional(b)) => same_symbol(a, b),
        _ => a == b,
    }
}

/// How a rule's right-hand side fits a definition's: for each optional child, whether the rule
/// writes it out (true) or leaves it out (false); optional ones that keep their `?` are not listed.
fn fit(defined: &[&Symbol], written: &[&Symbol], at: usize) -> Option<Vec<(usize, bool)>> {
    let Some((first, rest)) = defined.split_first() else {
        return written.is_empty().then(Vec::new);
    };
    if let Symbol::Optional(inner) = first {
        if let Some((w, more)) = written.split_first() {
            if same_symbol(first, w)
                && let Some(fits) = fit(rest, more, at + 1)
            {
                return Some(fits);
            }
            if same_symbol(inner, w)
                && let Some(mut fits) = fit(rest, more, at + 1)
            {
                fits.insert(0, (at, true));
                return Some(fits);
            }
        }
        let mut fits = fit(rest, written, at + 1)?;
        fits.insert(0, (at, false));
        return Some(fits);
    }
    let (w, more) = written.split_first()?;
    if same_symbol(first, w) { fit(rest, more, at + 1) } else { None }
}

/// Whether a symbol is a nonterminal with arguments.
fn has_arguments(symbol: &Symbol) -> bool {
    match symbol {
        Symbol::Nonterminal(_, arguments) => !arguments.is_empty(),
        Symbol::Optional(inner) | Symbol::ButNot(inner, ..) => has_arguments(inner),
        _ => false,
    }
}

impl Alternatives {
    /// The alternatives of these productions.
    pub fn new<'a>(productions: impl IntoIterator<Item = &'a Production>) -> Result<Alternatives> {
        let (mut all, mut params) = (BTreeMap::new(), BTreeMap::new());
        for p in productions {
            let key = (p.name.clone(), p.colons.clone());
            ensure!(all.insert(key, p.each()).is_none(), "`{}` is defined twice", p.name);
            params.insert(p.name.clone(), p.params.clone());
        }
        Ok(Alternatives { all, params })
    }

    /// The grammatical parameters of a nonterminal, in the order of its production (§5.1.5).
    pub fn params(&self, nt: &str) -> Result<&[String]> {
        self.params.get(nt).map(Vec::as_slice).with_context(|| format!("no production `{nt}`"))
    }

    /// The position of a grammatical parameter, from 0, which has to be the same for all the
    /// productions of a rule.
    pub fn parameter(&self, productions: &[Production], param: &str) -> Result<usize> {
        let position = |p: &Production| {
            let at = self.params(&p.name)?.iter().position(|q| q == param);
            at.with_context(|| format!("`{}` has no parameter [{param}]", p.name))
        };
        let (first, rest) = productions.split_first().context("a rule for nothing")?;
        let at = position(first)?;
        for p in rest {
            ensure!(position(p)? == at, "[{param}] has another position in `{}`", p.name);
        }
        Ok(at)
    }

    /// The cases of a rule for these productions.
    pub fn cases(&self, productions: &[Production]) -> Result<Vec<Case>> {
        let mut out = Vec::new();
        for (p, written) in productions.iter().flat_map(|p| p.each().into_iter().map(move |a| (p, a))) {
            let found = self.find(p, &written)?;
            let text = || format!("{} {} {}", p.name, p.colons, grammar::show_alternative(&written));
            ensure!(!found.is_empty(), "no alternative of the definition is `{}`", text());
            out.extend(found.into_iter().map(|(_, case)| case));
        }
        Ok(out)
    }

    /// The alternatives of a definition that an alternative written in a rule is: none when the definition
    /// does not have it. There are several when they differ in nothing but their guards, `[+U] DecimalEscape`
    /// and `[~U] DecimalEscape`. The rule is for each of them then, unless it has guards itself.
    pub fn find(&self, of: &Production, written: &Alternative) -> Result<Vec<(&Alternative, Case)>> {
        let text = || format!("{} {} {}", of.name, of.colons, grammar::show_alternative(written));
        let defined = self
            .all
            .get(&(of.name.clone(), of.colons.clone()))
            .with_context(|| format!("no production defines `{}`", text()))?;
        let mut found: Vec<(&Alternative, Case)> = defined
            .iter()
            .enumerate()
            .filter(|(_, a)| written.guards.is_empty() || a.guards == written.guards)
            .filter_map(|(i, a)| {
                let optionals = fit(&children(&a.symbols), &children(&written.symbols), 0)?;
                Some((a, Case { alternative: alternative_id(&of.name, i), optionals }))
            })
            .collect();
        if found.len() > 1 {
            // Alternatives that differ in what has no child: the lookahead tells them apart.
            let restrictions = |a: &Alternative| {
                let shown = |s: &&Symbol| matches!(s, Symbol::Lookahead(..) | Symbol::NoLineTerminator);
                a.symbols.iter().filter(shown).map(grammar::show_symbol).collect::<Vec<_>>()
            };
            found.retain(|(a, _)| restrictions(a) == restrictions(written));
            // And those that differ in arguments, `Separator[+Extended]` and `Separator[~Extended]`, when the rule has them. One without any
            // says nothing about them.
            let own = children(&written.symbols);
            let is_written = |(a, _): &(&Alternative, Case)| children(&a.symbols) == own;
            let is_silent = own.iter().all(|symbol| !has_arguments(symbol));
            if found.iter().any(is_written) && !is_silent {
                found.retain(is_written);
            }
            let guards = |i: usize| &found[i].0.guards;
            let apart = |i: usize| !guards(i).is_empty() && (0..i).all(|j| guards(i) != guards(j));
            let one = found.len() == 1 || (!found.is_empty() && (0..found.len()).all(apart));
            ensure!(one, "several alternatives of the definition are `{}`", text());
        }
        Ok(found)
    }

    /// The alternatives a Parse Node is tested against, from their text.
    pub fn patterns(&self, text: &str) -> Result<Vec<Code>> {
        let fields = |case: Case| {
            let mut fields = vec![("alt", name(&case.alternative))];
            fields.extend(case.optionals_field());
            Code::Fields(fields)
        };
        Ok(self.cases(&grammar::productions(&[text])?)?.into_iter().map(fields).collect())
    }
}
