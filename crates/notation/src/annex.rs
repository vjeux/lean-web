//! Annex B as a program of its own: the standard with what the annex adds to it and puts in the place
//! of other definitions (spec 010 FR2). A profile chooses between it and the standard without the annex
//! (spec 012 FR9).

use std::collections::BTreeSet;

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::{self, Alternative, Production, Symbol};

use crate::alternatives::{Alternatives, alternative_id};
use crate::edition::{Transcribed, productions};
use crate::file::{Header, Item, Kind};
use crate::parse;
use crate::term::{Line, Term};

/// The standard with its annex.
pub struct Merged {
    pub parts: Vec<Transcribed>,
    /// Alternatives that are processed as another one, with a block around each function declaration
    /// that stands where that one has a statement (B.3.3).
    pub as_blocks: Vec<(String, String)>,
}

/// One rule or list of early errors for one alternative: what it defines, and the alternative.
type Key = (Option<String>, String);

/// Put the annex's parts after the others, with the definitions that it changes changed.
pub fn merge(main: &[&Transcribed], annex: &[&Transcribed]) -> Result<Merged> {
    let mut main: Vec<Transcribed> = main.iter().map(|part| (*part).clone()).collect();
    let mut annex: Vec<Transcribed> = annex.iter().map(|part| (*part).clone()).collect();
    let mut as_blocks = Vec::new();
    // The nonterminals whose alternatives are not those of the main text any more.
    let mut changed = BTreeSet::new();
    for clause in annex.iter_mut().flat_map(|part| &mut part.clauses) {
        let mut items = Vec::new();
        for item in std::mem::take(&mut clause.items) {
            let Item::Extension(facts, productions) = item else {
                items.push(item);
                continue;
            };
            let extension = Extension::read(&facts).with_context(|| format!("in clause {}", clause.id))?;
            let mut new = Vec::new();
            for production in productions {
                let known = production_of(&mut main, &production.name);
                match known {
                    Some(known) if extension.augments => {
                        extension.augment(known, &production, &mut items, &mut as_blocks)?;
                    }
                    Some(known) => {
                        changed.insert(production.name.clone());
                        *known = production;
                    }
                    None => new.push(production),
                }
            }
            if !new.is_empty() {
                items.push(Item::Grammar(new));
            }
        }
        clause.items = items;
    }
    redefine(&mut main, &mut annex)?;
    rules_like_others(&main, &mut annex)?;
    interpret(&mut main, &mut annex)?;
    override_rules(&mut main, &annex, &changed)?;
    main.extend(annex);
    Ok(Merged { parts: main, as_blocks })
}

/// The rules of the main text that the annex has for its own alternatives too: “The rule for _A_ is the
/// same as for _B_ but with |Y| substituted for |X|.”
fn rules_like_others(main: &[Transcribed], annex: &mut [Transcribed]) -> Result<()> {
    for clause in annex.iter_mut().flat_map(|part| &mut part.clauses) {
        let mut items = Vec::new();
        for item in std::mem::take(&mut clause.items) {
            let Item::Rules(operation, facts) = item else {
                items.push(item);
                continue;
            };
            items.push(Item::Rules(operation.clone(), vec![]));
            for fact in facts {
                let more = like(main, &operation, &fact);
                items.extend(more.with_context(|| format!("in clause {}: {fact:?}", clause.id))?);
            }
        }
        clause.items = items;
    }
    Ok(())
}

fn like(main: &[Transcribed], operation: &str, fact: &Term) -> Result<Vec<Item>> {
    let (kind, args) = (fact.parts()[0].text(), fact.parts()[1].parts());
    let production = |term: &Term| -> Result<Production> {
        ensure!(term.is("alternative"), "not an alternative: {term:?}");
        let mut found = grammar::productions(&[term.parts()[0].text()])?;
        ensure!(found.len() == 1, "{} productions", found.len());
        Ok(found.remove(0))
    };
    let nonterminal = |term: &Term| match term {
        Term::Node("symbol", parts) => Ok(parts[0].text().to_string()),
        _ => bail!("not a nonterminal: {term:?}"),
    };
    // The rules of the main text for alternatives of `x`.
    let mut found = Vec::new();
    let mut rules_of = |x: &str| {
        for clause in main.iter().flat_map(|part| &part.clauses) {
            let mut current = None;
            for item in &clause.items {
                current = operation_of(item).or(current);
                if let Item::Rule(productions, steps) = item
                    && current == Some(operation)
                {
                    for production in productions.iter().filter(|p| p.name == x) {
                        found.extend(
                            production.each().into_iter().map(|a| (production.clone(), a, steps.clone())),
                        );
                    }
                }
            }
        }
        std::mem::take(&mut found)
    };
    let same = |a: &grammar::Alternative, b: &grammar::Alternative| {
        let text = |s: &Symbol| s.nonterminal().map_or_else(|| grammar::show_symbol(s), str::to_string);
        a.symbols.iter().map(text).eq(b.symbols.iter().map(text))
    };
    let rule = |production: Production, steps: &[Line], y: &str, x: &str| {
        Item::Rule(vec![production], steps.iter().map(|line| with_child(line, x, y)).collect())
    };
    let mut out = Vec::new();
    match (kind, args) {
        ("ruleLike", [new, old, y, x]) => {
            let (new, old) = (production(new)?, production(old)?);
            let wanted = &old.each()[0];
            let rules = rules_of(&old.name);
            let (_, _, steps) = rules.iter().find(|(_, a, _)| same(a, wanted)).context("no such rule")?;
            out.push(rule(new, steps, &nonterminal(y)?, &nonterminal(x)?));
        }
        ("rulesLike" | "rulesLikeOthers", [y, x, listed @ ..]) => {
            let (y, x) = (nonterminal(y)?, nonterminal(x)?);
            let listed: Vec<Production> = listed.iter().map(production).collect::<Result<_>>()?;
            let is_listed = |a: &grammar::Alternative| listed.iter().any(|p| same(&p.each()[0], a));
            let rules = rules_of(&x);
            ensure!(
                listed.iter().all(|p| rules.iter().any(|(_, a, _)| same(a, &p.each()[0]))),
                "no such rule"
            );
            for (of, alternative, steps) in &rules {
                if is_listed(alternative) == (kind == "rulesLike") {
                    let alternatives = grammar::Alternatives::Lines(vec![alternative.clone()]);
                    out.push(rule(Production { name: y.clone(), alternatives, ..of.clone() }, steps, &y, &x));
                }
            }
        }
        _ => bail!("said about rules"),
    }
    Ok(out)
}

/// A line with `y` for each part `x`.
fn with_child(line: &Line, x: &str, y: &str) -> Line {
    fn term(of: &Term, x: &str, y: &str) -> Term {
        match of {
            Term::Node(head @ ("child" | "thisnode"), parts) if parts[0].text() == x => {
                let rest = parts[1..].iter().cloned();
                Term::Node(head, [Term::word(y)].into_iter().chain(rest).collect())
            }
            Term::Node(head, parts) => Term::Node(head, parts.iter().map(|t| term(t, x, y)).collect()),
            Term::List(parts) => Term::List(parts.iter().map(|t| term(t, x, y)).collect()),
            Term::Word(_) | Term::Meta(_) => of.clone(),
        }
    }
    let body = line.body.iter().map(|line| with_child(line, x, y)).collect();
    Line { label: line.label.clone(), step: term(&line.step, x, y), body }
}

/// “References to _A_ are to be interpreted as meaning _A_ or _B_”: in every algorithm that looks for such
/// nodes.
fn interpret(main: &mut [Transcribed], annex: &mut [Transcribed]) -> Result<()> {
    let mut meanings = Vec::new();
    for clause in annex.iter_mut().flat_map(|part| &mut part.clauses) {
        clause.items.retain(|item| {
            let Item::Defaults(facts) = item else { return true };
            let found = facts.iter().filter(|fact| fact.parts()[0].text() == "meansAlso");
            let before = meanings.len();
            meanings.extend(found.map(|fact| fact.parts()[1].parts().to_vec()));
            before == meanings.len()
        });
    }
    for meaning in meanings {
        let [Term::Node("alternative", old), Term::Node("alternative", new)] = meaning.as_slice() else {
            bail!("not two alternatives: {meaning:?}")
        };
        let (old, new) = (old[0].text(), new[0].text());
        let name = |text: &str| text.split(' ').next().unwrap_or_default().to_string();
        let mut changed = 0;
        for item in main.iter_mut().flat_map(|part| &mut part.clauses).flat_map(|clause| &mut clause.items) {
            if let Item::Algorithm(_, steps) = item
                && steps.iter().any(|line| mentions(&line.step, old))
            {
                for line in steps {
                    line.step = meaning_also(&line.step, (old, new), (&name(old), &name(new)));
                    ensure!(
                        line.body.iter().all(|line| !mentions(&line.step, old)),
                        "{old} in a deeper step"
                    );
                }
                changed += 1;
            }
        }
        ensure!(changed > 0, "nothing looks for {old}");
    }
    Ok(())
}

/// Whether a test for this alternative, with its optional part or without a mark for it, is in a term.
fn mentions(term: &Term, alternative: &str) -> bool {
    match term {
        Term::Node("derives", parts) => {
            parts[1].parts().iter().any(|a| a.text().replace('?', "") == alternative.replace('?', ""))
        }
        Term::Node(_, parts) | Term::List(parts) => parts.iter().any(|part| mentions(part, alternative)),
        Term::Word(_) | Term::Meta(_) => false,
    }
}

/// A term that takes nodes of either alternative. No pattern has both kinds, so the nodes of the one and
/// then of the other are in source text order.
fn meaning_also(term: &Term, (old, new): (&str, &str), names: (&str, &str)) -> Term {
    let each = |parts: &[Term]| parts.iter().map(|t| meaning_also(t, (old, new), names)).collect::<Vec<_>>();
    match term {
        Term::Node("derives", _) if mentions(term, old) => {
            let known = term.parts()[1].parts();
            let more = known.iter().map(|a| match a.text() {
                text if text == old => Term::word(new),
                // The same with its optional part, or without it.
                text => Term::word(text.replacen(names.0, names.1, 1)),
            });
            let all = known.iter().cloned().chain(more).collect();
            Term::node("derives", vec![term.parts()[0].clone(), Term::List(all)])
        }
        Term::Node("prim", parts)
            if parts[0].text() == "nodesIn" && parts[1].parts()[0].parts()[0].text() == names.0 =>
        {
            let with = |name: &str| {
                let args = vec![Term::node("symbol", vec![Term::word(name)]), parts[1].parts()[1].clone()];
                Term::node("prim", vec![parts[0].clone(), Term::List(args)])
            };
            let both = Term::List(vec![with(names.0), with(names.1)]);
            Term::node("prim", vec![Term::word("listConcat"), both])
        }
        Term::Node(head, parts) => Term::Node(head, each(parts)),
        Term::List(parts) => Term::List(each(parts)),
        Term::Word(_) | Term::Meta(_) => term.clone(),
    }
}

fn production_of<'a>(parts: &'a mut [Transcribed], name: &str) -> Option<&'a mut Production> {
    let items = parts.iter_mut().flat_map(|part| &mut part.clauses).flat_map(|clause| &mut clause.items);
    items
        .filter_map(|item| if let Item::Grammar(productions) = item { Some(productions) } else { None })
        .flatten()
        .find(|p| p.name == name)
}

/// What the text says about some productions of the annex.
struct Extension {
    /// Whether they add alternatives to those of the main text, or are there instead.
    augments: bool,
    /// “This production only applies when parsing non-strict code.”
    sloppy: bool,
    /// “… is processed as if each matching occurrence of” this nonterminal “was the sole
    /// |StatementListItem| of a |BlockStatement|”.
    block: Option<String>,
}

impl Extension {
    fn read(facts: &[Term]) -> Result<Extension> {
        let mut out = Extension { augments: false, sloppy: false, block: None };
        for fact in facts {
            match (fact.parts()[0].text(), fact.parts()[1].parts()) {
                ("augments", _) => out.augments = true,
                ("extends", _) => {}
                ("nonstrict", _) => out.sloppy = true,
                ("block", [of]) => {
                    out.sloppy = true;
                    out.block = Some(of.parts().first().context("a block around what?")?.text().to_string());
                }
                _ => bail!("said about a grammar: {fact:?}"),
            }
        }
        Ok(out)
    }

    /// Add the alternatives of `more` to a production.
    fn augment(
        &self,
        known: &mut Production,
        more: &Production,
        items: &mut Vec<Item>,
        as_blocks: &mut Vec<(String, String)>,
    ) -> Result<()> {
        ensure!(known.params == more.params, "other parameters: {}", more.name);
        let before = known.each();
        if let Some(block) = &self.block {
            for (i, added) in more.each().iter().enumerate() {
                let statement = |symbol: &Symbol| match symbol {
                    Symbol::Nonterminal(name, _) if name == block => "Statement".to_string(),
                    other => other.nonterminal().map_or_else(|| grammar::show_symbol(other), str::to_string),
                };
                let processed: Vec<String> = added.symbols.iter().map(statement).collect();
                let same = |old: &grammar::Alternative| {
                    let old = old.symbols.iter();
                    old.map(|s| s.nonterminal().map_or_else(|| grammar::show_symbol(s), str::to_string))
                        .eq(processed.iter().cloned())
                };
                let at = before.iter().position(same).context("no alternative with a statement there")?;
                let id = alternative_id(&known.name, before.len() + i);
                as_blocks.push((id, alternative_id(&known.name, at)));
            }
        }
        if self.sloppy {
            let error = parse::error("error if IsStrict(thisNode) is true")?;
            items.push(Item::Errors(vec![more.clone()], vec![error]));
        }
        let all = before.into_iter().chain(more.each()).collect();
        known.alternatives = grammar::Alternatives::Lines(all);
        Ok(())
    }
}

/// New steps for an abstract operation take the place of those in the main text. Its header there has
/// the types.
fn redefine(main: &mut [Transcribed], annex: &mut [Transcribed]) -> Result<()> {
    for item in annex.iter_mut().flat_map(|part| &mut part.clauses).flat_map(|clause| &mut clause.items) {
        let Item::Algorithm(header, _) = item else { continue };
        if header.kind != Kind::Redefinition {
            continue;
        }
        let mut found = None;
        for clause in main.iter_mut().flat_map(|part| &mut part.clauses) {
            let same = |item: &Item| matches!(item, Item::Algorithm(h, _) if h.name == header.name);
            if let Some(at) = clause.items.iter().position(same) {
                found = Some(clause.items.remove(at));
            }
        }
        let Some(Item::Algorithm(old, _)) = found else { bail!("no operation {} to redefine", header.name) };
        ensure!(old.params.len() == header.params.len(), "other parameters: {}", header.name);
        let params = old.params.iter().zip(&header.params).map(|(old, new)| {
            Term::node("param", vec![old.parts()[0].clone(), new.parts()[1].clone(), old.parts()[2].clone()])
        });
        *header = Header { params: params.collect(), ..old };
    }
    Ok(())
}

/// The rules and early errors of the main text that the annex has others for, or whose alternative is
/// not in the grammar with the annex, are left out.
fn override_rules(main: &mut [Transcribed], annex: &[Transcribed], changed: &BTreeSet<String>) -> Result<()> {
    let view: Vec<&Transcribed> = main.iter().chain(annex).collect();
    let all = Alternatives::new(productions(&view))?;
    let mut others: BTreeSet<Key> = BTreeSet::new();
    each_rule(annex, |operation, productions| {
        for case in all.cases(productions)? {
            others.insert((operation.map(str::to_string), case.alternative));
        }
        Ok(())
    })?;
    // A rule of the main text is for every alternative with its right-hand side. The annex splits some in two,
    // `[+U] Assertion` and `[~U] Assertion`; the rule stays for those that the annex has no rule for.
    let keep = |operation: Option<&str>, production: &Production| -> Result<Vec<Production>> {
        let mut out = Vec::new();
        for written in production.each() {
            let found = all.find(production, &written)?;
            ensure!(
                !found.is_empty() || changed.contains(&production.name),
                "no alternative `{}` of `{}`",
                grammar::show_alternative(&written),
                production.name
            );
            let several = found.len() > 1;
            for (defined, case) in found {
                if !others.contains(&(operation.map(str::to_string), case.alternative)) {
                    let guards = if several { defined.guards.clone() } else { written.guards.clone() };
                    let alternatives =
                        grammar::Alternatives::Lines(vec![Alternative { guards, ..written.clone() }]);
                    out.push(Production { alternatives, ..production.clone() });
                }
            }
        }
        Ok(out)
    };
    let left = |operation: Option<&str>, productions: &[Production]| -> Result<Vec<Production>> {
        let left = productions.iter().map(|p| keep(operation, p)).collect::<Result<Vec<_>>>()?;
        Ok(left.concat())
    };
    for clause in main.iter_mut().flat_map(|part| &mut part.clauses) {
        let mut operation: Option<String> = None;
        let mut items = Vec::new();
        for item in std::mem::take(&mut clause.items) {
            if let Some(name) = operation_of(&item) {
                operation = Some(name.to_string());
            }
            match item {
                Item::Rule(productions, steps) => {
                    let left = left(operation.as_deref(), &productions)?;
                    if !left.is_empty() {
                        items.push(Item::Rule(left, steps));
                    }
                }
                Item::Errors(productions, errors) => {
                    let left = left(None, &productions)?;
                    if !left.is_empty() {
                        items.push(Item::Errors(left, errors));
                    }
                }
                other => items.push(other),
            }
        }
        clause.items = items;
    }
    Ok(())
}

/// The operation whose rules come after an item.
fn operation_of(item: &Item) -> Option<&str> {
    match item {
        Item::Rules(name, _) => Some(name),
        Item::Algorithm(Header { kind: Kind::Sdo, name, .. }, _) => Some(name),
        _ => None,
    }
}

/// Visit the rules, with their operation, and the early errors, without one.
fn each_rule(
    parts: &[Transcribed],
    mut visit: impl FnMut(Option<&str>, &[Production]) -> Result<()>,
) -> Result<()> {
    for clause in parts.iter().flat_map(|part| &part.clauses) {
        let mut operation = None;
        for item in &clause.items {
            operation = operation_of(item).or(operation);
            match item {
                Item::Rule(productions, _) => visit(operation, productions)?,
                Item::Errors(productions, _) => visit(None, productions)?,
                _ => {}
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{Files, Target, generate};

    const MAIN: &str = "\
clause sec-a

  grammar
    If :
      `if` Statement `else` Statement
      `if` Statement

    Statement :
      `;`

    Item ::
      `old`

  sdo Size(): integer

  rule If : `if` Statement `else` Statement
    return 2

  rule If : `if` Statement
    return Size of |Statement|

  rule Item :: `old`
    return 3

  operation Twice(n: integer): integer
    return n + n

  operation Items(n: Parse Node): integer
    let found = all i in #nodesIn(symbol |Item|, n) satisfying (i derives ⟨Item :: `old`⟩)
    return #listLength(found)
";

    const ANNEX: &str = "\
clause sec-b

  extension
    where augments(symbol |If|, ~sec-a~)
    where block(symbol |Function|)
    If :
      `if` Function `else` Statement
      `if` Function

  extension
    where extends(~sec-a~)
    Item ::
      `new`
      `old`

    Function :
      `function`

    Kind :
      `if` Statement `else` Statement
      `new`

    Wrapped :
      Function

  rules Size

  rule Item :: `old`
    return 4

  redefinition Twice(m)
    return 2 * m

  rules Size
    where ruleLike(⟨Wrapped : Function⟩, ⟨If : `if` Statement⟩, symbol |Function|, symbol |Statement|)
    where rulesLikeOthers(symbol |Kind|, symbol |If|, ⟨If : `if` Statement⟩)

  defaults
    where meansAlso(⟨Item :: `old`⟩, ⟨Kind : `new`⟩)
";

    fn part(id: &str, text: &str) -> Transcribed {
        let clauses = crate::file::parse(text).expect("the notation reads");
        assert_eq!(crate::file::show(&clauses), text);
        let words = crate::layout::Words::default();
        Transcribed { id: id.into(), top: id.into(), clauses, layout: String::new(), words }
    }

    fn generated() -> Files {
        let book = crate::phrase::Phrasebook::parse("[atom]\n@var($x)\n  _$x_\n").expect("it reads");
        let target = Target { namespace: "Test.Gen", title: "A test" };
        generate(&target, &book, &[&part("sec-a", MAIN)], &[&part("sec-b", ANNEX)]).expect("it generates")
    }

    /// spec 010 FR2: no steps use a name after a loop has written over it: those of a rule, which has the parameters of its operation, the
    /// default steps of an operation that a host has, and those that make the value of a property neither.
    #[test]
    fn every_kind_of_steps_is_checked_for_loops() {
        let book = crate::phrase::Phrasebook::parse("[atom]\n@var($x)\n  _$x_\n").expect("it reads");
        let target = Target { namespace: "Test.Gen", title: "A test" };
        let made = |after: &str| {
            let steps = format!("    for each n in « 1 » do perform Size(n)\n    return {after}\n");
            let more = [
                format!("  sdo Weight(n: integer): integer\n\n  rule If : `if` Statement\n{steps}"),
                format!("  host operation HostSize(n: integer): integer\n{steps}"),
                format!("  operation Size(n: integer): integer\n{steps}"),
            ];
            more.map(|item| {
                let grammar = MAIN.split("\n    Item ::").next().expect("the first productions");
                let text = format!("{grammar}\n{item}").replace("\n\n\n", "\n\n");
                generate(&target, &book, &[&part("sec-a", &text)], &[])
            })
        };
        for files in made("0") {
            assert!(files.is_ok(), "{files:?}");
        }
        for files in made("n") {
            let error = format!("{:#}", files.expect_err("it uses the last of them"));
            assert!(error.contains("step 2 uses _n_ after a loop"), "{error}");
        }
    }

    /// spec 010 FR2: an annex adds alternatives and takes the place of productions, rules and
    /// algorithms, and an alternative with a function declaration is processed as the one with a
    /// statement.
    #[test]
    fn an_annex_changes_what_it_defines() {
        let files = generated();
        let has = |file: &str, text: &str| assert!(files[file].contains(text), "{text} in {}", files[file]);
        has("AnnexB/Program.lean", ".node n%\"If.4\" n%\"If.2\"");
        has("AnnexB/Program.lean", ".node n%\"If.3\" n%\"If.1\"");
        has("AnnexB/Clauses.lean", "def «EarlyErrors@If.3»");
        // Another place among the alternatives, and other steps.
        has(
            "AnnexB/Clauses.lean",
            "def «Size@Item.2» : Body :=\n  .steps [.return_ 0x01 (.lit (.math 4 1))]",
        );
        // The parameter has the type it has in the main text.
        has("AnnexB/Clauses.lean", "def «Twice» : Alg :=");
        has("AnnexB/Clauses.lean", "n%\"m\"");
        assert!(!files["AnnexB/Program.lean"].contains("Size@Item.1"));
    }

    /// spec 010 FR2: a sentence of an annex gives rules of the main text to other alternatives, with one
    /// nonterminal for another, and widens what an algorithm looks for.
    #[test]
    fn an_annex_has_rules_like_others() {
        let clauses = &generated()["AnnexB/Clauses.lean"];
        let lean = clauses.split_whitespace().collect::<Vec<_>>().join(" ");
        for said in [
            "def «Size@Wrapped.1» : Body := .steps [.return_ 0x01 (.sdo n%\"Size\" (.child n%\"Function\" 0) [])]",
            "def «Size@Kind.1» : Body := .steps [.return_ 0x01 (.lit (.math 2 1))]",
            ".prim .listConcat [ .prim .nodesIn [.lit (.nonterminal n%\"Item\"), .var n%\"n\"], \
             .prim .nodesIn [.lit (.nonterminal n%\"Kind\"), .var n%\"n\"]]",
            "(.isInstanceOf (.var n%\"i\") [{ alt := n%\"Item.2\" }, { alt := n%\"Kind.2\" }])",
        ] {
            assert!(lean.contains(said), "{said} in {lean}");
        }
        assert!(!lean.contains("Size@Kind.2"), "that rule is not for others: {lean}");
    }

    /// spec 010 FR2 (§B.1.2): the annex can have an alternative of the main text twice, for one value of a
    /// grammatical parameter each. The rule and the early errors of the main text are for both then, but for one
    /// that the annex has its own rule for.
    #[test]
    fn a_rule_stays_for_every_alternative_it_is_about() {
        let main = "\
clause sec-a

  grammar
    Term[U] ::
      `x`
      `y`

  errors Term :: `y`
    error if true is false

  sdo Size(): integer

  rule Term :: `x`
    return 1

  rule Term :: `y`
    return 2

  operation IsX(n: Parse Node): Boolean
    if n derives ⟨Term :: `x`⟩ then return true
    return false
";
        let annex = "\
clause sec-b

  extension
    where extends(~sec-a~)
    Term[U] ::
      [+U] `x`
      [+U] `y`
      [~U] `x`
      [~U] `y`

  rules Size

  rule Term :: [~U] `y`
    return 3
";
        let book = crate::phrase::Phrasebook::parse("[atom]\n@var($x)\n  _$x_\n").expect("it reads");
        let target = Target { namespace: "Test.Gen", title: "A test" };
        let files = generate(&target, &book, &[&part("sec-a", main)], &[&part("sec-b", annex)]);
        let files = files.expect("it generates");
        let lean = |file: &str| files[file].split_whitespace().collect::<Vec<_>>().join(" ");
        let (clauses, program) = (lean("AnnexB/Clauses.lean"), lean("AnnexB/Program.lean"));
        let has = |lean: &str, said: &str| assert!(lean.contains(said), "{said} in {lean}");
        // The rule of the main text is one definition, in the table for two alternatives.
        for (alternative, rule) in [(1, 1), (2, 2), (3, 1), (4, 4)] {
            has(&program, &format!("n%\"Term.{alternative}\" [ {{ alg := {{ id := n%\"Size@Term.{rule}\","));
        }
        has(&clauses, "def «Size@Term.4» : Body := .steps [.return_ 0x01 (.lit (.math 3 1))]");
        has(&clauses, "(.isInstanceOf (.var n%\"n\") [{ alt := n%\"Term.1\" }, { alt := n%\"Term.3\" }])");
        for alternative in [2, 4] {
            let rules = "[{ clause := n%\"sec-a\", rules := «EarlyErrors@Term.2» }]";
            has(&program, &format!("n%\"Term.{alternative}\" {rules}"));
        }
    }

    /// spec 010 FR2 (§B.1.2): in the program with Annex B, an alternative that is one of the main text but for its
    /// guards has a rule of each operation that has one for it there, and early errors where it has some.
    #[test]
    fn alternatives_of_the_annex_have_the_rules_of_the_main_text() {
        /// The alternatives that the rules are for, with their operation; early errors have none.
        fn covered(parts: &[&Transcribed]) -> BTreeSet<Key> {
            let all = Alternatives::new(productions(parts)).expect("the grammar reads");
            let mut out = BTreeSet::new();
            for part in parts {
                each_rule(std::slice::from_ref(*part), |operation, productions| {
                    for case in all.cases(productions)? {
                        out.insert((operation.map(str::to_string), case.alternative));
                    }
                    Ok(())
                })
                .expect("the rules are for alternatives");
            }
            out
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec-data/ecma262");
        for data in std::fs::read_dir(root).expect("there are editions") {
            let data = data.expect("the entry reads").path();
            let name = data.file_name().expect("an edition has a name").to_string_lossy().into_owned();
            let edition = crate::edition::Edition {
                data,
                ..crate::edition::Edition::new(&name, std::path::Path::new(""))
            };
            if !edition.is_committed() {
                continue;
            }
            let parts = edition.read().expect("the transcription reads");
            let (main, annex): (Vec<_>, Vec<_>) = parts.iter().partition(|part| !part.in_annex());
            let merged = merge(&main, &annex).expect("the annex fits");
            let plain = covered(&main);
            let rules = covered(&merged.parts.iter().collect::<Vec<_>>());
            // What an alternative is without its guards, arguments and restrictions, compared here and not by the
            // code that finds the alternatives of a rule.
            fn bare(alternative: &Alternative) -> Vec<String> {
                let symbols = alternative.symbols.iter().filter(|s| !matches!(s, Symbol::OnlyIf(_)));
                symbols
                    .map(|s| s.nonterminal().map_or_else(|| grammar::show_symbol(s), str::to_string))
                    .collect()
            }
            fn productions<'a>(parts: impl Iterator<Item = &'a Transcribed>) -> Vec<&'a Production> {
                let items = parts.flat_map(|part| &part.clauses).flat_map(|clause| &clause.items);
                let grammars = items.filter_map(|item| match item {
                    Item::Grammar(productions) => Some(productions),
                    _ => None,
                });
                grammars.flatten().collect()
            }
            let all = productions(merged.parts.iter());
            let mut looked_at = 0;
            for old in productions(main.iter().copied()) {
                let new =
                    all.iter().find(|p| p.name == old.name && p.colons == old.colons).expect("it is there");
                for (i, written) in old.each().iter().enumerate() {
                    let id = alternative_id(&old.name, i);
                    let same = new.each().into_iter().enumerate().filter(|(_, a)| bare(a) == bare(written));
                    let same: Vec<String> = same.map(|(j, _)| alternative_id(&new.name, j)).collect();
                    for (operation, _) in plain.iter().filter(|(_, alternative)| *alternative == id) {
                        for alternative in &same {
                            let key = (operation.clone(), alternative.clone());
                            assert!(rules.contains(&key), "no rule {key:?}, there was one for {id}");
                            looked_at += 1;
                        }
                    }
                }
            }
            assert!(looked_at > 1000, "{looked_at} rules");
        }
    }

    /// spec 010 FR2: the program with an annex says nothing again that the annex leaves as it is.
    #[test]
    fn an_annex_repeats_nothing() {
        let files = generated();
        for (file, name) in [
            ("AnnexB/Grammar.lean", "«Statement»"),
            ("AnnexB/Clauses.lean", "«Size@If.1»"),
            ("AnnexB/Program.lean", "schemas"),
        ] {
            assert!(!files[file].contains(&format!("def {name} ")), "{}", files[file]);
        }
        assert!(files["Program.lean"].contains("Size@Item.1"));
        assert!(files["Clauses/A.lean"].contains("def «Size@Item.1»"));
    }
}
