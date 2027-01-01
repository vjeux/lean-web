//! Later texts: what a proposal, the standard's draft after an edition, or another standard adds to the edition and puts in the place of something
//! in it (spec 010 FR10). They come in layers (`layers.rs`), each a program of its own around that of the edition with Annex B: `AnnexB.Later`,
//! which every profile but `strict-spec` runs, is one. The programs without a text are the same whether it is there or not.
//!
//! What a text changes is of the edition, or of another text that it is after (`Edition::after`): a clause is known by its id and by the text that it
//! is of, since two texts can use one id.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::{self, Production};

use crate::corrections::Correction;
use crate::edition::{Gone, Transcribed};
use crate::file::{self, Clause, Header, Item, Kind, Of};
use crate::instances;
use crate::places;
use crate::print;
use crate::program::{OWN, alg_id};
use crate::term::{Line, Term};

/// A later text as the program takes it.
#[derive(Clone)]
pub struct Later {
    /// The name of its directory in `spec-data/`, `temporal` or `ecma402/13`.
    pub name: String,
    /// The texts that it comes after, by their names, the edition first.
    pub after: Vec<String>,
    /// Which of these each of their clauses is of, by the ids.
    pub whose: BTreeMap<String, String>,
    pub parts: Vec<Transcribed>,
    /// Of the clauses that it shows only in part, what it shows of them as they were before its changes.
    pub shown: Vec<Clause>,
    /// The operations of our own that its phrasebook has.
    pub ours: Option<Transcribed>,
    /// Those that it asks of the host in passing, each with its clause (`[host]`).
    pub host: Vec<(String, Header)>,
    pub instead: Vec<Instead>,
    /// The clauses of the others that it takes away.
    pub gone: Vec<Gone>,
    /// The corrections of clauses that it says nothing about: its changes elsewhere need them.
    pub elsewhere: Vec<Correction>,
    /// The clauses of which it shows only a part, by their own ids, as `about.txt` says. None of a whole standard that is read for some clauses: it shows all.
    pub shows_some: Option<BTreeSet<String>>,
    /// The clauses that were written for another edition of the one that they change (`older` in `about.txt`): they add the items that the text puts into them, a rule or a table that neither
    /// they had before nor the clause has that is there, and a correction puts each of their other changes onto what is there.
    pub older: BTreeSet<String>,
    /// Those of them whose changes the clause of today has already, each with the reason (`there-by-now: <clause>, <why>` in `about.txt`).
    pub there_by_now: BTreeSet<String>,
    /// The clause of today that such a one stands for, where neither its id nor its heading says so (`stands-for: <clause> <clause of today>`).
    pub stands_for: BTreeMap<String, String>,
    /// The clauses that show only the rows that a table gets (`adds-rows` in `about.txt`), and not by a mark that these are new.
    pub adds_rows: BTreeSet<String>,
    /// What it shows of each clause with its changes undone (`defined_in`): what is there, and not in the clause any more, is taken out.
    pub names_shown: BTreeMap<String, BTreeSet<String>>,
}

/// A production that a text has in the place of the edition's, where only its words say so.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instead {
    pub name: String,
    /// The clause of the edition that has the old one.
    pub clause: String,
    /// Made of the old one, so that somebody looks at it again when the edition has another.
    pub number: String,
}

/// A part of a program, and the later text that it is of, if it is of one.
#[derive(Clone)]
pub struct Part {
    pub of: Option<String>,
    pub part: Transcribed,
    /// The clauses in it that took the place of others, by their ids, each with the text that it is of.
    taken: BTreeMap<String, String>,
}

impl Part {
    pub fn new(of: Option<String>, part: Transcribed) -> Part {
        Part { of, part, taken: BTreeMap::new() }
    }

    /// The later text that a clause in it is of.
    fn text_of(&self, clause: &Clause) -> Option<&str> {
        self.taken.get(&clause.id).or(self.of.as_ref()).map(String::as_str)
    }
}

/// What texts have changed: the clause or the production, with its text, and which text did, and whether it only added something.
type Changed = BTreeMap<String, (String, bool)>;

/// What the names of types mean that the phrasebook of a text explains. A program with several texts has none of these names, but what each text means
/// by its own: one can call a kind of String what is a kind of Record in another.
pub struct Meanings<'a>(pub &'a [(String, Term)]);

impl Meanings<'_> {
    fn of(&self, term: &Term) -> Term {
        let all = |parts: &[Term]| parts.iter().map(|part| self.of(part)).collect::<Vec<_>>();
        match term {
            Term::Node("tname", parts) => {
                let meaning = self.0.iter().find(|(name, _)| name == parts[0].text());
                meaning.map_or(term.clone(), |(_, meaning)| self.of(meaning))
            }
            Term::Node(head, parts) => Term::Node(head, all(parts)),
            Term::List(parts) => Term::List(all(parts)),
            Term::Word(_) | Term::Meta(_) => term.clone(),
        }
    }

    /// Put them in the place of the names, wherever the text has one.
    pub fn put_in(&self, part: &mut Transcribed) {
        for item in part.clauses.iter_mut().flat_map(|clause| &mut clause.items) {
            *item = item.map_terms(&|term| self.of(term));
        }
    }

    /// The operations that the phrasebook asks of the host, from its lines.
    pub fn of_host(&self, lines: &[(String, String)]) -> Result<Vec<(String, Header)>> {
        let one = |(clause, line): &(String, String)| {
            Ok((clause.clone(), file::header(line)?.map_terms(&|term| self.of(term))))
        };
        lines.iter().map(one).collect()
    }
}

/// The names of everything that the parts define and that has to be there once.
fn defined(parts: &[Part]) -> Result<BTreeSet<String>> {
    let items = parts.iter().flat_map(|one| &one.part.clauses).flat_map(|clause| &clause.items);
    Ok(items.map(defined_by).collect::<Result<Vec<_>>>()?.into_iter().flatten().collect())
}

/// What an item defines that has to be there once.
fn defined_by(item: &Item) -> Result<Vec<String>> {
    let mut out = match item {
        Item::Grammar(productions) => {
            productions.iter().map(|production| format!("|{}|", production.name)).collect()
        }
        // Annex B has other steps for an operation of the main text, which are not another operation.
        Item::Algorithm(header, _) if header.kind == Kind::Redefinition => vec![],
        Item::Algorithm(header, _) => vec![alg_id(header)?],
        Item::Property(path, ..) => vec![format!("the property {path}")],
        Item::Members(members) => vec![format!("the {} of {}", members.kind, members.of)],
        Item::Abstract(of, _) => vec![format!("the abstract methods of {of}")],
        Item::Object(name, _) => vec![format!("the object %{name}%")],
        Item::Closure(kind) => vec![format!("the closures {}", kind.parts()[0].text())],
        Item::Constants(facts) => facts
            .iter()
            .map(|fact| format!("the constant {}", print::expr(&fact.parts()[1].parts()[0])))
            .collect(),
        Item::Defaults(_) => vec!["what holds for all built-in objects".to_string()],
        // Two texts can have early errors for one alternative, and all of them hold. Two rules of one operation for the same alternative are found
        // where the program lists them (`program::operations`).
        Item::Errors(..) | Item::Rules(..) | Item::Rule(..) | Item::Extension(..) | Item::Table(_) => vec![],
    };
    out.extend(item.table().map(|table| table.id.clone()));
    Ok(out)
}

/// What the items of a clause define, each by a name: also the rules and the early errors, by the alternatives that they are for.
pub fn defined_in(items: &[Item]) -> Result<BTreeSet<String>> {
    let mut out = BTreeSet::new();
    let mut operation = String::new();
    for item in items {
        match item {
            Item::Algorithm(header, _) if header.kind == Kind::Sdo => operation = header.name.clone(),
            Item::Rules(name, _) => operation = name.clone(),
            Item::Rule(productions, _) => {
                out.extend(productions.iter().flat_map(|one| rule_names(&operation, one)))
            }
            Item::Errors(productions, _) => {
                out.extend(productions.iter().flat_map(|one| rule_names(ERRORS, one)))
            }
            _ => {}
        }
        out.extend(defined_by(item)?);
    }
    Ok(out)
}

/// How the early errors for an alternative are called among what a clause defines.
const ERRORS: &str = "the early errors";

fn rule_names(operation: &str, production: &Production) -> Vec<String> {
    grammar::show_lines(production).into_iter().map(|line| format!("{operation} of {line}")).collect()
}

/// The only operation of the old items, when the new ones have only one too: it has another name now, as `ModuleRequestsKeyEqual` in the place of
/// `ModuleRequestsEqual`.
fn renamed(new: &[Item], old: &[Item]) -> Result<Vec<String>> {
    let operations = |items: &[Item]| -> Vec<Item> {
        let is_one = |item: &&Item| matches!(item, Item::Algorithm(header, _) if header.kind != Kind::Sdo);
        items.iter().filter(is_one).cloned().collect()
    };
    match (&operations(new)[..], &operations(old)[..]) {
        ([_], [old]) => defined_by(old),
        _ => Ok(vec![]),
    }
}

/// What of the old items is not among these names, in a clause that shows only a part of another one: productions, rules, tables and whatever else.
fn not_among(names: &BTreeSet<String>, old: &[Item]) -> Result<Vec<Item>> {
    let mut out = Vec::new();
    let mut operation = String::new();
    for item in old {
        let left = |productions: &[Production], operation: &str| -> Vec<Production> {
            let apart = productions.iter().cloned().flat_map(Production::apart);
            apart.filter(|one| rule_names(operation, one).iter().any(|name| !names.contains(name))).collect()
        };
        match item {
            Item::Grammar(productions) => {
                let left: Vec<Production> = productions
                    .iter()
                    .filter(|one| !names.contains(&format!("|{}|", one.name)))
                    .cloned()
                    .collect();
                out.extend((!left.is_empty()).then_some(Item::Grammar(left)));
            }
            Item::Rule(productions, steps) => {
                let left = left(productions, &operation);
                out.extend((!left.is_empty()).then(|| Item::Rule(left, steps.clone())));
            }
            Item::Errors(productions, errors) => {
                let left = left(productions, ERRORS);
                out.extend((!left.is_empty()).then(|| Item::Errors(left, errors.clone())));
            }
            Item::Rules(name, _) => {
                operation = name.clone();
                out.push(item.clone());
            }
            Item::Algorithm(header, _) if header.kind == Kind::Sdo => {
                operation = header.name.clone();
                // The operation is the one that the new clause has a header for, or else it stays with its own.
                let is_there = defined_by(item)?.iter().any(|name| names.contains(name));
                out.push(if is_there { Item::Rules(operation.clone(), vec![]) } else { item.clone() });
            }
            _ => {
                let own = defined_by(item)?;
                out.extend(own.iter().any(|name| !names.contains(name)).then(|| item.clone()));
            }
        }
    }
    // An operation of which no rule is left needs no header.
    let is_head = |item: &Item| matches!(item, Item::Rules(..));
    let is_rule = |item: &Item| matches!(item, Item::Rule(..));
    let needed: Vec<bool> =
        (0..out.len()).map(|i| !is_head(&out[i]) || out.get(i + 1).is_some_and(is_rule)).collect();
    Ok(out.into_iter().zip(needed).filter(|(_, needed)| *needed).map(|(item, _)| item).collect())
}

/// How a text is called where something is wrong: `the edition` for that of the program that all texts are for.
fn called(text: Option<&str>) -> &str {
    text.unwrap_or("the edition")
}

/// Put later texts into the parts of a program, whose phrasebook declares these operations too.
pub fn merge(parts: &mut Vec<Part>, texts: &[Later], declared: &BTreeSet<String>) -> Result<()> {
    let known = defined(parts)?;
    let mut changed = Changed::new();
    for text in texts {
        put_in(parts, text, &mut changed).with_context(|| format!("in the text {}", text.name))?;
    }
    let left_out = stand_ins_go(parts);
    if !left_out.is_empty() {
        println!("our own steps are not used where a text has the operation: {}", left_out.join(", "));
    }
    // Only now, because a text can take away what one before it has as well as another. What two have stays in the first.
    for text in texts.iter().rev() {
        is_there_once(parts, text).with_context(|| format!("in the text {}", text.name))?;
    }
    all_called_are_there(parts, declared)?;
    let now = defined(parts)?;
    let gone = |name: &str| known.contains(&format!("|{name}|")) && !now.contains(&format!("|{name}|"));
    let all: Vec<Transcribed> = parts.iter().map(|one| one.part.clone()).collect();
    for (name, by) in instances::uses(&all) {
        ensure!(!gone(&name), "|{}| still has |{name}|, and nothing defines it any more", by[0].0);
    }
    Ok(())
}

/// Note that a text changes something that a clause of another one has, and give the later text that this one is, if it is no edition. No text that
/// this one does not come after may have changed the same, but that two can add rows to one table.
fn change(
    changed: &mut Changed,
    text: &Later,
    clause: &str,
    what: &str,
    adds: bool,
) -> Result<Option<String>> {
    let of = text.whose.get(clause).with_context(|| format!("no text before it has {clause}"))?;
    let of = (text.after.first() != Some(of)).then(|| of.clone());
    let what = format!("{what} of {}", called(of.as_deref()));
    if let Some((other, _)) =
        changed.get(&what).filter(|(other, added)| !text.after.contains(other) && !(adds && *added))
    {
        bail!("it changes {what}, and {other} does too");
    }
    changed.insert(what, (text.name.clone(), adds));
    Ok(of)
}

/// Where the clause of a text with an id is: the part, and the place in it.
fn place_of(parts: &[Part], of: Option<&str>, id: &str) -> Option<(usize, usize)> {
    let in_part = |(i, one): (usize, &Part)| {
        let is_it = |clause: &Clause| clause.id == id && one.text_of(clause) == of;
        Some((i, one.part.clauses.iter().position(is_it)?))
    };
    parts.iter().enumerate().find_map(in_part)
}

/// Change the parts of a program as a text says, and add what is new in it.
fn put_in(parts: &mut Vec<Part>, text: &Later, changed: &mut Changed) -> Result<()> {
    for Gone { clause, text: name, struck } in &text.gone {
        let of = change(changed, text, clause, clause, false)?;
        ensure!(text.whose[clause] == *name, "{clause} is of {}, and not of {name}", called(of.as_deref()));
        let mut found = false;
        while let Some((part, at)) = place_of(parts, of.as_deref(), clause) {
            parts[part].part.clauses.remove(at);
            found = true;
        }
        // It can strike one that only has words.
        let whose = called(of.as_deref());
        ensure!(found || struck.is_some(), "it takes {clause} of {whose} away, which defines nothing");
    }
    for Instead { name, clause, number } in &text.instead {
        let of = change(changed, text, clause, &format!("|{name}|"), false)?;
        let whose = called(of.as_deref());
        let (part, at) = place_of(parts, of.as_deref(), clause)
            .with_context(|| format!("the clause {clause} of {whose} defines nothing"))?;
        let mut gone = Vec::new();
        for item in &mut parts[part].part.clauses[at].items {
            if let Item::Grammar(productions) = item {
                gone.extend(productions.extract_if(.., |production| production.name == *name));
            }
        }
        ensure!(!gone.is_empty(), "the clause {clause} of {whose} has no production {name}");
        let there = places::number_of(&grammar::show_productions(&gone).join("\n"));
        ensure!(
            there == *number,
            "the production {name} of {whose} has the number {there}, and not {number}"
        );
    }
    let mut own = Vec::new();
    // The clauses that keep something of the ones that they are in the place of.
    let mut kept: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for part in &text.parts {
        let mut new = Vec::new();
        for clause in &part.clauses {
            let one = Clause { of: None, ..clause.clone() };
            // `about.txt` can say which clause of today an older one stands for.
            let named = text.stands_for.get(&clause.id);
            let named = named.map(|of| Of { clause: of.clone(), adds: false, is_said: false });
            let Some(what) = clause.of.as_ref().or(named.as_ref()) else {
                new.push(one);
                continue;
            };
            // What is there by now is no change, and another text can change it.
            if text.there_by_now.contains(&clause.id) {
                let corrected = text.elsewhere.iter().find(|correction| correction.clause == what.clause);
                ensure!(
                    corrected.is_none(),
                    "about.txt says that all changes of {} are there by now, and a correction changes it",
                    clause.id
                );
                continue;
            }
            // One that only gets rows by a correction adds, too.
            let mut own =
                text.elsewhere.iter().filter(|correction| correction.clause == what.clause).peekable();
            let only_rows =
                text.older.contains(&clause.id) && own.peek().is_some() && own.all(Correction::adds_rows);
            let adds = what.adds || only_rows || text.adds_rows.contains(&clause.id);
            let of = change(changed, text, &what.clause, &what.clause, adds)?;
            // What the other text only has in words is nothing that something could take the place of.
            let Some((part, at)) = place_of(parts, of.as_deref(), &what.clause) else {
                // What an older clause has can be in another one by now.
                match text.older.contains(&clause.id) && !one.items.is_empty() {
                    true => stands_elsewhere(parts, text, &one)?,
                    false => new.push(one),
                }
                continue;
            };
            let part = &mut parts[part];
            if text.older.contains(&clause.id) {
                let old = &mut part.part.clauses[at].items;
                // It shows a rule of |ImportDeclaration| as that was without its |WithClause|: this is nothing new.
                let shown = text.names_shown.get(&clause.id).into_iter().flatten().cloned();
                let new = not_among(&defined_in(old)?.into_iter().chain(shown).collect(), &one.items)?;
                let is_changed = text.elsewhere.iter().any(|correction| correction.clause == what.clause);
                ensure!(
                    is_changed || !new.is_empty(),
                    "{} is older than {} there, and neither adds something to it nor has a correction of it: a change got lost",
                    clause.id,
                    what.clause
                );
                old.extend(new);
                continue;
            }
            match adds {
                true => one.items.iter().try_for_each(|item| add(&mut part.part.clauses[at], item))?,
                false => {
                    part.taken.insert(one.id.clone(), text.name.clone());
                    let old = std::mem::replace(&mut part.part.clauses[at], one);
                    let new = &mut part.part.clauses[at];
                    let shown = text.shown.iter().find(|shown| shown.id == new.id);
                    goes_on(&old, new, shown).with_context(|| format!("in {}", new.id))?;
                    if text.shows_some.is_some() {
                        // What it does not show stays, but for what it takes out.
                        let mut names = defined_in(&new.items)?;
                        for id in [&clause.id, &what.clause] {
                            names.extend(text.names_shown.get(id).into_iter().flatten().cloned());
                        }
                        names.extend(renamed(&new.items, &old.items)?);
                        let stays = not_among(&names, &old.items)?;
                        // Nobody has to say that a table is still there which the new steps look something up in.
                        let looked = |item: &&Item| {
                            item.table().is_some_and(|table| looks_up_in(&new.items, &table.id))
                        };
                        let others: Vec<Item> = stays.iter().filter(|item| !looked(item)).cloned().collect();
                        if !others.is_empty() {
                            kept.insert(clause.id.clone(), defined_in(&others)?.into_iter().collect());
                        }
                        new.items.extend(stays);
                        continue;
                    }
                    // A table that the new steps still look something up in stays, though the text does not show it again.
                    let looked =
                        |item: &Item| item.table().is_some_and(|table| looks_up_in(&new.items, &table.id));
                    let has = |item: &Item| {
                        new.items.iter().any(|new| new.table().map(|t| &t.id) == item.table().map(|t| &t.id))
                    };
                    let stays: Vec<Item> =
                        old.items.into_iter().filter(|item| looked(item) && !has(item)).collect();
                    new.items.extend(stays);
                }
            }
        }
        own.push(Part::new(Some(text.name.clone()), Transcribed { clauses: new, ..part.clone() }));
    }
    if let Some(shows_some) = &text.shows_some {
        if let Some((clause, stays)) = kept.iter().find(|(clause, _)| !shows_some.contains(*clause)) {
            let shown: Vec<&str> = stays.iter().take(3).map(String::as_str).collect();
            bail!(
                "{clause} shows only a part of the clause that it changes: `shows-some: {clause}` in about.txt says that the rest stays: {}",
                shown.join(", ")
            );
        }
        if let Some(whole) = shows_some.iter().find(|clause| !kept.contains_key(*clause)) {
            bail!(
                "about.txt says that {whole} shows only a part of the clause that it changes, and nothing of that one stays"
            );
        }
    }
    own.extend(text.ours.clone().map(|ours| Part::new(Some(text.name.clone()), ours)));
    parts.extend(own.into_iter().filter(|one| !one.part.clauses.is_empty()));
    for correction in &text.elsewhere {
        // The last text that has something there: one after it can have the clause only for those that are in it.
        let of = text.whose.get(&correction.clause);
        let mut texts = of.into_iter().chain(text.after.iter().rev());
        let place = texts.find_map(|of| {
            let of = (text.after.first() != Some(of)).then_some(of.as_str());
            place_of(parts, of, &correction.clause)
        });
        let (part, _) = place.with_context(|| {
            format!(
                "nothing is left of {}, which the correction {} is about",
                correction.clause, correction.name
            )
        })?;
        let one = std::slice::from_mut(&mut parts[part].part);
        correction.apply(one).with_context(|| format!("the correction {}", correction.name))?;
    }
    Ok(())
}

/// Fail unless clauses that are there have all that an older clause defines, and corrections change these.
fn stands_elsewhere(parts: &[Part], text: &Later, older: &Clause) -> Result<()> {
    for name in defined_in(&older.items)? {
        let mut clauses = parts.iter().flat_map(|one| &one.part.clauses);
        let has = |clause: &&Clause| defined_in(&clause.items).is_ok_and(|names| names.contains(&name));
        let now = clauses.find(has).with_context(|| {
            format!("{} was written for an older edition, and nothing has {name} now", older.id)
        })?;
        ensure!(
            text.elsewhere.iter().any(|correction| correction.clause == now.id),
            "{} is in {} now, and no correction of that has what {} changes: a change got lost",
            name,
            now.id,
            older.id
        );
    }
    Ok(())
}

/// The steps of an algorithm of which a text shows only the beginning, with the note that the rest of it is unchanged (“Intl era and monthCode”,
/// CreateDateTimeFormat). `shown` has what it shows of the algorithm as that was before. The text can have been written for other steps than the ones that
/// are there by now, since a third one changes them, too: so what is new in it goes behind the same step as in the text, and all else stays, the parameters
/// that the third one added as well.
fn goes_on(old: &Clause, new: &mut Clause, shown: Option<&Clause>) -> Result<()> {
    fn algorithm_of<'a>(clause: &'a Clause, name: &str) -> Option<(&'a Header, &'a [Line])> {
        clause.items.iter().find_map(|item| match item {
            Item::Algorithm(header, steps) if header.name == name => Some((header, &steps[..])),
            _ => None,
        })
    }
    for item in &mut new.items {
        let Item::Algorithm(header, steps) = item else { continue };
        let Some(last) = steps.iter().position(is_unchanged) else { continue };
        ensure!(last + 1 == steps.len(), "something stands behind “{UNCHANGED}”");
        let (named, there) = algorithm_of(old, &header.name)
            .with_context(|| format!("nothing before has steps for {}", header.name))?;
        let shown = shown.and_then(|shown| algorithm_of(shown, &header.name));
        let (shown_as, shown) = shown.context("the text does not say what was there before")?;
        ensure!(
            header.params == shown_as.params,
            "it changes the parameters of {}, and shows a part of its steps",
            header.name
        );
        header.params.clone_from(&named.params);
        let gone = shown.iter().find(|step| !steps.contains(step));
        ensure!(
            gone.is_none(),
            "it takes out `{}`, and nobody has said what that means here",
            gone.map_or(String::new(), |line| print::step(&line.step))
        );
        let mut whole = there.to_vec();
        let mut before: Option<&Line> = None;
        for step in &steps[..last] {
            if !shown.contains(step) {
                let at = match before {
                    Some(before) => {
                        whole.iter().rposition(|line| line == before).with_context(|| {
                            format!(
                                "nothing there is `{}`, behind which something new stands",
                                print::step(&before.step)
                            )
                        })? + 1
                    }
                    None => 0,
                };
                whole.insert(at, step.clone());
            }
            before = Some(step);
        }
        *steps = whole;
    }
    Ok(())
}

/// How a text says that an algorithm goes on as it did.
const UNCHANGED: &str = "Rest of algorithm unchanged.";

fn is_unchanged(line: &Line) -> bool {
    line.step.is("note") && line.step.parts()[0].text() == UNCHANGED
}

/// Whether a text shows only the beginning of an algorithm of a clause.
pub fn is_shown_in_part(clause: &Clause) -> bool {
    clause
        .items
        .iter()
        .any(|item| matches!(item, Item::Algorithm(_, steps) if steps.iter().any(is_unchanged)))
}

/// Whether the steps of these items name a table.
fn looks_up_in(items: &[Item], table: &str) -> bool {
    fn in_term(term: &Term, table: &str) -> bool {
        matches!(term, Term::Node("enum", parts) if parts[0].text() == table)
            || term.parts().iter().any(|part| in_term(part, table))
    }
    fn in_lines(lines: &[Line], table: &str) -> bool {
        lines.iter().any(|line| in_term(&line.step, table) || in_lines(&line.body, table))
    }
    items.iter().any(|item| matches!(item, Item::Algorithm(_, steps) if in_lines(steps, table)))
}

/// Take away the operations of our own that stand in for one of another text, where the program has that text: they have the same header. Say which, for the
/// steps of the two can differ.
fn stand_ins_go(parts: &mut Vec<Part>) -> Vec<String> {
    let header = |item: &Item| match item {
        Item::Algorithm(header, _) if header.kind != Kind::Sdo => Some(header.clone()),
        _ => None,
    };
    let of_texts = parts.iter().filter(|one| one.part.id != OWN).flat_map(|one| &one.part.clauses);
    let theirs: Vec<Header> = of_texts.flat_map(|clause| &clause.items).filter_map(header).collect();
    let mut gone = Vec::new();
    for one in parts.iter_mut().filter(|one| one.part.id == OWN) {
        for clause in &mut one.part.clauses {
            clause.items.retain(|item| match header(item).filter(|own| theirs.contains(own)) {
                Some(own) => {
                    gone.push(own.name);
                    false
                }
                None => true,
            });
        }
        one.part.clauses.retain(|clause| !clause.items.is_empty());
    }
    parts.retain(|one| !one.part.clauses.is_empty());
    gone
}

/// Fail when a text defines what another part has. An operation with the same header and the same steps as one of another later text, or as one
/// of our own for the same words, is the same one, and stays there only once. A syntax-directed one is not: the rules after its header are of it.
fn is_there_once(parts: &mut Vec<Part>, text: &Later) -> Result<()> {
    let is_own = |one: &Part, clause: &Clause| one.text_of(clause) == Some(text.name.as_str());
    let mut others = Vec::new();
    for one in parts.iter() {
        let can_be_the_same = one.of.is_some() || one.part.id == OWN;
        let clauses = one.part.clauses.iter().filter(|clause| can_be_the_same && !is_own(one, clause));
        others.extend(
            clauses
                .flat_map(|clause| &clause.items)
                .filter(|item| matches!(item, Item::Algorithm(header, _) if header.kind != Kind::Sdo))
                .cloned(),
        );
    }
    for one in parts.iter_mut().filter(|one| one.of.as_ref() == Some(&text.name)) {
        let Part { part, taken, .. } = one;
        // One that took the place of another is in a part of the text that had it.
        for clause in part.clauses.iter_mut().filter(|clause| !taken.contains_key(&clause.id)) {
            clause.items.retain(|item| !others.contains(item));
        }
        part.clauses.retain(|clause| !clause.items.is_empty());
    }
    parts.retain(|one| one.of.is_none() || !one.part.clauses.is_empty());
    let mut known: BTreeMap<String, Option<&str>> = BTreeMap::new();
    let mut own = BTreeSet::new();
    for one in parts.iter() {
        for clause in &one.part.clauses {
            // The edition says in several clauses what an object is, and one of them can have another text now.
            let is_taken = one.taken.contains_key(&clause.id);
            let items = clause.items.iter().filter(|item| !(is_taken && matches!(item, Item::Object(..))));
            for name in items.map(defined_by).collect::<Result<Vec<_>>>()?.concat() {
                match is_own(one, clause) {
                    true => drop(own.insert(name)),
                    false => drop(known.insert(name, one.text_of(clause))),
                }
            }
        }
    }
    if let Some((twice, other)) = own.iter().find_map(|name| Some((name, known.get(name)?))) {
        let whose = called(*other);
        bail!("it defines {twice}, which {whose} has, and does not say what it takes the place of");
    }
    Ok(())
}

/// Fail when a clause or a production takes the place of one that is corrected: that correction is gone with it, but where the text shows only what it
/// changes and the rest stays. The text can have one with that name itself. `corrections` has those of every text, by its name. What goes for good needs none.
pub fn keeps_corrections(text: &Later, corrections: &BTreeMap<String, Vec<Correction>>) -> Result<()> {
    let of = |name: &str| corrections.get(name).map(Vec::as_slice).unwrap_or_default();
    let is_lost = |lost: &&Correction| !of(&text.name).iter().any(|own| own.name == lost.name);
    let of_clause = |clause: &str| -> Vec<&Correction> {
        let all = text.whose.get(clause).map_or(&[][..], |name| of(name));
        all.iter().filter(|correction| correction.clause == clause).collect()
    };
    for Instead { name, clause, .. } in &text.instead {
        let mut all = of_clause(clause).into_iter().filter(|one| one.production() == Some(name));
        if let Some(lost) = all.find(is_lost) {
            bail!("it takes the place of |{name}|, which the correction {} is about", lost.name);
        }
    }
    // One of which only the beginning is shown, or that was written for an older clause, leaves the one that is there, with its corrections.
    let leaves = |clause: &&Clause| is_shown_in_part(clause) || text.older.contains(&clause.id);
    let clauses = text.parts.iter().flat_map(|part| &part.clauses).filter(|clause| !leaves(clause));
    for of in clauses.filter_map(|clause| clause.of.as_ref()).filter(|of| !of.adds) {
        if let Some(lost) = of_clause(&of.clause).into_iter().find(is_lost) {
            bail!("it takes the place of {}, which the correction {} is about", of.clause, lost.name);
        }
    }
    Ok(())
}

/// Add an item to a clause of the edition: the rows of a table that it has to those, and anything else after the others.
pub fn add(old: &mut Clause, item: &Item) -> Result<()> {
    if let Item::Members(more) = item {
        let known = old.items.iter_mut().find_map(|old| match old {
            Item::Members(members) if members.kind == more.kind && members.of == more.of => Some(members),
            _ => None,
        });
        let Some(known) = known else {
            old.items.push(item.clone());
            return Ok(());
        };
        let twice = more.all.iter().find(|new| known.all.iter().any(|old| old.parts()[0] == new.parts()[0]));
        ensure!(twice.is_none(), "the {} of {} have {twice:?} already", more.kind, more.of);
        known.all.extend(more.all.iter().cloned());
        if let (Some(known), Some(more)) = (&mut known.table, &more.table) {
            known.rows.extend(more.rows.iter().cloned());
        }
        return Ok(());
    }
    if let Item::Abstract(of, more) = item
        && let Some(known) = old.items.iter_mut().find_map(|old| match old {
            Item::Abstract(known, methods) if known == of => Some(methods),
            _ => None,
        })
    {
        let twice = more.iter().find(|new| known.iter().any(|old| old.name == new.name));
        ensure!(twice.is_none(), "{of} has {} already", twice.map_or("", |method| &method.name));
        known.extend(more.iter().cloned());
        return Ok(());
    }
    let Item::Table(more) = item else {
        old.items.push(item.clone());
        return Ok(());
    };
    let known = old.items.iter_mut().find_map(|old| match old {
        Item::Table(table) if table.id == more.id => Some(table),
        _ => None,
    });
    let known = known.with_context(|| format!("the edition's {} has no {}", old.id, more.id))?;
    let width = |rows: &[Term]| rows.first().map(|row| row.parts().len());
    ensure!(width(&known.rows) == width(&more.rows), "rows of another width for {}", more.id);
    let key = |row: &Term| row.parts()[0].clone();
    if let Some(twice) = more.rows.iter().map(key).find(|new| known.rows.iter().any(|row| key(row) == *new)) {
        bail!("{} has a row for {} already", more.id, print::expr(&twice));
    }
    known.rows.extend(more.rows.iter().cloned());
    Ok(())
}

/// Fail when a step calls an operation that nothing defines: one that a text has under another name now.
fn all_called_are_there(parts: &[Part], declared: &BTreeSet<String>) -> Result<()> {
    let items = || parts.iter().flat_map(|one| &one.part.clauses).flat_map(|clause| &clause.items);
    let mut known: BTreeSet<&str> = declared.iter().map(String::as_str).collect();
    for item in items() {
        if let Item::Algorithm(header, _) = item
            && header.receiver.is_none()
            && header.kind != Kind::Function
        {
            known.insert(header.name.as_str());
        }
    }
    let mut called = BTreeSet::new();
    for item in items() {
        match item {
            Item::Algorithm(_, steps) | Item::Rule(_, steps) | Item::Property(_, _, steps) => {
                calls_of(steps, &mut called);
            }
            Item::Errors(_, errors) => errors.iter().for_each(|error| calls_in(error, &mut called)),
            _ => {}
        }
    }
    match called.difference(&known).next() {
        Some(gone) => bail!("a step calls {gone}, and nothing defines it any more"),
        None => Ok(()),
    }
}

fn calls_of<'a>(steps: &'a [Line], out: &mut BTreeSet<&'a str>) {
    for line in steps {
        calls_in(&line.step, out);
        calls_of(&line.body, out);
    }
}

fn calls_in<'a>(term: &'a Term, out: &mut BTreeSet<&'a str>) {
    if let Term::Node("call", parts) = term {
        out.insert(parts[0].text());
    }
    term.parts().iter().for_each(|part| calls_in(part, out));
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::sync::Arc;

    use super::*;
    use crate::clauses::{Before, Units};
    use crate::coverage;
    use crate::edition::{self, Edition};
    use crate::known::Known;
    use crate::layers::{self, Layer};
    use crate::program::Files;
    use crate::{Made, Read, lean_of, places};
    use versions::Versions;

    // An edition of a small language, and a proposal for it. Both are invented, and written the way the standard's are.

    const EDITION: &str = r##"<emu-clause id="sec-boxes">
  <h1>Boxes</h1>
  <emu-clause id="sec-boxof" type="abstract operation">
    <h1>BoxOf ( _n_: an integer ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return _n_ - 1.
    </emu-alg>
  </emu-clause>
  <emu-clause id="sec-open" type="abstract operation">
    <h1>Open ( _n_: an integer ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return BoxOf(_n_).
    </emu-alg>
  </emu-clause>
  <emu-clause id="sec-sizes">
    <h1>Sizes</h1>
    <emu-table id="table-sizes" caption="Sizes">
      <table>
        <tr>
          <th>Size</th>
          <th>Length</th>
        </tr>
        <tr>
          <td>~small~</td>
          <td>1</td>
        </tr>
      </table>
    </emu-table>
  </emu-clause>
  <emu-clause id="sec-letters">
    <h1>Letters</h1>
    <emu-grammar type="definition">
      Letter :::
        `a`
        `b`
      Word :::
        Letter
        Word Letter
    </emu-grammar>
  </emu-clause>
  <emu-clause id="sec-old" type="abstract operation">
    <h1>Old ( ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return 1.
    </emu-alg>
  </emu-clause>
</emu-clause>
<emu-annex id="sec-additional-ecmascript-features-for-web-browsers" normative>
  <h1>More</h1>
  <emu-annex id="sec-more" type="abstract operation">
    <h1>More ( _n_: an integer ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return Open(_n_).
    </emu-alg>
  </emu-annex>
</emu-annex>
"##;

    const PROPOSAL: &str = r##"<emu-clause id="sec-lids">
  <h1>Lids</h1>
  <emu-import href="lids.html"></emu-import>
</emu-clause>
<emu-clause id="sec-amendments">
  <h1>Amendments</h1>
  <emu-clause id="sec-boxof" type="abstract operation">
    <h1>BoxOf ( _n_: an integer ): an integer</h1>
    <dl class="header">
    </dl>
    <emu-alg>
      1. Return _n_ - <del>1</del><ins>Lid(_n_)</ins>.
    </emu-alg>
  </emu-clause>
  <emu-clause id="sec-more-sizes">
    <h1><a href="https://example.com/#sec-sizes">Sizes</a></h1>
    <p>[...]</p>
    <emu-table id="table-sizes" caption="Sizes">
      <table>
        <ins class="block">
        <tr>
          <td>~large~</td>
          <td>2</td>
        </tr>
        </ins>
      </table>
    </emu-table>
  </emu-clause>
</emu-clause>
<emu-clause id="sec-elsewhere">
  <h1>Another standard</h1>
  <emu-clause id="sec-elsewhere-more" type="abstract operation">
    <h1>Elsewhere ( ): an integer</h1>
    <emu-alg>
      1. Whatever stands here is not read.
    </emu-alg>
  </emu-clause>
</emu-clause>
"##;

    const LIDS: &str = r##"<emu-clause id="sec-lid" type="abstract operation">
  <h1>Lid ( _n_: an integer ): an integer</h1>
  <dl class="header">
  </dl>
  <emu-alg>
    1. Let _lid_ be the lid that sits on _n_.
    1. Return _lid_.
  </emu-alg>
</emu-clause>
<emu-clause id="sec-letters-with-lids">
  <h1>Letters with a lid</h1>
  <emu-grammar type="definition">
    Letter :::
      `a`
      `b`
      `c`
  </emu-grammar>
</emu-clause>
"##;

    /// The words that both use.
    const BOOK: &str = r##"[tables]
table-sizes: 1 2

[typenames]
integer

[param]
@param(required, $x, $t)
  _$x_: $t

[atom]
@var($x)
  _$x_
@math($n)
  $n:number
$f($xs...)
  $f($xs{,})

[sum]
$a - $b
  $a:sum - $b:product

[line]
let $x = $e
  Let _$x_ be $e.
return $e
  Return $e.
"##;

    /// The words that only the proposal uses, by their place.
    const OWN: &str = r##"[single]
$n - 2
  the lid that sits on $n
"##;

    const ABOUT: &str = "instead: Letter of sec-letters #91c2fca49b667914\n";

    /// The two texts in a directory of their own, with the words of the proposal by their place.
    struct Texts {
        root: PathBuf,
        edition: Edition,
        proposal: Edition,
    }

    impl Drop for Texts {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }

    impl Texts {
        fn new(name: &str) -> Texts {
            let root = std::env::temp_dir().join(format!("lean-web-later-{name}-{}", std::process::id()));
            let edition = Texts::text(&root, "small");
            let without = vec!["sec-elsewhere".to_string()];
            let proposal = Edition { after: vec![edition.clone()], without, ..Texts::text(&root, "lids") };
            let texts = Texts { root, edition, proposal };
            for (edition, file, text) in [
                (&texts.edition, "spec.html", EDITION),
                (&texts.proposal, "spec.html", PROPOSAL),
                (&texts.proposal, "lids.html", LIDS),
            ] {
                texts.write(&edition.source.join(file), text);
            }
            texts.write(&texts.edition.data.join("phrasebook.txt"), BOOK);
            texts.write(&texts.proposal.data.join("about.txt"), ABOUT);
            texts.words(OWN);
            texts
        }

        /// A text with a name, `lids` or `caps/1`, in the directories where those of a project are.
        fn text(root: &Path, name: &str) -> Edition {
            let directory = if name.contains('/') { name.to_string() } else { format!("ecma262/{name}") };
            Edition {
                data: root.join("data").join(directory),
                namespace: "Test.Gen".to_string(),
                ..Edition::new(name, &root.join("text").join(name))
            }
        }

        /// One more text that comes after some others, with these clauses, and with what `about.txt` says of it.
        fn another(&self, name: &str, after: &[&Edition], clauses: &str, about: &str) -> Edition {
            let after = after.iter().map(|text| (*text).clone()).collect();
            let text = Edition { after, ..Texts::text(&self.root, name) };
            self.write(&text.source.join("spec.html"), clauses);
            self.write(&text.data.join("about.txt"), about);
            self.write(&text.data.join("phrasebook.txt"), "");
            text
        }

        /// All that is made of the edition with these texts, in these layers.
        fn made_of(&self, texts: &[&Edition], layers: &str) -> Result<Files> {
            let later = texts.iter().map(|text| Read::new(text)).collect::<Result<Vec<_>>>()?;
            all_made(&Read::new(&self.edition)?, &later, layers)
        }

        fn write(&self, path: &Path, text: &str) {
            edition::write(path, text).expect("it is written");
        }

        /// Give the proposal a phrasebook with these words, which it has by their place.
        fn words(&self, words: &str) {
            let spec = self.proposal.text().expect("the text reads");
            let by_place = places::places(words, &spec).expect("the text has the words");
            self.write(&self.proposal.data.join("phrasebook.txt"), &by_place);
        }

        /// Put something in the place of something in a text of the proposal.
        fn change(&self, file: &str, old: &str, new: &str) -> &Texts {
            let path = self.proposal.source.join(file);
            let text = edition::read(&path).expect("it reads");
            assert_eq!(text.matches(old).count(), 1, "{old}");
            self.write(&path, &text.replace(old, new));
            self
        }

        /// All that is made of the two, with the names that the files have under the directory of the edition.
        fn made(&self) -> Result<Files> {
            all_made(&Read::new(&self.edition)?, &[Read::new(&self.proposal)?], "Later: lids")
        }

        fn error(&self) -> String {
            format!("{:#}", self.made().expect_err("it is refused"))
        }
    }

    /// The files of an edition and of the layers around it, each a name and its texts, by their paths from the edition's directory. A layer is
    /// there unless it says where it is.
    fn all_made(edition: &Read, later: &[Read], of: &str) -> Result<Files> {
        let line = |line: &str| {
            let name = line.split(": ").next().expect("a name").replace('.', "/");
            let place = format!(" in lean/Test/Gen/AnnexB/{name}");
            format!("{line}{}\n", if line.contains(" in ") { "" } else { &place })
        };
        let layers = layers::parse(&of.lines().map(line).collect::<String>())?;
        let made = lean_of(edition, later, &layers)?;
        let mut out = made.edition;
        for (layer, files) in made.layers {
            let at = layer.lean.strip_prefix("lean/Test/Gen").unwrap_or(&layer.lean).display().to_string();
            out.extend(files.into_iter().map(|(path, text)| (format!("{at}/{path}"), text)));
        }
        Ok(out)
    }

    /// The operation of a clause in a text.
    fn operation(id: &str, heading: &str, step: &str) -> String {
        format!(
            "<emu-clause id=\"{id}\" type=\"abstract operation\">\n<h1>{heading}: an integer</h1>\n<dl class=\"header\">\n</dl>\n\
             <emu-alg>\n  1. {step}\n</emu-alg>\n</emu-clause>\n"
        )
    }

    /// A chapter with these clauses.
    fn chapter(id: &str, clauses: &[String]) -> String {
        format!("<emu-clause id=\"{id}\">\n<h1>A chapter</h1>\n{}</emu-clause>\n", clauses.concat())
    }

    /// Another standard with the edition's words: it has a clause in the place of one of the edition, one with an id that the edition uses,
    /// too, and an operation that the lids can have as well.
    fn caps() -> String {
        chapter(
            "sec-caps",
            &[
                operation("sec-cap", "Cap ( _n_: an integer )", "Return _n_ - 4."),
                operation("sec-shared", "Shared ( _n_: an integer )", "Return Cap(_n_)."),
                operation("sec-old", "Old ( )", "Return Shared(3)."),
            ],
        )
    }

    fn lean(files: &Files, file: &str) -> String {
        let text = files.get(file).unwrap_or_else(|| panic!("no {file} among {:?}", files.keys()));
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// spec 010 FR10, spec 003 FR14: the edition with its later texts is a program of its own. The edition's program and the one with its annex
    /// are the same as without these texts, and no module of theirs has something of one: a release can have the ones and not the others.
    #[test]
    fn later_texts_have_a_program_of_their_own() {
        let texts = Texts::new("program");
        let made = texts.made().expect("both read");
        let without = all_made(&Read::new(&texts.edition).expect("it reads"), &[], "").expect("it generates");
        let (new, old): (Files, Files) =
            made.clone().into_iter().partition(|(file, _)| file.starts_with("AnnexB/Later/"));
        assert_eq!(old, without);
        let lid = lean(&new, "AnnexB/Later/Lids/Lid.lean");
        assert!(lid.contains("namespace Test.Gen.AnnexB.Later") && lid.contains("def «Lid» "), "{lid}");
        let program = lean(&new, "AnnexB/Later/Program.lean");
        for import in ["AnnexB.Program", "AnnexB.Later.Lids.Lid", "AnnexB.Later.Productions"] {
            assert!(program.contains(&format!("import Test.Gen.{import}")), "{program}");
        }
        assert!(!old.values().any(|text| text.contains("AnnexB.Later") || text.contains("Lid")), "{old:?}");
    }

    /// spec 010 FR10, spec 003 FR8: nobody goes on without a text that is not fetched. What is made of it is committed, and whoever wrote the rest without it would take that away: on Jan 1 2027 that
    /// were 208 files, where a proposal had just come and was not fetched yet.
    #[test]
    fn a_text_that_is_not_fetched_is_asked_for() {
        let texts = Texts::new("fetched");
        let pin = |input: &str, version: &str| {
            format!(
                "[{input}]\ntitle = \"{input}\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"a test\" }}\n\n[{input}.versions.{version}]\nfiles = {{ \"spec.html\" = \"https://example.org\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n\n",
                "0".repeat(64)
            )
        };
        let external = pin("ecma262", "small") + &pin("lids", "one");
        let versions =
            Versions::parse(&texts.root, &external, "[latest]\necma262 = \"small\"\nlids = \"one\"\n");
        let versions = versions.expect("they read");
        let there = |input: &str, version: &str| {
            let path = texts.root.join("external").join(input);
            texts.write(&path.join(version).join("spec.html"), "");
            texts.write(&path.join(format!("{version}.sha256")), &format!("sha256:{}\n", "0".repeat(64)));
        };
        let about = "title: Lids\ninput: lids\nfile: spec.html\nedition: small\n";
        texts.write(&texts.proposal.data.join("about.txt"), about);
        let names = || -> Result<Vec<String>> {
            let all = layers::parse("Later: lids in lean/Test/Gen/AnnexB/Later")?;
            let texts = layers::texts(&texts.edition, &all, &versions)?;
            Ok(texts.into_iter().map(|text| text.name).collect())
        };
        there("ecma262", "small");
        let error = format!("{:#}", names().expect_err("it is not there"));
        assert_eq!(error, "reading Lids: lids one is not fetched; run `cargo xtask fetch lids`");
        // Whoever asks for one of them needs the others as little.
        texts.write(
            &texts.edition.data.join("layers.txt"),
            "Later: lids, caps in lean/Test/Gen/AnnexB/Later\n",
        );
        texts.write(
            &texts.proposal.data.with_file_name("caps").join("about.txt"),
            "title: Caps\ninput: caps\n",
        );
        let of = |input: &str| layers::of_input(texts.edition.clone(), input, &versions);
        assert!(of("lids").is_err() && of("other").is_err());
        there("lids", "one");
        assert_eq!(names().expect("it is there"), ["lids"]);
        let of: Vec<String> = of("lids").expect("it is there").into_iter().map(|text| text.name).collect();
        assert_eq!(of, ["lids"]);
    }

    /// spec 010 FR10: a clause with the id of one of the edition takes its place, one that leaves out what stays adds to it, and a production
    /// takes the place of the one that `about.txt` names. What the text does not speak of stays as it is.
    #[test]
    fn a_clause_takes_the_place_of_one_or_adds_to_it() {
        let made = Texts::new("clauses").made().expect("both read");
        let clauses = lean(&made, "AnnexB/Later/Clauses.lean");
        assert!(clauses.contains("def «BoxOf» ") && clauses.contains(".call n%\"Lid\""), "{clauses}");
        assert!(!clauses.contains("def «Open» ") && !clauses.contains("def «Old» "), "{clauses}");
        let rows = "[(.enum n%\"small\", .math 1 1), (.enum n%\"large\", .math 2 1)]";
        assert!(clauses.contains(rows), "{clauses}");
        assert!(lean(&made, "Clauses/Sizes.lean").contains("[(.enum n%\"small\", .math 1 1)]"));
        let grammar = lean(&made, "AnnexB/Later/Grammar.lean");
        assert!(grammar.contains("def «Letter» ") && grammar.contains("n%\"Letter.3\""), "{grammar}");
        assert!(!grammar.contains("def «Word» "), "{grammar}");
        // The clauses about another standard are not read.
        assert!(!made.values().any(|text| text.contains("Elsewhere")));
    }

    /// spec 010 FR10: where nothing is committed of what a text says, every line of it has to be read each time, and the error says where
    /// one is that is not.
    #[test]
    fn every_line_of_a_later_text_is_read() {
        let texts = Texts::new("lines");
        let error = texts.change("lids.html", "Return _lid_.", "Give _lid_ back.").error();
        assert!(error.contains("1 lines are not read") && error.contains("lids.html:7: "), "{error}");
        assert!(texts.change("lids.html", "Give _lid_ back.", "Return _lid_.").made().is_ok());
        let error = texts.change("spec.html", "<del>1</del>", "<del>one</del> not").error();
        assert!(error.contains("12: no reading as line"), "{error}");
    }

    /// spec 010 FR3: what is read of a later text prints it, with the changes made that it says.
    #[test]
    fn a_later_text_goes_around() {
        let texts = Texts::new("around");
        let spec = texts.proposal.text().expect("it reads");
        assert!(Read::new(&texts.proposal).expect("it reads").check(&spec).expect("it is compared").0);
    }

    /// spec 010 FR10: what a text takes the place of is there, and it says so where it defines something again.
    #[test]
    fn what_a_later_text_changes_is_there() {
        let about = |texts: &Texts, text: &str| texts.write(&texts.proposal.data.join("about.txt"), text);
        let texts = Texts::new("there");
        about(&texts, "");
        assert!(texts.error().contains("it defines |Letter|, which the edition has"), "{}", texts.error());
        about(&texts, "instead: Letter of sec-old #0\n");
        assert!(
            texts.error().contains("the clause sec-old of the edition has no production Letter"),
            "{}",
            texts.error()
        );
        about(&texts, "instead: Letter of sec-new #0\n");
        assert!(texts.error().contains("no text before it has sec-new"), "{}", texts.error());
        about(&texts, ABOUT);
        texts.change("lids.html", "Lid ( _n_: an integer )", "Old ( _n_: an integer )");
        texts.change("spec.html", "Lid(_n_)", "Old(_n_)");
        assert!(texts.error().contains("it defines Old, which the edition has"), "{}", texts.error());
        texts.change("lids.html", "Old ( _n_: an integer )", "Lid ( _n_: an integer )");
        texts.change("spec.html", "Old(_n_)", "Lid(_n_)");
        assert!(texts.made().is_ok());
        // The rows of a table that the edition does not have, and rows of another width.
        texts.change("spec.html", "#sec-sizes", "#sec-letters");
        assert!(texts.error().contains("the edition's sec-letters has no table-sizes"), "{}", texts.error());
        texts.change("spec.html", "#sec-letters", "#sec-sizes");
        texts.change("spec.html", "#sec-sizes", "#sec-width");
        assert!(
            texts.error().contains("the heading leads to sec-width, which the edition does not have"),
            "{}",
            texts.error()
        );
        texts.change("spec.html", "#sec-width", "#sec-sizes");
        // A row for something that has one.
        texts.change("spec.html", "<td>~large~</td>", "<td>~small~</td>");
        assert!(texts.error().contains("table-sizes has a row for ~small~ already"), "{}", texts.error());
        texts.change("spec.html", "<td>~small~</td>", "<td>~large~</td>");
        // A clause that has a place of its own there and has taken in another one: that one has to go.
        texts.change("spec.html", "id=\"sec-boxof\"", "id=\"sec-boxof\" oldids=\"sec-old\"");
        let expected =
            "sec-boxof has taken in sec-old, which a text before it has, and nothing says that that one goes";
        assert!(texts.error().contains(expected), "{}", texts.error());
        about(&texts, &format!("{ABOUT}takes-away: sec-old of small, for BoxOf has it\n"));
        let clauses = lean(&texts.made().expect("it says so"), "AnnexB/Later/Program.lean");
        assert!(!clauses.contains("n%\"Old\""), "{clauses}");
    }

    /// spec 010 FR10: a text can show only a part of a clause that it changes. What it does not show stays, what it takes out goes, and `about.txt` has to say so: a text that
    /// shows the clause as a whole, and one that shows a part of it, look the same.
    #[test]
    fn a_text_can_show_a_part_of_a_clause() {
        let texts = Texts::new("part");
        let letters = |own: &str| {
            let grammar = format!("<emu-grammar type=\"definition\">\n{own}\n</emu-grammar>\n");
            format!("<emu-clause id=\"sec-letters\">\n<h1>Letters</h1>\n{grammar}</emu-clause>\n")
        };
        let made = |own: &str, about: &str| {
            let seals =
                texts.another("seals", &[&texts.edition], &chapter("sec-seals", &[letters(own)]), about);
            let made = texts.made_of(&[&seals], "Later: seals");
            made.map(|made| lean(&made, "AnnexB/Later/Productions.lean"))
                .map_err(|error| format!("{error:#}"))
        };
        let one_more = "  Letter :::\n    `a`\n    `b`\n    <ins>`c`</ins>";
        let error = made(one_more, "").unwrap_err();
        let expected = "sec-letters shows only a part of the clause that it changes: `shows-some: sec-letters` in about.txt says that the rest stays: |Word|";
        assert!(error.contains(expected), "{error}");
        let shown = made(one_more, "shows-some: sec-letters\n").expect("it says so");
        assert!(shown.contains("n%\"Letter\"") && shown.contains("n%\"Word\""), "{shown}");
        // A production that it takes out is shown, and gone, so that nothing stays.
        let error = made(
            "  <del>Letter :::</del>\n    <del>`a`</del>\n    <del>`b`</del>\n  Word :::\n    `w`",
            "shows-some: sec-letters\n",
        )
        .unwrap_err();
        let expected = "about.txt says that sec-letters shows only a part of the clause that it changes, and nothing of that one stays";
        assert!(error.contains(expected), "{error}");
    }

    /// spec 010 FR10: a text can have been written for a clause of an older edition. Then it only adds what is new in it, and a correction puts each other
    /// change onto the clause that is there; one that would do neither has lost its change. The corrections of that clause stay.
    #[test]
    fn a_text_can_be_older_than_what_it_changes() {
        let texts = Texts::new("older");
        let grammar =
            "<emu-grammar type=\"definition\">\n  Letter :::\n    `a`\n    <ins>`c`</ins>\n</emu-grammar>\n";
        let letters = format!("<emu-clause id=\"sec-letters\">\n<h1>Letters</h1>\n{grammar}</emu-clause>\n");
        let seals = texts.another(
            "seals",
            &[&texts.edition],
            &chapter("sec-seals", &[letters]),
            "older: sec-letters\n",
        );
        let made = || {
            let made = texts.made_of(&[&seals], "Later: seals");
            made.map(|made| lean(&made, "AnnexB/Later/Grammar.lean")).map_err(|error| format!("{error:#}"))
        };
        let expected = "sec-letters is older than sec-letters there, and neither adds something to it nor has a correction of it: a change got lost";
        assert!(made().unwrap_err().contains(expected), "{}", made().unwrap_err());
        let correction = |lines: &str| {
            let number = places::number_of("`a`");
            let text = format!(
                "correction x\n  in sec-letters\n  production Letter, alternative 1 #{number}\n  becomes\n{lines}\n"
            );
            texts.write(&seals.data.join("corrections.txt"), &text);
        };
        // Several alternatives in the place of one: it, and the new one behind it.
        correction("    `a`\n    `c`");
        let made = made().expect("the correction has the change");
        let ids = ["n%\"Letter.1\"", "n%\"Letter.2\"", "n%\"Letter.3\""]
            .map(|id| made.find(id).expect("it is there"));
        assert!(ids.is_sorted() && made.contains("0x63") && made.contains("0x62"), "{made}");
    }

    /// spec 010 FR10: what a clause for an older edition shows as it was is nothing new, also when the clause of today has it no more; what the text puts into it is. When the clause of today has
    /// its changes already, `about.txt` says so with the reason, and nothing changes: no correction is about it then.
    #[test]
    fn what_an_older_clause_shows_is_not_new() {
        let texts = Texts::new("shows");
        let letters = |new: &str| {
            let grammar = format!(
                "<emu-grammar type=\"definition\">\n  Letter :::\n    `a`\n  Rune :::\n    `r`\n{new}</emu-grammar>\n"
            );
            format!("<emu-clause id=\"sec-letters\">\n<h1>Letters</h1>\n{grammar}</emu-clause>\n")
        };
        let made = |new: &str, about: &str, corrections: &str| {
            let clauses = chapter("sec-seals", &[letters(new)]);
            let seals = texts.another("seals", &[&texts.edition], &clauses, about);
            texts.write(&seals.data.join("corrections.txt"), corrections);
            let made = texts.made_of(&[&seals], "Later: seals")?;
            Ok::<_, anyhow::Error>(made.values().map(String::as_str).collect::<String>())
        };
        let new = "  <ins>Seal :::\n    `s`</ins>\n";
        let all = made(new, "older: sec-letters\n", "").expect("the new production is there");
        assert!(all.contains("«Seal» : Production") && !all.contains("«Rune»"), "{all}");
        let says = "older: sec-letters\nthere-by-now: sec-letters, both are in Word\n";
        let all = made(new, says, "").expect("nothing changes");
        assert!(!all.contains("«Seal»") && !all.contains("«Rune»"), "{all}");
        let correction = format!(
            "correction x\n  in sec-letters\n  production Letter, alternative 1 #{}\n  becomes\n    `c`\n",
            places::number_of("`a`")
        );
        let error = format!("{:#}", made(new, says, &correction).unwrap_err());
        assert!(error.contains("are there by now, and a correction changes it"), "{error}");
        for (about, why) in [
            ("older: sec-letters\nthere-by-now: sec-letters\n", "not `<clause>, <why>`"),
            (
                "there-by-now: sec-letters, both are in Word\n",
                "sec-letters is no clause for an older edition",
            ),
        ] {
            let error = format!("{:#}", made(new, about, "").unwrap_err());
            assert!(error.contains(why), "{error}");
        }
    }

    /// spec 010 FR10: what a clause for an older edition has can be in another one by now. Where only the words of the clause are left, a correction of the other one has the change, and
    /// nothing that it defines is forgotten. Where another clause has taken its place, `about.txt` says which.
    #[test]
    fn what_an_older_clause_changes_is_somewhere() {
        let texts = Texts::new("somewhere");
        let words = "<emu-clause id=\"sec-writing\">\n<h1>Writing</h1>\n<p>A letter is a letter.</p>\n</emu-clause>\n";
        let caps = texts.another("caps", &[&texts.edition], &chapter("sec-caps", &[words.to_string()]), "");
        texts.write(&caps.data.join("marks.txt"), "");
        let after = [&texts.edition, &caps];
        let made = |id: &str, production: &str, about: &str, corrections: &str| {
            let grammar = format!(
                "<emu-grammar type=\"definition\">\n  {production} :::\n    `a`\n    <ins>`c`</ins>\n</emu-grammar>\n"
            );
            let writing = format!("<emu-clause id=\"{id}\">\n<h1>Writing</h1>\n{grammar}</emu-clause>\n");
            let seals = texts.another("seals", &after, &chapter("sec-seals", &[writing]), about);
            texts.write(&seals.data.join("corrections.txt"), corrections);
            let made = texts.made_of(&[&caps, &seals], "Later: caps, seals");
            made.map(|made| lean(&made, "AnnexB/Later/Grammar.lean")).map_err(|error| format!("{error:#}"))
        };
        let correction = format!(
            "correction x\n  in sec-letters\n  production Letter, alternative 1 #{}\n  becomes\n    `a`\n    `c`\n",
            places::number_of("`a`")
        );
        let older = "older: sec-writing\n";
        let grammar =
            made("sec-writing", "Letter", older, &correction).expect("the correction has the change");
        assert!(grammar.contains("0x63"), "{grammar}");
        let error = made("sec-writing", "Letter", older, "").unwrap_err();
        assert!(
            error.contains(
                "|Letter| is in sec-letters now, and no correction of that has what sec-writing changes"
            ),
            "{error}"
        );
        let error = made("sec-writing", "Rune", older, &correction).unwrap_err();
        assert!(
            error.contains("sec-writing was written for an older edition, and nothing has |Rune| now"),
            "{error}"
        );
        // A text between the two can have the other clause only for what stands in it.
        let inside = operation("sec-in-letters", "Inside ( _n_: an integer )", "Return _n_.");
        let shown = format!("<emu-clause id=\"sec-letters\">\n<h1>Letters</h1>\n{inside}</emu-clause>\n");
        let caps =
            texts.another("caps", &[&texts.edition], &chapter("sec-caps", &[words.to_string(), shown]), "");
        let after = [&texts.edition, &caps];
        let grammar =
            "<emu-grammar type=\"definition\">\n  Letter :::\n    `a`\n    <ins>`c`</ins>\n</emu-grammar>\n";
        let writing = format!("<emu-clause id=\"sec-writing\">\n<h1>Writing</h1>\n{grammar}</emu-clause>\n");
        let seals = texts.another("seals", &after, &chapter("sec-seals", &[writing]), older);
        texts.write(&seals.data.join("corrections.txt"), &correction);
        let all =
            texts.made_of(&[&caps, &seals], "Later: caps, seals").expect("the edition's clause is corrected");
        assert!(lean(&all, "AnnexB/Later/Grammar.lean").contains("0x63"));
        texts.another("caps", &[&texts.edition], &chapter("sec-caps", &[words.to_string()]), "");
        // A clause that no text has any more.
        let about = "older: sec-written\nstands-for: sec-written sec-letters\n";
        let grammar =
            made("sec-written", "Letter", about, &correction).expect("it stands for the one of today");
        assert!(grammar.contains("0x63"), "{grammar}");
        let error = made("sec-written", "Letter", about, "").unwrap_err();
        assert!(error.contains("sec-written is older than sec-letters there"), "{error}");
        let error = made("sec-written", "Letter", "stands-for: sec-written sec-letters\n", "").unwrap_err();
        assert!(error.contains("sec-written is no clause for an older edition"), "{error}");
        let error =
            made("sec-written", "Letter", &about.replace("sec-letters", "sec-runes"), "").unwrap_err();
        assert!(error.contains("no text before it has sec-runes"), "{error}");
    }

    /// spec 010 FR10: two texts can add rows to the same table, although neither was written for the other. A text need not mark the rows as new: then `about.txt` says that it
    /// shows only these.
    #[test]
    fn two_texts_can_add_rows_to_one_table() {
        let texts = Texts::new("rows");
        let sizes = |rest: &str, size: &str| {
            let row = format!("<tr>\n<td>~{size}~</td>\n<td>3</td>\n</tr>\n");
            let head = "<tr>\n<th>Size</th>\n<th>Length</th>\n</tr>\n";
            let table = format!(
                "<emu-table id=\"table-sizes\" caption=\"Sizes\">\n<table>\n{head}{row}</table>\n</emu-table>\n"
            );
            chapter(
                &format!("sec-of-{size}"),
                &[format!("<emu-clause id=\"sec-sizes\">\n<h1>Sizes</h1>\n{rest}{table}</emu-clause>\n")],
            )
        };
        let made = |about: &str| {
            let seals = texts.another("seals", &[&texts.edition], &sizes("", "huge"), about);
            let caps = texts.another("caps", &[&texts.edition], &sizes("", "tiny"), about);
            let made = texts.made_of(&[&seals, &caps], "Later: seals, caps");
            made.map(|made| lean(&made, "AnnexB/Later/Clauses.lean")).map_err(|error| format!("{error:#}"))
        };
        let clauses = made("adds-rows: sec-sizes\n").expect("they add rows");
        let rows =
            "[(.enum n%\"small\", .math 1 1), (.enum n%\"huge\", .math 3 1), (.enum n%\"tiny\", .math 3 1)]";
        assert!(clauses.contains(rows), "{clauses}");
        let error = made("").unwrap_err();
        assert!(
            error.contains("in the text caps: it changes sec-sizes of the edition, and seals does too"),
            "{error}"
        );
        // One for an older edition, whose correction adds the row. When it changes something else, too, the other text has to be written for it.
        let older = |corrections: &str| {
            let seals = texts.another("seals", &[&texts.edition], &sizes("", "huge"), "older: sec-sizes\n");
            texts.write(&seals.data.join("corrections.txt"), corrections);
            let caps = texts.another("caps", &[&texts.edition], &sizes("", "tiny"), "adds-rows: sec-sizes\n");
            let made = texts.made_of(&[&seals, &caps], "Later: seals, caps");
            made.map(|made| lean(&made, "AnnexB/Later/Clauses.lean")).map_err(|error| format!("{error:#}"))
        };
        let row = "correction x\n  in sec-sizes\n  adds\n    table table-sizes\n      ~huge~ => 3\n";
        assert!(older(row).expect("both add rows").contains(rows));
        let rule = "correction x\n  in sec-sizes\n  adds\n    grammar\n      Rune :::\n        `r`\n";
        let error = older(&format!("{row}\n{rule}")).unwrap_err();
        assert!(
            error.contains("in the text caps: it changes sec-sizes of the edition, and seals does too"),
            "{error}"
        );
    }

    /// spec 010 FR3: `?` and `!` stand in front of what returns a Completion Record. An operation of the grammar that has rules and no header says nothing of that, and a run
    /// would stop there, so the program is refused.
    #[test]
    fn a_mark_needs_a_header() {
        let texts = Texts::new("marked");
        let rule = |steps: &str| {
            let items = format!(
                "  rules WeightOf\n\n  rule Letter ::: `a`\n    return 2\n\n  operation Weigh(l: Parse Node): integer\n    {steps}\n"
            );
            let clauses = file::parse(&format!("clause sec-weigh\n\n{items}")).expect("it reads");
            let part = Transcribed {
                id: "sec-weigh".to_string(),
                top: "sec-weigh".to_string(),
                clauses,
                layout: String::new(),
                words: Default::default(),
            };
            let read = Read::new(&texts.edition).expect("it reads");
            let all: Vec<Transcribed> = read.transcribed.iter().cloned().chain([part]).collect();
            lean_of(&Read { transcribed: all, ..read }, &[], &[])
                .map(|_| ())
                .map_err(|error| format!("{error:#}"))
        };
        let expected = "a step looks at the completion of an operation that has no header to say that it returns one: WeightOf";
        assert!(
            rule("return ? WeightOf of l").unwrap_err().contains(expected),
            "{:?}",
            rule("return ? WeightOf of l")
        );
        assert_eq!(rule("return WeightOf of l"), Ok(()));
    }

    /// spec 010 FR10: an operation that a text has under another name now is called by its new one, and so is a nonterminal.
    #[test]
    fn an_operation_that_is_gone_is_not_called() {
        let texts = Texts::new("gone");
        texts.change("spec.html", "<h1>BoxOf (", "<h1>BoxFor (");
        assert!(
            texts.error().contains("a step calls BoxOf, and nothing defines it any more"),
            "{}",
            texts.error()
        );
        texts.change("spec.html", "<h1>BoxFor (", "<h1>BoxOf (").change(
            "lids.html",
            "Letter :::",
            "Lidded :::",
        );
        let expected = "|Word| still has |Letter|, and nothing defines it any more";
        assert!(texts.error().contains(expected), "{}", texts.error());
    }

    /// spec 010 FR10: two texts that change the same clause do not fit together, and neither do two that define the same.
    #[test]
    fn two_later_texts_change_different_things() {
        let texts = Texts::new("two");
        let read = || Read::new(&texts.proposal).expect("it reads");
        let other =
            Read { edition: Edition { name: "caps".to_string(), ..texts.proposal.clone() }, ..read() };
        let error =
            all_made(&Read::new(&texts.edition).expect("it reads"), &[read(), other], "Later: lids, caps");
        let error = format!("{:#}", error.expect_err("they change the same"));
        let expected = "in the text caps: it changes |Letter| of the edition, and lids does too";
        assert!(error.contains(expected), "{error}");
    }

    /// spec 010 FR7, FR10: a later text has corrections of its own. An alternative of a grammar is named by its number and by that of what
    /// stands there.
    #[test]
    fn a_later_text_is_corrected() {
        let texts = Texts::new("corrected");
        let with = |number: &str| {
            let text = format!(
                "correction x\n  in sec-letters-with-lids\n  production Letter, alternative 3 #{number}\n  becomes\n    `d`\n"
            );
            texts.write(&texts.proposal.data.join("corrections.txt"), &text);
        };
        with(&places::number_of("`c`"));
        let grammar = lean(&texts.made().expect("it fits"), "AnnexB/Later/Grammar.lean");
        assert!(grammar.contains("0x64") && !grammar.contains("0x63"), "{grammar}");
        with(&places::number_of("`e`"));
        assert!(texts.error().contains("alternative 3 of Letter has the number"), "{}", texts.error());
    }

    /// spec 010 FR7, FR10: where a clause takes the place of a corrected one, the correction is not lost without a word.
    #[test]
    fn a_correction_is_not_lost() {
        let texts = Texts::new("lost");
        let text = |step: &str, becomes: &str| {
            format!(
                "correction one-less\n  in sec-boxof BoxOf\n  step 1\n    {step}\n  becomes\n    {becomes}\n"
            )
        };
        texts.write(&texts.edition.data.join("corrections.txt"), &text("return n - 1", "return n"));
        let expected =
            "in the text lids: it takes the place of sec-boxof, which the correction one-less is about";
        assert_eq!(texts.error(), expected);
        texts.write(&texts.proposal.data.join("corrections.txt"), &text("return n - Lid(n)", "return n"));
        assert!(texts.made().is_ok());
        // The production that the text has another one for.
        let production = "correction no-b\n  in sec-letters\n  production\n    Letter :::\n      `a`\n      `b`\n  becomes\n    Letter :::\n      `a`\n";
        texts.write(&texts.edition.data.join("corrections.txt"), production);
        let expected = "in the text lids: it takes the place of |Letter|, which the correction no-b is about";
        assert_eq!(texts.error(), expected);
    }

    /// spec 010 FR10: a clause in the place of another was written for the steps that the edition has, or somebody has looked at what differs.
    #[test]
    fn what_a_text_was_written_for_is_what_the_edition_has() {
        let texts = Texts::new("base");
        let spec = texts.proposal.text().expect("it reads");
        let check = || {
            let found = Read::new(&texts.proposal).expect("it reads").check(&spec);
            found.map(|(is_right, _)| is_right).map_err(|e| format!("{e:#}"))
        };
        assert_eq!(check(), Ok(true));
        let edition = texts.edition.source.join("spec.html");
        texts.write(&edition, &EDITION.replace("Return _n_ - 1.", "Return _n_ - 3."));
        let error = check().unwrap_err();
        for said in [
            "differs: sec-boxof #",
            "before the changes has:\n    1. Return _n_ - 1.",
            "has:\n    1. Return _n_ - 3.",
        ] {
            assert!(error.contains(said), "{said}\n{error}");
        }
        let line = error.lines().find(|line| line.starts_with("differs: ")).expect("it says how").to_string();
        let about = texts.proposal.data.join("about.txt");
        texts.write(&about, &format!("{ABOUT}{line}\n"));
        assert_eq!(check(), Ok(true));
        texts.write(&edition, EDITION);
        assert!(check().unwrap_err().contains("nothing differs like this any more: sec-boxof #"));
        // Another heading, by now.
        texts.write(&about, ABOUT);
        texts.write(
            &edition,
            &EDITION.replace("BoxOf ( _n_: an integer )", "BoxOf ( _n_: an integer, _m_: an integer )"),
        );
        let error = check().unwrap_err();
        assert!(
            error.contains("has:\n    BoxOf ( _n_: an integer, _m_: an integer ): an integer"),
            "{error}"
        );
        // A production that has another alternative by now, in the place of which the text has its own.
        texts.write(&edition, &EDITION.replace("        `b`\n", "        `b`\n        `z`\n"));
        assert!(
            texts.error().contains("the production Letter of the edition has the number"),
            "{}",
            texts.error()
        );
        // A row that is there to show where the new one goes: it might not be the edition's any more.
        texts.write(&edition, EDITION);
        texts.change("spec.html", "        <ins class=\"block\">\n        <tr>", "        <tr>\n          <td>~tiny~</td>\n          <td>1</td>\n        </tr>\n        <ins class=\"block\">\n        <tr>");
        let error =
            Read::new(&texts.proposal).expect("it reads").check(&texts.proposal.text().expect("it reads"));
        let error = format!("{:#}", error.unwrap_err());
        assert!(
            error.contains(
                "sec-more-sizes shows a row that is not new, and only new ones are read: <td>~tiny~</td>"
            ),
            "{error}"
        );
    }

    /// spec 010 FR10, spec 017 FR22: a clause with an id of its own takes the place of one of the edition when one of its sentences says so. It has all of its
    /// steps then, and shows none of the old ones, so there is nothing to compare. What it names has to be there.
    #[test]
    fn a_sentence_says_what_a_clause_takes_the_place_of() {
        let texts = Texts::new("said");
        let clause = |instead: &str| {
            format!(
                "<emu-clause id=\"sup-open\" type=\"abstract operation\">\n<h1>Open ( _n_: an integer ): an integer</h1>\n<dl class=\"header\">\n</dl>\n\
                 <p>This one is there for <emu-xref href=\"#{instead}\"></emu-xref>.</p>\n<emu-alg>\n  1. Return _n_.\n</emu-alg>\n</emu-clause>\n"
            )
        };
        let caps = texts.another("caps/1", &[&texts.edition], &chapter("sec-one", &[clause("sec-open")]), "");
        let words = "[fact]\nsupersedes(~$c~)\n  This one is there for <emu-xref href=\"#$c\"></emu-xref>.\n";
        texts.write(&caps.data.join("phrasebook.txt"), words);
        let made = || texts.made_of(&[&caps], "Caps: caps/1").map_err(|error| format!("{error:#}"));
        let clauses = lean(&made().expect("it reads"), "AnnexB/Caps/Clauses.lean");
        assert!(
            clauses.contains("def «Open» ") && clauses.contains(".return_ 0x01 (.var n%\"n\")"),
            "{clauses}"
        );
        let read = Read::new(&caps).expect("it reads");
        let transcribed: Vec<Clause> =
            read.transcribed.iter().flat_map(|part| part.clauses.clone()).collect();
        let shown = file::show(&transcribed);
        assert!(
            shown.starts_with("clause sup-open takes the place of sec-open\n"),
            "{shown} {:?}",
            read.transcribed.len()
        );
        assert_eq!(file::parse(&shown).expect("it reads"), transcribed);
        assert!(read.check(&caps.text().expect("it is there")).expect("nothing differs").0);
        texts.write(&caps.source.join("spec.html"), &chapter("sec-one", &[clause("sec-closed")]));
        assert!(made().expect_err("it is nowhere").contains("the edition has no sec-closed"));
    }

    /// spec 010 FR10: a layer in another has the texts of that one, too, and defines only what is not the same as there. Its modules are where the
    /// layer says, and its names inside of that one's, so that whoever reads the text finds every name.
    #[test]
    fn a_layer_is_around_another_one() {
        let texts = Texts::new("layers");
        let caps = texts.another("caps/1", &[&texts.edition], &caps(), "");
        let layers = "Later: lids\nCaps: caps/1 in lean/Caps/Gen\nLater.Caps: caps/1 in lean/Caps/Gen/Later";
        let made = texts.made_of(&[&texts.proposal, &caps], layers).expect("they read");
        // Without the other standard the rest is the same.
        let of_others = |(file, _): &(&String, &String)| !file.starts_with("lean/Caps/");
        let others: Files =
            made.iter().filter(of_others).map(|(file, text)| (file.clone(), text.clone())).collect();
        assert_eq!(others, texts.made().expect("it reads"));
        for (at, namespace, module, around) in [
            ("lean/Caps/Gen", "Test.Gen.AnnexB.Caps", "Caps.Gen", "Test.Gen.AnnexB"),
            ("lean/Caps/Gen/Later", "Test.Gen.AnnexB.Later.Caps", "Caps.Gen.Later", "Test.Gen.AnnexB.Later"),
        ] {
            let program = lean(&made, &format!("{at}/Program.lean"));
            for expected in [
                format!("import {around}.Program import {module}.Productions import {module}.Clauses"),
                format!("import {module}.Caps.Cap "),
                format!("namespace {namespace} "),
            ] {
                assert!(program.contains(&expected), "{expected}\n{program}");
            }
            assert!(lean(&made, &format!("{at}/Caps/Cap.lean")).contains("def «Cap» "));
            // What the edition has in another form now, and nothing of the lids, which are around it.
            let clauses = lean(&made, &format!("{at}/Clauses.lean"));
            assert!(clauses.contains("def «Old» ") && !clauses.contains("def «BoxOf» "), "{clauses}");
            assert!(
                !made.keys().any(|file| file.starts_with(at) && file.contains("Lids")),
                "{:?}",
                made.keys()
            );
        }
        // The program that has both knows both.
        let algs = |at: &str| lean(&made, &format!("{at}/Program.lean"));
        assert!(!algs("lean/Caps/Gen").contains("n%\"Lid\""));
        assert!(
            algs("lean/Caps/Gen/Later").contains("n%\"Lid\"")
                && algs("lean/Caps/Gen/Later").contains("n%\"Cap\"")
        );
    }

    /// spec 010 FR10: a text that comes after others can change what one of them has. A clause with an id that two of them use is that of the last
    /// one, so that a text for another standard means that standard's.
    #[test]
    fn a_text_changes_a_later_text() {
        let texts = Texts::new("amends");
        let caps = texts.another("caps/1", &[&texts.edition], &caps(), "");
        let after = [&texts.edition, &texts.proposal, &caps];
        let seals = [
            operation("sec-cap", "Cap ( _n_: an integer )", "Return <del>_n_</del><ins>Lid(_n_)</ins> - 4."),
            operation("sec-old", "Old ( )", "Return Shared(<del>3</del><ins>Cap(3)</ins>)."),
        ];
        let seals = texts.another("seals", &after, &chapter("sec-seals", &seals), "");
        let all = [&texts.proposal, &caps, &seals];
        let made = texts.made_of(&all, "Later: lids\nLater.Caps: caps/1, seals").expect("they read");
        let cap = lean(&made, "AnnexB/Later/Caps/Caps/Cap.lean");
        assert!(cap.contains("n%\"Lid\"") && cap.contains("def «Cap» "), "{cap}");
        let clauses = lean(&made, "AnnexB/Later/Caps/Clauses.lean");
        assert!(clauses.contains("n%\"Shared\" [.call n%\"Cap\""), "{clauses}");
        // What it was written for is what the other standard has, and not what the edition has.
        assert!(
            Read::new(&seals)
                .expect("it reads")
                .check(&seals.text().expect("it reads"))
                .expect("it is checked")
                .0
        );
        // A program with it has every text that it comes after.
        let error = format!("{:#}", texts.made_of(&all, "Caps: caps/1, seals").expect_err("one is missing"));
        assert_eq!(error, "the layer Caps has seals, and not lids in front of it, which it comes after");
        let error =
            texts.made_of(&all, "Later: lids\nLater.Caps: seals, caps/1").expect_err("the order is wrong");
        let expected = "the layer Later.Caps has seals, and not caps/1 in front of it, which it comes after";
        assert_eq!(format!("{error:#}"), expected);
    }

    /// spec 010 FR10: a text can show only the beginning of an algorithm and say that the rest is unchanged. What it shows as new stands behind the step that
    /// it shows in front of it, and all else is as there: also what a third text changed, of which this one says nothing, and a correction.
    #[test]
    fn what_a_text_does_not_show_stays() {
        let texts = Texts::new("rest");
        let book = BOOK.replace("return $e\n", "@note($t)\n  NOTE: $t:rest\nreturn $e\n").replace(
            "@param(required, $x, $t)\n",
            "@param(optional, $x, $t)\n  optional _$x_: $t:type\n@param(required, $x, $t)\n",
        );
        texts.write(&texts.edition.data.join("phrasebook.txt"), &book);
        let cap = |steps: &str| operation("sec-cap", "Cap ( _n_: an integer )", steps);
        let (first, last) = ("Let _a_ be _n_ - 1.\n  1. ", "\n  1. Return _b_ - 1.");
        let old = cap(&format!("{first}Let _b_ be _a_ - 1.{last}"));
        let caps = texts.another("caps/1", &[&texts.edition], &chapter("sec-caps", &[old]), "");
        texts.write(
            &caps.data.join("corrections.txt"),
            "correction x\n  in sec-cap Cap\n  step 3\n    return b - 1\n  becomes\n    return b - 7\n",
        );
        let new = cap(&format!("{first}Let _b_ be _a_ - <del>1</del><ins>2</ins>.{last}"))
            .replace("_n_: an integer )", "_n_: an integer<ins>, optional _m_: an integer</ins> )");
        let after = [&texts.edition, &caps];
        let amended = texts.another("amended", &after, &chapter("sec-amended", &[new]), "");
        let after = [&texts.edition, &caps, &amended];
        let shows = |steps: &str| {
            let steps = cap(&format!("{steps}\n  1. NOTE: {UNCHANGED}"));
            let seals = texts.another("seals", &after, &chapter("sec-seals", &[steps]), "");
            let made = texts.made_of(&[&caps, &amended, &seals], "Later: caps/1, amended, seals");
            made.map(|made| lean(&made, "AnnexB/Later/Caps/Cap.lean")).map_err(|error| format!("{error:#}"))
        };
        // The second text shows the last step as well, so it says that it knows of the correction.
        let error = shows("Let _a_ be _n_ - 1.").unwrap_err();
        assert!(error.contains("which the correction x is about"), "{error}");
        let text = edition::read(&caps.data.join("corrections.txt")).expect("it is there");
        texts.write(&amended.data.join("corrections.txt"), &text);
        let own = shows(&format!("{first}<ins>Let _c_ be _a_ - 4.</ins>")).expect("it reads");
        let steps: Vec<&str> = own.split(".let_ ").skip(1).collect();
        let [a, c, b] = steps.as_slice() else { panic!("not three names in {own}") };
        assert!(a.contains("n%\"a\"") && c.contains("n%\"c\"") && c.contains(" 4"), "{own}");
        assert!(b.contains("n%\"b\"") && b.contains(" 2") && b.contains(" 7"), "{own}");
        // So does a parameter that the second text added.
        assert!(own.contains("{ name := n%\"m\", mode := .optional, type := .kind .integer }"), "{own}");
        // A new step in front of all others.
        let own = shows("<ins>Let _c_ be 4.</ins>\n  1. Let _a_ be _n_ - 1.").expect("it reads");
        assert!(
            own.find("n%\"c\"").expect("it is there") < own.find("n%\"a\"").expect("it is there"),
            "{own}"
        );
        let error = shows(&format!("{first}Let _b_ be _a_ - 1.\n  1. <ins>Let _c_ be 4.</ins>")).unwrap_err();
        assert!(
            error.contains("nothing there is `let b = a - 1`, behind which something new stands"),
            "{error}"
        );
        let error = shows("<del>Let _a_ be _n_ - 1.</del>\n  1. <ins>Let _a_ be 4.</ins>").unwrap_err();
        assert!(error.contains("it takes out `let a = n - 1`"), "{error}");
        let error = shows(&format!("{first}NOTE: {UNCHANGED}")).unwrap_err();
        assert!(error.contains("something stands behind"), "{error}");
    }

    /// spec 010 FR10: a text can take a clause of another one away: one that it strikes, or one for which `about.txt` has a reason.
    #[test]
    fn a_text_takes_a_clause_away() {
        let texts = Texts::new("away");
        let lid = "<emu-clause id=\"sec-letters-with-lids\">";
        let shared = operation("sec-shared", "Shared ( _n_: an integer )", "Return Lid(_n_).");
        texts.change("lids.html", lid, &format!("{shared}{lid}"));
        let caps = texts.another("caps/1", &[&texts.edition], &caps(), "");
        let after = [&texts.edition, &texts.proposal, &caps];
        let made = |seals: &str, about: &str| {
            let seals = texts.another("seals", &after, seals, about);
            let texts =
                texts.made_of(&[&texts.proposal, &caps, &seals], "Later: lids\nLater.Caps: caps/1, seals");
            texts.map_err(|error| format!("{error:#}"))
        };
        let nothing = chapter("sec-seals", &[]);
        // Both have the operation, and nothing says which one it is.
        let error = made(&nothing, "").expect_err("it is there twice");
        let expected = "in the layer Later.Caps: in the text caps/1: it defines Shared, which lids has, and does not say what it takes the place of";
        assert_eq!(error, expected);
        // The text strikes the one of the other standard.
        let struck = operation("sec-shared-deleted", "Shared ( _n_: an integer )", "Return Cap(_n_).");
        let struck = chapter("sec-seals", &[format!("<del class=\"block\">\n{struck}</del>\n")]);
        let is_right = |files: &Files| {
            let clauses = lean(files, "AnnexB/Later/Caps/Clauses.lean");
            assert!(clauses.contains("def «Old» ") && !clauses.contains("def «Shared» "), "{clauses}");
            assert!(!files.keys().any(|file| file.contains("Caps/Caps/Shared")), "{:?}", files.keys());
            assert!(lean(files, "AnnexB/Later/Lids/Shared.lean").contains("n%\"Lid\""));
        };
        is_right(&made(&struck, "").expect("it is there once"));
        // Or `about.txt` says it, with the reason.
        is_right(
            &made(&nothing, "takes-away: sec-shared of caps/1, for lids has it\n").expect("it is there once"),
        );
        for (seals, about, expected) in [
            (
                &nothing,
                "takes-away: sec-shared of caps/1, \n",
                "not `<clause> of <text>, <why>`: sec-shared of caps/1, ",
            ),
            (
                &nothing,
                "takes-away: sec-shared of caps/1\n",
                "not `<clause> of <text>, <why>`: sec-shared of caps/1",
            ),
            (
                &nothing,
                "takes-away: sec-shared of lids, for a test\n",
                "sec-shared is of caps/1, and not of lids",
            ),
            (
                &nothing,
                "takes-away: sec-other of caps/1, for a test\n",
                "caps/1 has no sec-other, which it takes away",
            ),
            (
                &nothing,
                "takes-away: sec-cap of hats, for a test\n",
                "it takes sec-cap of hats away, and does not come after that text",
            ),
            (
                &nothing,
                "takes-away: sec-caps of caps/1, for a test\n",
                "it takes sec-caps of caps/1 away, and says nothing of sec-cap in it",
            ),
            // What still calls it.
            (
                &nothing,
                "takes-away: sec-shared of caps/1, for a test\ntakes-away: sec-cap of caps/1, for a test\n",
                "",
            ),
        ] {
            let result = made(seals, about);
            match expected {
                "" => assert!(result.is_ok(), "{result:?}"),
                expected => assert!(
                    result.as_ref().is_err_and(|error| error.contains(expected)),
                    "{expected}\n{result:?}"
                ),
            }
        }
        let gone =
            "takes-away: sec-shared of caps/1, for a test\ntakes-away: sec-cap of caps/1, for a test\n";
        texts.change("lids.html", &shared, "");
        let error = made(&nothing, gone).expect_err("it is called");
        assert!(error.contains("a step calls Shared, and nothing defines it any more"), "{error}");
        let error = made(&struck.replace("sec-shared-", "sec-other-"), "").expect_err("it is nowhere");
        assert!(
            error.contains("it strikes sec-other-deleted, and no text before it has sec-other"),
            "{error}"
        );
        // A clause that a text strikes was the one that the other has.
        let seals = texts.another("seals", &after, &struck, "");
        let check = || {
            let read = Read::new(&seals)?;
            read.check(&seals.text()?)
        };
        assert!(check().expect("it is as it was").0);
        texts.write(
            &seals.source.join("spec.html"),
            &struck.replace("Return Cap(_n_).", "Return Cap(_n_) - 1."),
        );
        let error = format!("{:#}", check().expect_err("it was another one"));
        assert!(error.contains("differs: sec-shared-deleted #"), "{error}");
    }

    /// spec 010 FR10: an operation that two texts have with the same header and the same steps is there once, and one that is not the same is an
    /// error that names both. One that the edition has is never the same: a text would have to say what it does with it.
    #[test]
    fn two_texts_can_have_the_same_operation() {
        let texts = Texts::new("same");
        let one =
            |step: &str| chapter("sec-one", &[operation("sec-shared", "Shared ( _n_: an integer )", step)]);
        let of = |name: &str, clauses: &str| texts.another(name, &[&texts.edition], clauses, "");
        let (caps, seals) = (of("caps/1", &one("Return Open(_n_).")), of("seals", &one("Return Open(_n_).")));
        let made =
            || texts.made_of(&[&caps, &seals], "Later: caps/1, seals").map_err(|error| format!("{error:#}"));
        let files = made().expect("it is the same");
        assert!(lean(&files, "AnnexB/Later/Caps/Shared.lean").contains("def «Shared» "));
        assert!(!files.keys().any(|file| file.contains("Seals")), "{:?}", files.keys());
        texts.write(&seals.source.join("spec.html"), &one("Return Open(_n_) - 1."));
        let expected = "in the layer Later: in the text seals: it defines Shared, which caps/1 has, and does not say what it takes the place of";
        assert_eq!(made().expect_err("it is another one"), expected);
        // The fields of a Record, which are no operation.
        let fields = |text: &Edition, name: &str| {
            let table = format!(
                "<emu-clause id=\"sec-{name}\">\n<h1>Boxed Records</h1>\n<emu-table id=\"table-{name}\" caption=\"Boxed Record Fields\">\n\
                 <table>\n<tr>\n<th>Field Name</th>\n<th>Value</th>\n</tr>\n<tr>\n<td>[[Size]]</td>\n<td>an integer</td>\n</tr>\n</table>\n\
                 </emu-table>\n</emu-clause>\n"
            );
            texts.write(&text.source.join("spec.html"), &chapter("sec-one", &[table]));
        };
        fields(&caps, "cap-fields");
        fields(&seals, "seal-fields");
        let error = made().expect_err("both have the fields");
        assert!(error.contains("it defines the fields of Boxed Record, which caps/1 has"), "{error}");
        let again = chapter(
            "sec-one",
            &[operation("sec-open-again", "Open ( _n_: an integer )", "Return BoxOf(_n_).")],
        );
        texts.write(&seals.source.join("spec.html"), &again);
        assert!(made().expect_err("the edition has it").contains("it defines Open, which the edition has"));
    }

    /// spec 010 FR10: an operation of our own that stands in for one of another text is there only in a program that has not that text.
    #[test]
    fn a_stand_in_goes_when_its_text_is_there() {
        let texts = Texts::new("standin");
        let own = |step: &str| {
            texts.words(&format!(
                "{OWN}\n[operations]\nclause sec-lid\n\n  operation Shared(n: integer): integer\n    {step}\n"
            ));
        };
        own("return n");
        let caps = texts.another(
            "caps/1",
            &[&texts.edition],
            &caps().replace("sec-old", "sec-cap-old").replace("Old (", "CapOld ("),
            "",
        );
        let of = |layers: &str| {
            texts.made_of(&[&texts.proposal, &caps], layers).map_err(|error| format!("{error:#}"))
        };
        let alone = of("Later: lids").expect("nobody else has it");
        assert!(alone.keys().any(|file| file.ends_with("OwnOperations.lean")), "{:?}", alone.keys());
        let both = of("Later: lids\nLater.Caps: caps/1").expect("the text has it");
        assert!(lean(&both, "AnnexB/Later/Caps/Caps/Shared.lean").contains(".call n%\"Cap\""));
        // With another header it is another operation, and one of the two is wrong.
        texts.words(&format!("{OWN}\n[operations]\nclause sec-lid\n\n  operation Shared(n: integer, m: integer): integer\n    return n\n"));
        assert!(
            of("Later: lids\nLater.Caps: caps/1").expect_err("two are there").contains("it defines Shared")
        );
    }

    /// spec 010 FR10: a table of a clause stays when the steps that take the place of its own still look something up in it. When none does, the text has to strike it, or
    /// `about.txt` says that it shows only a part.
    #[test]
    fn a_table_that_new_steps_name_stays() {
        let texts = Texts::new("table");
        let sizes = &EDITION[EDITION.find("<emu-table").expect("a table")..];
        let end = sizes.find("</emu-table>").expect("its end") + "</emu-table>".len();
        let table = sizes[..end].replace("table-sizes", "table-caps");
        let caps =
            operation("sec-cap", "Cap ( _n_: an integer )", "Return _n_ minus the length of a small one.")
                .replace("</emu-clause>", &format!("{table}\n</emu-clause>"));
        let caps = texts.another("caps/1", &[&texts.edition], &chapter("sec-caps", &[caps]), "");
        texts.write(
            &caps.data.join("phrasebook.txt"),
            "[tables]\ntable-caps: 1 2 by name\n\n[single]\n$n - #tableValue(~table-caps~, 1, ~small~, 2)\n  $n:sum minus the length of a small one\n",
        );
        let made = |step: &str, more: &str, about: &str| {
            let own = operation("sec-cap", "Cap ( _n_: an integer )", step);
            let own = own.replace("</emu-clause>", &format!("{more}</emu-clause>"));
            let seals =
                texts.another("seals", &[&texts.edition, &caps], &chapter("sec-seals", &[own]), about);
            let files = texts.made_of(&[&caps, &seals], "Later: caps/1, seals");
            files.map(|files| lean(&files, "AnnexB/Later/Program.lean")).map_err(|error| format!("{error:#}"))
        };
        let has = |made: Result<String, String>| made.expect("it reads").contains("table-caps");
        assert!(has(made("Return _n_ - 5 minus the length of a small one.", "", "")));
        let error = made("Return _n_ - 5.", "", "").unwrap_err();
        assert!(
            error.contains("`shows-some: sec-cap` in about.txt says that the rest stays: table-caps"),
            "{error}"
        );
        assert!(has(made("Return _n_ - 5.", "", "shows-some: sec-cap\n")));
        assert!(!has(made("Return _n_ - 5.", &format!("<del class=\"block\">\n{table}\n</del>\n"), "")));
    }

    /// spec 010 FR7, FR10: a later text can correct a step of a clause that it says nothing about, because what it changes elsewhere needs that.
    #[test]
    fn a_later_text_corrects_what_it_does_not_speak_of() {
        let texts = Texts::new("elsewhere");
        let correct = |clause: &str, step: &str| {
            let text =
                format!("correction x\n  in {clause}\n  step 1\n    {step}\n  becomes\n    return Lid(n)\n");
            texts.write(&texts.proposal.data.join("corrections.txt"), &text);
        };
        correct("sec-open Open", "return BoxOf(n)");
        let clauses = lean(&texts.made().expect("it fits"), "AnnexB/Later/Clauses.lean");
        let open = clauses.split("def «Open» ").nth(1).expect("the layer has its own");
        assert!(open.split("def ").next().expect("its steps").contains(".call n%\"Lid\""), "{clauses}");
        correct("sec-open Open", "return BoxOf(n) - 1");
        assert!(texts.error().contains("the standard has something else at step [1]"), "{}", texts.error());
        correct("sec-nowhere Open", "return BoxOf(n)");
        assert!(
            texts.error().contains("the correction x is about sec-nowhere, which no text has"),
            "{}",
            texts.error()
        );
    }

    /// spec 010 FR10: whatever else two texts define is an error that names both: a syntax-directed operation, whose rules would be of the operation before
    /// it, an object, a kind of closure, a constant, and what holds for all built-in objects.
    #[test]
    fn what_two_texts_define_is_named() {
        let part = |items: &str| Transcribed {
            id: "sec-one".to_string(),
            top: "sec-one".to_string(),
            clauses: file::parse(&format!("clause sec-one\n\n{items}")).expect("it reads"),
            layout: String::new(),
            words: Default::default(),
        };
        let text = |name: &str, items: &str| Later {
            name: name.to_string(),
            after: vec!["es".to_string()],
            whose: BTreeMap::new(),
            parts: vec![part(items)],
            shown: vec![],
            ours: None,
            host: vec![],
            instead: vec![],
            gone: vec![],
            elsewhere: vec![],
            shows_some: None,
            older: BTreeSet::new(),
            there_by_now: BTreeSet::new(),
            stands_for: BTreeMap::new(),
            adds_rows: BTreeSet::new(),
            names_shown: BTreeMap::new(),
        };
        let merged = |one: &str, two: &str| {
            let mut parts = vec![];
            merge(&mut parts, &[text("caps", one), text("seals", two)], &BTreeSet::new())
                .map(|()| parts.iter().map(|one| one.part.clauses[0].items.len()).collect::<Vec<_>>())
                .map_err(|error| format!("{error:#}"))
        };
        let size = "  sdo SizeOf(): integer\n\n  rule Letter ::: `b`\n    return 1\n";
        let weight = "  sdo WeightOf(): integer\n\n  rule Letter ::: `a`\n    return 2\n";
        for (one, two, twice) in [
            (size, format!("{weight}\n{size}"), "SizeOf"),
            (size, size.to_string(), "SizeOf"),
            (
                "  sdo SizeOf(): integer\n    return 1\n",
                "  sdo SizeOf(): integer\n    return 1\n".to_string(),
                "SizeOf",
            ),
            (
                "  object %Hat%\n    where is(1)\n",
                "  object %Hat%\n    where is(2)\n".to_string(),
                "the object %Hat%",
            ),
            (
                "  closure Folder(String): String\n",
                "  closure Folder(String): Number\n".to_string(),
                "the closures Folder",
            ),
            (
                "  constants\n    where equal($length, 1)\n",
                "  constants\n    where equal($length, 1)\n".to_string(),
                "the constant $length",
            ),
            (
                "  defaults\n    where writable(true)\n",
                "  defaults\n    where writable(false)\n".to_string(),
                "what holds for all built-in objects",
            ),
        ] {
            let error = format!(
                "in the text seals: it defines {twice}, which caps has, and does not say what it takes the place of"
            );
            assert_eq!(merged(one, &two), Err(error));
        }
        // An operation is the same one, and what comes after it stays.
        let shared = "  operation Shared(): integer\n    return 1\n";
        assert_eq!(merged(shared, &format!("{shared}\n{weight}")), Ok(vec![1, 2]));
        // Rules of an operation that another text declares.
        let rules = |more: &str| format!("  rules SizeOf\n\n  rule Letter ::: `{more}`\n    return 3\n");
        assert_eq!(merged(size, &rules("a")), Ok(vec![2, 2]));
    }

    /// spec 010 FR10: what a text calls by the name of a type is what that text says that the name means. Two that know nothing of each other can
    /// use one name for two things, and a text after both has to say what it means by it.
    #[test]
    fn a_name_of_a_type_means_what_its_text_says() {
        let texts = Texts::new("types");
        let own = |name: &str, heading: &str| {
            let clauses = chapter("sec-one", &[operation(&format!("sec-{name}"), heading, "Return 1.")]);
            clauses.replace("_n_: an integer", "_n_: a size")
        };
        let caps = texts.another("caps/1", &[&texts.edition], &own("cap", "Cap ( _n_: an integer )"), "");
        let seals = texts.another("seals", &[&texts.edition], &own("seal", "Seal ( _n_: an integer )"), "");
        let say = |text: &Edition, what: &str| texts.write(&text.data.join("phrasebook.txt"), what);
        say(&caps, "[typenames]\nsize = String\n");
        say(&seals, "[typenames]\nsize = Number\n");
        let files = texts.made_of(&[&caps, &seals], "Later: caps/1, seals").expect("each has its own");
        let of = |file: &str| lean(&files, &format!("AnnexB/Later/{file}.lean"));
        assert!(of("Caps/Cap").contains("type := .string") && of("Seals/Seal").contains("type := .number"));
        // One that comes after both.
        let after = [&texts.edition, &caps, &seals];
        let last = texts.another("last", &after, &own("last", "Last ( _n_: an integer )"), "");
        let read = || Read::new(&last).map(|_| ()).map_err(|error| format!("{error:#}"));
        let error = read().expect_err("it does not say it");
        assert!(error.contains("`size` means one thing in a text and another in the next"), "{error}");
        say(&last, "[typenames]\nsize = BigInt\n");
        assert_eq!(read(), Ok(()));
        let files =
            texts.made_of(&[&caps, &seals, &last], "Later: caps/1, seals, last").expect("each has its own");
        assert!(lean(&files, "AnnexB/Later/Last/Last.lean").contains("type := .bigint"));
        assert!(lean(&files, "AnnexB/Later/Caps/Cap.lean").contains("type := .string"));
        // What one calls a kind of String can be a kind of Record in another, which needs no meaning.
        let record = own("cap", "Cap ( _n_: an integer )").replace("a size", "a Box Record");
        texts.write(&caps.source.join("spec.html"), &record);
        texts.write(
            &seals.source.join("spec.html"),
            &own("seal", "Seal ( _n_: an integer )").replace("a size", "a Box Record"),
        );
        say(&caps, "[typenames]\nBox Record\n");
        say(&seals, "[typenames]\nBox Record = String\n");
        let files = texts.made_of(&[&caps, &seals], "Later: caps/1, seals").expect("each has its own");
        assert!(lean(&files, "AnnexB/Later/Caps/Cap.lean").contains("type := .record n%\"Box Record\""));
        assert!(lean(&files, "AnnexB/Later/Seals/Seal.lean").contains("type := .string"));
        // In one text a name has one meaning.
        say(&last, "[typenames]\nsize = BigInt\nsize = String\n");
        assert!(read().expect_err("it says two things").contains("which has a meaning already"));
    }

    /// spec 010 FR10, spec 003 FR8: every directory that is written has all of its files at once, those of a layer that is in it, too. One of a layer that
    /// is not made is there with nothing, so that nothing of it stays.
    #[test]
    fn a_layer_that_is_not_made_leaves_nothing() {
        let texts = Texts::new("written");
        let edition = Edition { lean: PathBuf::from("lean/Small"), ..texts.edition.clone() };
        let layer = |name: &str, directory: &str| Layer {
            name: name.to_string(),
            texts: vec![],
            lean: PathBuf::from(directory),
        };
        let all = [
            layer("Later", "lean/Small/Later"),
            layer("Caps", "lean/Caps"),
            layer("Later.Caps", "lean/Caps/Later"),
        ];
        let written = |made: &[Layer]| {
            let files = |of: &str| Files::from([("A/One.lean".to_string(), format!("-- {of}\n"))]);
            let layers = made.iter().map(|layer| (layer.clone(), files(&layer.name))).collect();
            let directories = Made { edition: files("Small"), layers }
                .directories(&edition, &all)
                .expect("each has its place");
            let show = |(directory, files): (PathBuf, Files)| {
                let files: Vec<String> =
                    files.iter().map(|(path, text)| format!("{path} {}", text.trim())).collect();
                format!("{}: {}", directory.display(), files.join(", "))
            };
            directories.into_iter().map(show).collect::<Vec<_>>()
        };
        assert_eq!(
            written(&all),
            [
                "lean/Caps: A/One.lean -- Caps, Later/A/One.lean -- Later.Caps",
                "lean/Small: A/One.lean -- Small, Later/A/One.lean -- Later",
            ]
        );
        assert_eq!(
            written(&all[..1]),
            ["lean/Caps: ", "lean/Small: A/One.lean -- Small, Later/A/One.lean -- Later"]
        );
        assert_eq!(written(&[]), ["lean/Caps: ", "lean/Small: A/One.lean -- Small"]);
    }

    /// spec 010 FR10, spec 004 FR25: a chapter of a text can be a text of its own, for another standard that it amends. Then its units are counted once,
    /// as that one's.
    #[test]
    fn a_chapter_can_be_a_text_of_its_own() {
        let texts = Texts::new("chapter");
        let proposal = Edition { input: "example-lids".to_string(), ..texts.proposal.clone() };
        let chapter = Edition {
            name: "lids-alone".to_string(),
            file: "lids.html".to_string(),
            after: vec![texts.edition.clone(), proposal.clone()],
            ..proposal.clone()
        };
        let of = |text: &Edition, all: &[Edition]| -> BTreeSet<String> {
            let units = Units::new(&Known::default(), text).and_then(|units| units.all());
            let units = coverage::own_units(units.expect("they are counted"), text, all);
            units.expect("each chapter has a text").into_iter().map(|unit| unit.unit).collect()
        };
        let alone = of(&proposal, std::slice::from_ref(&proposal));
        assert!(alone.contains("sec-lid") && alone.contains("sec-boxof"), "{alone:?}");
        let both = [texts.edition.clone(), proposal.clone(), chapter.clone()];
        let (main, own) = (of(&proposal, &both), of(&chapter, &both));
        assert!(!main.contains("sec-lid") && main.contains("sec-boxof"), "{main:?}");
        assert!(own.contains("sec-lid") && own.is_disjoint(&main), "{own:?}");
        assert_eq!(main.union(&own).cloned().collect::<BTreeSet<_>>(), alone);
        assert!(!of(&texts.edition, &both).is_empty());
    }

    /// spec 002 FR10: when many texts are asked for together, one that others come after is read once, whoever asks first for what it defines; and each says what it says when it is asked for alone.
    #[test]
    fn a_text_is_read_once_for_all_that_come_after_it() {
        let texts = Texts::new("once");
        let (edition, proposal) = (&texts.edition, &texts.proposal);
        let after = vec![edition.clone(), proposal.clone()];
        let third = Edition { name: "third".to_string(), after, ..proposal.clone() };
        let (project, before) = (Known::default(), Before::default());
        let names = |units: Result<Units>| -> Vec<String> {
            let units = units.and_then(|units| units.all()).expect("they are counted");
            units.into_iter().map(|unit| format!("{} {:?} {:?}", unit.unit, unit.waits, unit.uses)).collect()
        };
        for text in [&third, proposal, edition] {
            let together = names(Units::with(&project, text, &before));
            assert!(!together.is_empty());
            assert_eq!(together, names(Units::new(&project, text)), "{}", text.name);
        }
        let of = |text| before.of(&project, text).expect("it is read");
        assert!(Arc::ptr_eq(&of(edition), &of(edition)) && Arc::ptr_eq(&of(proposal), &of(proposal)));
        assert!(!Arc::ptr_eq(&of(edition), &of(proposal)));
    }

    /// spec 010 FR10, spec 004 FR25: two texts can have chapters of the same file, each those that the other leaves out, and each unit is counted once.
    #[test]
    fn two_texts_can_share_a_file() {
        let texts = Texts::new("shared");
        texts.change("spec.html", "Whatever stands here is not read.", "Return 1.");
        let proposal = Edition { input: "example-lids".to_string(), ..texts.proposal.clone() };
        let of = |without: &[&str]| {
            let data = texts.proposal.data.with_file_name("elsewhere");
            texts.write(&data.join("phrasebook.txt"), "");
            texts.write(&data.join("about.txt"), "");
            let (name, without) =
                ("elsewhere".to_string(), without.iter().map(|top| top.to_string()).collect());
            let other = Edition { name, data, without, ..proposal.clone() };
            let both = [texts.edition.clone(), proposal.clone(), other];
            let own = |text: &Edition| -> Result<BTreeSet<String>> {
                let units = Units::new(&Known::default(), text)?.all()?;
                let own = coverage::own_units(units, text, &both)?;
                Ok(own.into_iter().map(|unit| unit.unit).collect())
            };
            (own(&proposal), own(&both[2]))
        };
        let (main, other) = of(&["sec-lids", "sec-amendments"]);
        let (main, other) = (main.expect("they are counted"), other.expect("they are counted"));
        assert!(main.contains("sec-lid") && main.contains("sec-boxof"), "{main:?}");
        assert_eq!(other, BTreeSet::from(["sec-elsewhere-more".to_string()]));
        assert!(!main.contains("sec-elsewhere-more"), "{main:?}");
        let error = of(&["sec-lids", "sec-amendments", "sec-elsewhere"]).0.expect_err("nobody has it");
        assert_eq!(error.to_string(), "no text has the chapter sec-elsewhere of example-lids");
    }

    /// spec 010 FR7, FR10, spec 012 FR8: a correction that only some profiles have is listed with the layer that has it, and not with the edition,
    /// whose modules are the same whether the texts are there or not.
    #[test]
    fn a_layer_has_the_corrections_of_its_texts() {
        let texts = Texts::new("asked");
        let before = texts.made().expect("it reads");
        assert!(!before.contains_key("AnnexB/Later/Corrections.lean"));
        let text = "correction one-more\n  in sec-lid Lid\n  step 2\n    return lid\n  becomes\n    if #has(~one-more~) then return 9\n    return lid\n";
        texts.write(&texts.proposal.data.join("corrections.txt"), text);
        let after = texts.made().expect("it is corrected");
        assert_eq!(before["Corrections.lean"], after["Corrections.lean"]);
        let own = lean(&after, "AnnexB/Later/Corrections.lean");
        assert!(own.contains("namespace Test.Gen.AnnexB.Later ") && own.contains("n%\"one-more\""), "{own}");
    }

    /// spec 010 FR10: a text that is a whole standard is read for the clauses that `has` names. The others are neither read nor counted, also where
    /// no wording is known; a clause of the edition is replaced, and what it says as that one does is a unit there and not here.
    #[test]
    fn a_whole_standard_is_read_for_some_clauses() {
        let texts = Texts::new("some");
        let clause = |id: &str, header: &str, more: &str, steps: &str| {
            format!(
                "<emu-clause id=\"{id}\" type=\"abstract operation\">\n  <h1>{header}</h1>\n  <dl class=\"header\">\n  </dl>\n{more}  <emu-alg>\n{steps}  </emu-alg>\n</emu-clause>\n"
            )
        };
        let more = "  <p>It counts.</p>\n  <p>Twice, in this edition.</p>\n";
        let next = [
            clause("sec-old", "Old ( ): an integer", more, "    1. Return New(2).\n"),
            clause("sec-new", "New ( _n_: an integer ): an integer", "", "    1. Return _n_.\n"),
            clause(
                "sec-unknown",
                "Unknown ( ): an integer",
                "",
                "    1. Whatever stands here is not read.\n",
            ),
        ];
        let about = "has: counting: sec-old, sec-new\n";
        let text = texts.another("next", &[&texts.edition], &next.concat(), about);
        assert_eq!(text.chosen().expect("it says so").len(), 2);
        let made = texts.made_of(&[&text], "Later: next").expect("it fits");
        assert!(lean(&made, "AnnexB/Later/Next/New.lean").contains("def «New» "));
        assert!(lean(&made, "AnnexB/Later/Clauses.lean").contains("def «Old» "));
        assert!(!made.values().any(|text| text.contains("Unknown")));

        // The edition has one of the two sentences.
        let path = texts.edition.source.join("spec.html");
        let old = edition::read(&path).expect("it reads");
        let with = old.replace(
            "    <h1>Old ( ): an integer</h1>\n    <dl class=\"header\">\n    </dl>\n",
            "    <h1>Old ( ): an integer</h1>\n    <dl class=\"header\">\n    </dl>\n    <p>It counts.</p>\n",
        );
        assert_ne!(old, with);
        texts.write(&path, &with);
        let units =
            Units::new(&Known::default(), &text).and_then(|units| units.all()).expect("they are counted");
        let state = |name: &str| {
            units
                .iter()
                .find(|unit| unit.unit == name)
                .map(|unit| (unit.excluded.is_some(), unit.waits.len()))
        };
        assert_eq!(state("sec-old/prose-1"), Some((true, 0)));
        assert_eq!(state("sec-old/prose-2"), Some((false, 1)));
        assert_eq!((state("sec-new"), state("sec-unknown")), (Some((false, 0)), None));

        for (about, expected) in [
            ("has: counting: sec-old, sec-none\n", "the text has no clauses sec-none"),
            ("has: counting: sec-old\nhas: again: sec-old\n", "next has sec-old twice"),
            ("has: sec-old\n", "not `<what>: <clauses>`"),
        ] {
            texts.write(&text.data.join("about.txt"), about);
            let error = format!("{:#}", texts.made_of(&[&text], "Later: next").expect_err("it is refused"));
            assert!(error.contains(expected), "{error}");
        }
    }

    /// spec 004 FR25, spec 010 FR10: a sentence that a proposal shows with what it changes, and that the clause of the edition has as well, is a unit there and none of the proposal, unless
    /// `marks.txt` of the proposal says what makes it true here; one that is new waits. A function of which only the heading is shown, for what stands inside of its clause, is no unit
    /// that waits for steps, and with another heading it is one.
    #[test]
    fn what_a_proposal_only_repeats_is_the_editions() {
        let texts = Texts::new("repeats");
        let clause = |heading: &str, more: &str, rest: &str| {
            format!(
                "<emu-clause id=\"sec-old\" type=\"abstract operation\">\n  <h1>{heading}: an integer</h1>\n  <dl class=\"header\">\n  </dl>\n{more}{rest}</emu-clause>\n"
            )
        };
        let steps = "  <emu-alg>\n    1. Return 7.\n  </emu-alg>\n";
        let path = texts.edition.source.join("spec.html");
        let old = edition::read(&path).expect("it reads");
        let (said, new) = ("  <p>It counts to _n_.</p>\n", "  <p>It counts <ins>twice</ins>.</p>\n");
        let from = old.find("  <emu-clause id=\"sec-old\"").expect("it has it");
        let to = from + old[from..].find("</emu-clause>\n").expect("it ends") + "</emu-clause>\n".len();
        texts.write(&path, &format!("{}{}{}", &old[..from], clause("Old ( )", said, steps), &old[to..]));
        let state = |text: &str, marks: &str| {
            let text = texts.another("seals", &[&texts.edition], text, "");
            texts.write(&text.data.join("marks.txt"), marks);
            let units =
                Units::new(&Known::default(), &text).and_then(|units| units.all()).expect("they are counted");
            let own = units.iter().filter(|unit| unit.unit.split('/').next() == Some("sec-old"));
            own.map(|unit| (unit.unit.clone(), unit.excluded.is_some(), !unit.waits.is_empty()))
                .collect::<Vec<_>>()
        };
        let is = |all: &[(&str, bool, bool)]| {
            all.iter().map(|(name, out, waits)| (name.to_string(), *out, *waits)).collect::<Vec<_>>()
        };
        let whole = clause("Old ( )", &format!("{said}{new}"), steps);
        assert_eq!(
            state(&whole, ""),
            is(&[
                ("sec-old/prose-1", true, false),
                ("sec-old/prose-2", false, true),
                ("sec-old", false, false)
            ])
        );
        let marked = state(&whole, "sec-old/prose-1 head\n");
        assert_eq!(marked[0], ("sec-old/prose-1".to_string(), false, true));
        // What a phrasebook says of a sentence wherever it stands is asked of one that is new, and not of one that the edition has.
        let table = |cell: &str| {
            format!(
                "  <emu-table id=\"table-counts\" caption=\"Counts\">\n    <table>\n      <tr>\n        <th>Size</th>\n        <th>What it does</th>\n      </tr>\n      <tr>\n        <td>~small~</td>\n        <td>{cell}</td>\n      </tr>\n    </table>\n  </emu-table>\n"
            )
        };
        let old = edition::read(&path).expect("it reads");
        texts.write(&path, &old.replacen(steps, &format!("{steps}{}", table("It counts sheep.")), 1));
        let counted = |cell: &str| {
            let text = clause("Old ( )", said, &format!("{steps}{}", table(cell)));
            let text = texts.another("seals", &[&texts.edition], &text, "");
            texts.write(
                &text.data.join("phrasebook.txt"),
                "[tables]\ntable-counts: 1\n\n[sentences]\nsteps sec-nowhere\n  It counts ….\n",
            );
            texts.write(&text.data.join("marks.txt"), "");
            Units::new(&Known::default(), &text).and_then(|units| units.all()).map(|units| units.len())
        };
        assert_eq!(counted("It counts sheep.").expect("nobody asks what its mark names"), 4);
        let error = format!("{:#}", counted("It counts goats.").unwrap_err());
        assert!(error.contains("the text has no `sec-nowhere`"), "{error}");
        // Only the heading, and a clause in it.
        let inside = operation("sec-inside", "Inside ( _n_: an integer )", "Return _n_.");
        assert_eq!(state(&clause("Old ( )", "", &inside), ""), is(&[("sec-old", true, false)]));
        assert_eq!(state(&clause("Older ( )", "", &inside), ""), is(&[("sec-old", false, true)]));
    }

    /// spec 004 FR25, spec 010 FR10: what calls something that a proposal only repeats calls the unit of the edition, by a term of a sentence, by its heading in steps and by an id. What it
    /// defines anew is called there.
    #[test]
    fn what_calls_a_repeated_definition_calls_the_editions() {
        let texts = Texts::new("calls");
        let clause = |says: &str, rest: &str| {
            format!(
                "<emu-clause id=\"sec-things\">\n  <h1>Things</h1>\n  <p>{says}</p>\n{rest}</emu-clause>\n"
            )
        };
        let (thing, other) = ("A <dfn>thing</dfn> is a number.", "A <dfn>thing</dfn> is an integer.");
        let path = texts.edition.source.join("spec.html");
        let old = edition::read(&path).expect("it reads");
        let from = old.find("  <emu-clause id=\"sec-old\"").expect("it has it");
        texts.write(&path, &format!("{}{}{}", &old[..from], clause(thing, ""), &old[from..]));
        let uses = |things: &str| {
            let asks =
                "<p>Each thing must be small, as <emu-xref href=\"#sec-things\"></emu-xref> says.</p>\n";
            let text = clause(
                things,
                &format!("  <emu-clause id=\"sec-asks\">\n    <h1>Asks</h1>\n    {asks}  </emu-clause>\n"),
            );
            let text = texts.another("seals", &[&texts.edition], &text, "");
            let text = Edition { input: "example-seals".to_string(), ..text };
            let units =
                Units::new(&Known::default(), &text).and_then(|units| units.all()).expect("they are counted");
            let asks =
                units.into_iter().find(|unit| unit.unit == "sec-asks/requirement-1").expect("it is one");
            asks.uses.into_iter().collect::<Vec<_>>()
        };
        assert_eq!(uses(thing), [format!("{}:sec-things/definition-1", texts.edition.input)]);
        assert!(uses(other).contains(&"example-seals:sec-things/definition-1".to_string()));
    }

    /// spec 004 FR25, spec 010 FR10: what a step calls is some unit's, or nobody knows what the step needs. But for the steps that a clause for an older edition shows, which no longer run, and for a
    /// method that only the Records of other texts have, which the phrasebook says.
    #[test]
    fn what_nothing_defines_is_named() {
        let texts = Texts::new("unknown");
        let units = |step: &str, about: &str, words: &str| {
            let old = operation("sec-old", "Old ( )", step);
            let text = texts.another("seals", &[&texts.edition], &chapter("sec-seals", &[old]), about);
            texts.write(&text.data.join("phrasebook.txt"), words);
            let units = Units::new(&Known::default(), &text).and_then(|units| units.all());
            units.map(|units| units.len()).map_err(|error| format!("{error:#}"))
        };
        let words = "[atom]\n$x.$m()\n  $x.$m()\n";
        let why = "what no unit defines:\nsec-old calls (Method, \"Hide\")";
        assert_eq!(units("Return _x_.Hide().", "", words).unwrap_err(), why);
        assert!(units("Return _x_.Hide().", "", &format!("{words}\n[without]\nHat Record.Hide\n")).is_ok());
        assert!(units("Return _x_.Hide().", "", &format!("{words}\n[without]\nHat Record.Lift\n")).is_err());
        assert!(units("Return _x_.Hide().", "older: sec-old\n", words).is_ok());
    }

    /// spec 010 FR10: a chapter that `about.txt` leaves to another text of the same file takes nothing away, and has taken in nothing.
    #[test]
    fn a_chapter_of_another_text_takes_nothing_away() {
        let texts = Texts::new("theirs");
        let caps = texts.another("caps/1", &[&texts.edition], &caps(), "");
        let struck = operation("sec-shared-deleted", "Shared ( _n_: an integer )", "Return Cap(_n_).");
        let chapters = format!(
            "{}{}",
            chapter("sec-seals", &[operation("sec-seal", "Seal ( _n_: an integer )", "Return _n_.")]),
            chapter("sec-theirs", &[format!("<del class=\"block\">\n{struck}</del>\n")])
        );
        let gone = |without: &[&str]| {
            let text = texts.another("seals", &[&texts.edition, &caps], &chapters, "");
            let text = Edition { without: without.iter().map(|id| id.to_string()).collect(), ..text };
            text.taken_away().expect("it is known").into_iter().map(|gone| gone.clause).collect::<Vec<_>>()
        };
        assert_eq!(gone(&[]), ["sec-shared"]);
        assert!(gone(&["sec-theirs"]).is_empty());
    }

    /// spec 010 FR10, spec 015 FR16: Annex B does not apply to modules and a later text does. So a layer whose texts change what a |Module| can have
    /// in it, or what a node there must cover, has a grammar for modules: the edition's with these changes, and without what only the annex has.
    #[test]
    fn a_layer_has_a_grammar_of_modules() {
        let texts = Texts::new("modules");
        let grammar =
            |productions: &str| format!("<emu-grammar type=\"definition\">\n{productions}  </emu-grammar>\n");
        let clause =
            |id: &str, more: &str| format!("<emu-clause id=\"{id}\">\n  <h1>G</h1>\n  {more}</emu-clause>\n");
        let own = "    Module :\n      Item\n\n    Item :\n      `a`\n";
        let annex = "<emu-annex id=\"sec-additional-ecmascript-features-for-web-browsers\" normative>";
        let path = texts.edition.source.join("spec.html");
        let old = edition::read(&path).expect("it reads");
        texts.write(&path, &old.replace(annex, &format!("{}{annex}", clause("sec-modules", &grammar(own)))));
        let made = |productions: &str| {
            let text =
                texts.another("next", &[&texts.edition], &clause("sec-modules", &grammar(productions)), "");
            texts.made_of(&[&text], "Later: next").expect("it fits")
        };
        let new = made(
            "    Module :\n      Item\n\n    Item :\n      `a`\n      Other\n\n    Other :\n      `b`\n\n    Apart :\n      `c`\n",
        );
        let modules = lean(&new, "AnnexB/Later/ModuleGrammar.lean");
        assert!(modules.contains("namespace Test.Gen.Later") && modules.contains("def «Item» "), "{modules}");
        assert!(modules.contains("def «Other» ") && !modules.contains("Apart"), "{modules}");
        // The same grammar needs none, and neither does a production that no module has.
        assert!(!made(own).contains_key("AnnexB/Later/ModuleGrammar.lean"));
        let apart = made(&format!("{own}\n    Apart :\n      `c`\n"));
        assert!(!apart.contains_key("AnnexB/Later/ModuleGrammar.lean"));
    }

    /// spec 010 FR12, spec 004 FR25: the sentences of a text without layouts have their marks in a file, each by the name of its unit.
    #[test]
    fn a_text_without_layouts_has_its_marks_in_a_file() {
        let texts = Texts::new("marks");
        texts.change(
            "lids.html",
            "  <h1>Letters with a lid</h1>\n",
            "  <h1>Letters with a lid</h1>\n  <p>A lid can sit on a letter.</p>\n",
        );
        let layout = || {
            let read = Read::new(&texts.proposal)?;
            let part = read.transcribed.into_iter().find(|part| part.layout.contains("A lid can sit"));
            anyhow::Ok(part.expect("a part has the sentence").layout)
        };
        assert!(layout().expect("it reads").contains("<p>A lid can sit on a letter.</p>"));
        let marks = |text: &str| texts.write(&texts.proposal.data.join("marks.txt"), text);
        marks("# What we say.\nsec-letters-with-lids/prose-1 reader\n");
        assert!(layout().expect("it reads").contains("<p>{{= reader}}A lid can sit on a letter.</p>"));
        for (text, expected) in [
            (
                "sec-letters-with-lids/prose-2 reader\n",
                "marks.txt of lids has no such units: sec-letters-with-lids/prose-2",
            ),
            ("sec-lid/prose-1 nonsense\n", "the mark of sec-lid/prose-1"),
            ("sec-lid/prose-1 reader\nsec-lid/prose-1 head\n", "sec-lid/prose-1 has two marks"),
        ] {
            marks(text);
            let error = format!("{:#}", layout().unwrap_err());
            assert!(error.contains(expected), "{error}");
        }
    }

    /// spec 010 FR1, FR10: an operation that a text leaves to an implementation has the steps that ours has, and only one that it leaves.
    #[test]
    fn what_a_text_leaves_open_has_our_steps() {
        let texts = Texts::new("open");
        let ours = |id: &str, header: &str| {
            texts.words(&format!("{OWN}\n[implementation]\nclause {id}\n\n  {header}\n    return 7\n"));
        };
        let steps = "    1. Let _lid_ be the lid that sits on _n_.\n    1. Return _lid_.\n";
        ours("sec-lid", "operation Lid(n: integer): integer");
        assert!(texts.error().contains("the text has steps for Lid"), "{}", texts.error());
        let ours = |id: &str, header: &str| {
            let text = format!("[implementation]\nclause {id}\n\n  {header}\n    return 7\n");
            texts.write(&texts.proposal.data.join("phrasebook.txt"), &text);
        };
        texts.change("lids.html", steps, "").change("lids.html", "  <emu-alg>\n  </emu-alg>\n", "");
        texts.change(
            "lids.html",
            "type=\"abstract operation\"",
            "type=\"implementation-defined abstract operation\"",
        );
        ours("sec-lid", "implementation operation Lid(n: integer): integer");
        let new = lean(&texts.made().expect("it is given"), "AnnexB/Later/Lids/Lid.lean");
        assert!(new.contains(".math 7 1"), "{new}");
        ours("sec-lid", "implementation operation Lid(): integer");
        assert!(texts.error().contains("sec-lid does not declare implementation operation Lid(): integer"));
    }

    /// spec 004 FR25: a later text has units like its edition, under the name of its input. What its steps and its words mean is what it defines
    /// itself, and else what the edition does. Of a chapter about another standard nothing is done.
    #[test]
    fn a_later_text_has_units() {
        let texts = Texts::new("units");
        texts.change("lids.html", "Return _lid_.", "Return Open(_lid_).");
        texts.change(
            "lids.html",
            "  <h1>Letters with a lid</h1>\n",
            "  <h1>Letters with a lid</h1>\n  <p>A <dfn>lidded letter</dfn> has one more.</p>\n",
        );
        let proposal = Edition { input: "example-lids".to_string(), ..texts.proposal.clone() };
        let units =
            Units::new(&Known::default(), &proposal).and_then(|units| units.all()).expect("they are counted");
        let of =
            |name: &str| units.iter().find(|unit| unit.unit == name).unwrap_or_else(|| panic!("no {name}"));
        assert!(units.iter().all(|unit| unit.text == "example-lids"));
        let state = |name: &str| {
            let unit = of(name);
            let list = |all: &BTreeSet<String>| all.iter().cloned().collect::<Vec<_>>().join(", ");
            (list(&unit.waits), list(&unit.uses), unit.page.display().to_string())
        };
        let file = |name: &str| name.to_string();
        assert_eq!(state("sec-lid"), (String::new(), "ecma262:sec-open".to_string(), file("lids.html")));
        assert_eq!(
            state("sec-boxof"),
            (String::new(), "example-lids:sec-lid".to_string(), file("spec.html"))
        );
        assert_eq!(state("sec-letters-with-lids/production-1").0, "");
        assert_eq!(state("sec-letters-with-lids/definition-1").0, "a sentence outside a list");
        assert_eq!(state("sec-elsewhere-more").0, "an algorithm that is no data yet");
        // The edition's own units are as they were.
        let edition = Units::new(&Known::default(), &texts.edition)
            .and_then(|units| units.all())
            .expect("they are counted");
        let open = edition.iter().find(|unit| unit.unit == "sec-open").expect("it is there");
        assert_eq!(open.uses, BTreeSet::from(["ecma262:sec-boxof".to_string()]));
    }
}
