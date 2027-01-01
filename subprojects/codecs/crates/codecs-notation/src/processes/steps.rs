//! What the sentences of a process do, one after the other, as statements.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, bail, ensure};

use crate::columns;
use crate::families;
use crate::processes::meaning::{asked_of_frame, between, chosen, meaning, over};
use crate::processes::signatures::{Signature, given_back};
use crate::processes::tree::{Node, What};
use crate::processes::{Reader, State, first_open};
use crate::readings::Reading;
use crate::scopes;
use crate::tree::{Expr, Item, Output, Stmt};
use crate::words::phrases::REQUIRES;
use crate::words::{self, Clause, Condition, Input, Invoke, Range, Sentence, Start, Subject, Value};

/// Whether some steps use a variable that no loop among them goes through.
fn are_used(all: &[Stmt], name: &str) -> bool {
    let is_it = |own: &Expr| {
        let mut found = false;
        own.walk(&mut |own| found |= matches!(own, Expr::Name(own) if own == name));
        found
    };
    all.iter().any(|own| match own {
        Stmt::For(first, _, _, _)
            if matches!(first.as_deref(), Some(Stmt::Set(Expr::Name(own), ..)) if own == name) =>
        {
            false
        }
        Stmt::For(_, own, _, body) | Stmt::While(own, body) | Stmt::DoWhile(body, own) => {
            is_it(own) || are_used(std::slice::from_ref(&**body), name)
        }
        Stmt::Block(all) | Stmt::Said(_, all) => are_used(all, name),
        Stmt::If(own, yes, no) => {
            is_it(own)
                || are_used(std::slice::from_ref(&**yes), name)
                || no.as_ref().is_some_and(|no| are_used(std::slice::from_ref(&**no), name))
        }
        other => other.expressions().into_iter().any(is_it),
    })
}

/// Whether a step gives a variable its value.
fn writes(own: &Stmt, name: &str) -> bool {
    // What a loop counts with is its own.
    match own {
        Stmt::Set(Expr::Name(own), ..) => own == name,
        Stmt::Block(all) | Stmt::Said(_, all) => all.iter().any(|own| writes(own, name)),
        Stmt::For(_, _, _, body) | Stmt::While(_, body) | Stmt::DoWhile(body, _) => writes(body, name),
        Stmt::If(_, yes, no) => writes(yes, name) || no.as_ref().is_some_and(|no| writes(no, name)),
        _ => false,
    }
}

/// What is said of luma, as it holds for the component that is decoded: its arrays are those of that component, and what has one name for luma and one for both of
/// the others is one of the two.
pub fn of_each_component(own: &mut Expr) {
    let component = || Box::new(Expr::Name("Component".into()));
    let is_luma = || Box::new(Expr::Between("==".into(), component(), Box::new(Expr::Number("0".into()))));
    let either =
        |yes: Expr, no: Expr| Expr::Paren(Box::new(Expr::Choice(is_luma(), Box::new(yes), Box::new(no))));
    match own {
        Expr::At(array, index) => {
            let is_one = matches!(&**array, Expr::Name(name) if families::BY_COMPONENT.contains(&&**name));
            if is_one && matches!(&**index, Expr::Number(own) if own == "0") {
                *index = component();
            }
        }
        Expr::Name(name) => {
            let Some(of) = name.strip_suffix("_Y") else { return };
            if ["BitDepth", "QPprime"].contains(&of) {
                *own = either(Expr::Name(format!("{of}_Y ")), Expr::Name(format!("{of}_C")));
            }
        }
        Expr::Call(name, all) if name == "Clip1_Y" => {
            *own =
                either(Expr::Call("Clip1_Y ".into(), all.clone()), Expr::Call("Clip1_C".into(), all.clone()));
        }
        _ => {}
    }
}

/// The variables that the loops of a step count with, one directly inside of the other.
fn counts(own: &Stmt) -> Vec<String> {
    match own {
        Stmt::For(Some(first), _, _, body) => {
            let Stmt::Set(Expr::Name(name), ..) = &**first else { return vec![] };
            std::iter::once(name.clone()).chain(counts(body)).collect()
        }
        Stmt::Block(all) if all.len() == 1 => counts(&all[0]),
        _ => vec![],
    }
}

/// Put a step before what the innermost of these loops does.
fn put_inside(own: &mut Stmt, step: Stmt) {
    match own {
        Stmt::For(_, _, _, body) => put_inside(body, step),
        Stmt::Block(all) if all.len() == 1 && matches!(all[0], Stmt::For(..)) => {
            put_inside(&mut all[0], step)
        }
        Stmt::Block(all) => all.insert(0, step),
        other => {
            let old = std::mem::replace(other, Stmt::Break);
            *other = Stmt::Block(vec![step, old]);
        }
    }
}

/// `Let z be 2 * x - y. The samples p[ x ][ y ] with x, y = 0..3 are …`: what is said of `z` is so for each `x` and `y` of the loops behind it, and goes into them.
pub fn for_each_place(all: &mut Vec<Stmt>, inputs: &[String]) {
    for at in (0..all.len().saturating_sub(1)).rev() {
        let Stmt::Set(Expr::Name(own), _, value) = &all[at] else { continue };
        let counts = counts(&all[at + 1]);
        let is_known = |name: &str| {
            inputs.iter().any(|own| own == name) || all[..at].iter().any(|own| writes(own, name))
        };
        let mut is_of_each = false;
        value.walk(&mut |own| {
            is_of_each |= matches!(own, Expr::Name(name) if counts.contains(name) && !is_known(name));
        });
        if is_of_each && !counts.contains(own) {
            let step = all.remove(at);
            put_inside(&mut all[at], step);
        }
    }
}

/// Whether a name is in an expression.
fn has(own: &Expr, name: &str) -> bool {
    let mut is_there = false;
    own.walk(&mut |one| is_there |= matches!(one, Expr::Name(own) if own == name));
    is_there
}

/// Whether all that a step does is to say what a variable is: a loop or a case that writes it besides has its own place.
fn is_definition(own: &Stmt, name: &str) -> bool {
    match own {
        // `a = a - b` changes what it was, and needs that.
        Stmt::Set(Expr::Name(own), mark, from) => own == name && mark == "=" && !has(from, name),
        // Whatever the case is, it says this and nothing else.
        Stmt::If(is, yes, Some(no)) => !has(is, name) && is_definition(yes, name) && is_definition(no, name),
        Stmt::Block(all) if all.len() == 1 && !matches!(all[0], Stmt::Block(_)) => {
            is_definition(&all[0], name)
        }
        Stmt::Block(all) => {
            matches!(&all[..], [Stmt::Block(all)] if all.first().is_some_and(|own| is_definition(own, name)))
        }
        _ => false,
    }
}

/// `a = b + 1, where b = 2`: what a step needs is done before it, when nothing before it does so.
pub fn definitions_first(all: &mut Vec<Stmt>, known: &BTreeSet<String>) -> Result<()> {
    // What has a value here already: `known`, and what was written before.
    let mut known = known.clone();
    let mut at = 0;
    let mut moves = 0;
    while at < all.len() {
        // Two that need each other have no order.
        ensure!(moves < 100, "what steps need of each other has no order");
        // Inside of a case or of a loop it is the same.
        fn inside(own: &mut Stmt, known: &BTreeSet<String>) -> Result<()> {
            match own {
                // What is said by hand stands in the order in which it is meant.
                Stmt::Block(own) if matches!(&own[..], [Stmt::Block(_)]) => {}
                Stmt::Block(own) => definitions_first(own, known)?,
                Stmt::For(first, _, _, body) => {
                    let mut known = known.clone();
                    if let Some(Stmt::Set(Expr::Name(own), ..)) = first.as_deref() {
                        known.insert(own.clone());
                    }
                    inside(body, &known)?;
                }
                Stmt::While(_, body) => inside(body, known)?,
                Stmt::If(_, yes, no) => {
                    inside(yes, known)?;
                    no.iter_mut().try_for_each(|own| inside(own, known))?;
                }
                _ => {}
            }
            Ok(())
        }
        inside(&mut all[at], &known)?;
        let mut read = Vec::new();
        for own in all[at].expressions() {
            own.walk(&mut |own| {
                if let Expr::Name(name) = own {
                    read.push(name.clone());
                }
            });
        }
        // A loop, too.
        if let Stmt::For(_, _, _, body) = &all[at] {
            body.walk(&mut |step| {
                for own in step.expressions() {
                    own.walk(&mut |own| {
                        if let Expr::Name(name) = own {
                            read.push(name.clone());
                        }
                    });
                }
            });
        }
        let is_new = |name: &&String| !known.contains(*name) && !writes(&all[at], name);
        let from = read
            .iter()
            .filter(is_new)
            .find_map(|name| (at + 1..all.len()).find(|&from| is_definition(&all[from], name)));
        match from {
            Some(from) => {
                let own = all.remove(from);
                all.insert(at, own);
                moves += 1;
            }
            None => {
                all[at].walk(&mut |own| match own {
                    Stmt::Set(to, ..) | Stmt::Read(to, _) => known.extend(to.base().map(str::to_string)),
                    Stmt::Invoke(_, _, all) => {
                        known.extend(all.iter().filter_map(|own| own.to.base()).map(str::to_string));
                    }
                    _ => {}
                });
                at += 1;
            }
        }
    }
    Ok(())
}

/// The statements of a list, and where those of each item begin: by its mark.
#[derive(Default)]
pub struct Steps {
    pub all: Vec<Stmt>,
    items: Vec<(String, usize)>,
}

/// An output that is meant by its place, until all processes are known.
const NUMBERED: &str = "#";

/// Steps that are done again, until the list that they are in says what they are.
const REPEAT: &str = "steps";

/// What stands for the items of a list in what is said by hand about its head.
const ITEMS: &str = "items";

/// And for all that comes behind that list in its section: some of its steps can need that.
const BEHIND: &str = "behind";

/// What stands where a paragraph was not read: a function that nobody has, which ends the run by its place.
fn open(section: &str, what: &str) -> Stmt {
    Stmt::Do(Expr::Call(format!("section {section}, {what}"), vec![]))
}

/// Whether a statement stands for what was not read.
pub fn is_open(own: &Stmt) -> bool {
    matches!(own, Stmt::Do(Expr::Call(name, all)) if all.is_empty() && name.starts_with("section "))
}

impl Reader<'_> {
    /// What several do, one after the other.
    pub fn list(&mut self, all: &[Node], steps: &mut Steps) -> Result<()> {
        let mut at = 0;
        while at < all.len() {
            let node = &all[at];
            at += 1;
            // A case that holds for what comes behind it, too, or a loop around that.
            if let Some(own @ (Reading::Case(_, until) | Reading::Each(.., until))) = self.by_hand(node) {
                let is_behind = |own: &Node| own.is_words() && own.number > *until;
                let end = all[at..].iter().position(is_behind).map_or(all.len(), |count| at + count);
                let mut inside = Steps::default();
                self.state(node.number, State::ByHand);
                let count = self.around.len();
                if let Reading::Each(names, ..) = own {
                    self.around.extend(names.split(',').map(str::to_string));
                }
                self.list(&node.children, &mut inside)?;
                self.list(&all[at..end], &mut inside)?;
                self.around.truncate(count);
                match own {
                    // `i,j` are two loops.
                    Reading::Each(names, from, to, condition, _) => {
                        if let Some(condition) = condition {
                            let all = std::mem::take(&mut inside.all);
                            inside.all.push(Stmt::If(condition.clone(), Box::new(Stmt::Block(all)), None));
                        }
                        let range = |name: &str| Range {
                            words: vec![],
                            name: name.into(),
                            how: vec![],
                            from: from.clone(),
                            to: Some((vec![], to.clone())),
                        };
                        let ranges: Vec<Range> = names.split(',').map(range).collect();
                        steps.all.extend(over(&ranges, inside.all));
                    }
                    Reading::Case(condition, _) => {
                        let body = Box::new(Stmt::Block(inside.all));
                        steps.all.push(Stmt::If(condition.clone(), body, None));
                    }
                    _ => {}
                }
                let place = format!("{}/{}", self.section, node.number);
                steps.all.iter_mut().for_each(|own| own.placed(&place));
                at = end;
                continue;
            }
            let before = steps.all.len();
            self.node(node, steps)?;
            // A piece or a table is one unit, whatever steps it has.
            if !node.is_words() {
                let place = format!("{}/{}", self.section, node.number);
                steps.all.iter_mut().skip(before).for_each(|own| own.placed(&place));
            }
            let asks = |own: &&mut Stmt| {
                let mut is_there = false;
                own.walk(&mut |one| {
                    is_there |= matches!(one, Stmt::Do(Expr::Call(name, _)) if name == BEHIND)
                });
                is_there
            };
            if let Some(own) = steps.all.iter_mut().skip(before).find(asks) {
                let mut rest = Steps::default();
                self.list(&all[at..], &mut rest)?;
                put(own, BEHIND, &|_| Some(rest.all.clone()));
                return Ok(());
            }
        }
        Ok(())
    }

    /// What one paragraph does, with what stands under it.
    pub fn node(&mut self, node: &Node, steps: &mut Steps) -> Result<()> {
        steps.items.push((node.mark().unwrap_or_default().to_string(), steps.all.len()));
        let place = || (self.section.clone(), node.number);
        if !node.is_words() && self.by_hand(node).is_some() {
            return self.paragraph(node, &Ok(vec![]), steps);
        }
        match &node.what {
            What::Piece(Some(read)) => {
                self.pieces.insert(place());
                for item in &read.items {
                    match item {
                        Item::Step(step) => {
                            // A loop that is around it already is said once more.
                            let mut own = step;
                            while self.spec.counts_together
                                && let Stmt::For(Some(first), _, _, body) = own
                                && let Stmt::Set(Expr::Name(name), ..) = &**first
                                && self.around.contains(name)
                            {
                                own = body;
                            }
                            steps.all.push(own.clone());
                        }
                        // An array whose values are those of variables is one itself.
                        Item::Table(name, _, values) if !self.spec.is_table(name) => {
                            steps.all.push(Stmt::Set(Expr::Name(name.clone()), "=".into(), values.clone()));
                        }
                        Item::Table(..) | Item::Function(_) => {}
                        Item::Value(_) if self.spec.arrays == Some((&*read.section, read.piece)) => {}
                        Item::Value(_) => bail!("{}: a value that its words do not use", read.place),
                    }
                }
                Ok(())
            }
            // One that nothing is made of: its words say what it does.
            What::Piece(None) if self.spec.leaves_out(&self.section, node.number) => Ok(()),
            What::Piece(None) => {
                steps.all.push(open(&self.section, &format!("piece {}", node.number)));
                Ok(())
            }
            What::Table(block)
                if let Some((_, count)) =
                    self.spec.choices.iter().find(|(own, _)| *own == (&*self.section, node.number)) =>
            {
                steps.all.push(columns::chosen(block, *count).with_context(|| self.section.clone())?);
                Ok(())
            }
            What::Table(block)
                if let Some((count, name)) = self.readings.chosen(&self.section, node.number) =>
            {
                self.choices.insert(place());
                let own = columns::chosen_across(block, *count, name);
                steps.all.push(own.with_context(|| self.section.clone())?);
                Ok(())
            }
            // It says which process each value means.
            What::Table(_) if self.spec.modes.contains(&(&*self.section, node.number)) => {
                self.choices.insert(place());
                Ok(())
            }
            What::Table(_) if !self.spec.has_name_tables => {
                steps.all.push(open(&self.section, &format!("table {}", node.number)));
                Ok(())
            }
            What::Table(block) => {
                self.choices.insert(place());
                steps.all.extend(chosen(block).with_context(|| self.section.clone())?);
                Ok(())
            }
            What::Words { read, .. } => self.paragraph(node, read, steps),
        }
    }

    fn paragraph(&mut self, node: &Node, read: &Result<Vec<Sentence>>, steps: &mut Steps) -> Result<()> {
        if let Some(reading) = self.by_hand(node) {
            let state = match reading {
                Reading::Remark => State::Remark,
                Reading::Requires => State::Requires,
                // Whoever says a function there says nothing of what the sentence does: it can't be read as well, for its steps would go by unseen.
                Reading::Defines(..) => {
                    let is_read = read.as_ref().is_ok_and(|all| all.iter().any(|own| own.clause.does()));
                    ensure!(
                        !is_read,
                        "{} {}: a function is defined at a sentence that does something",
                        self.section,
                        node.number
                    );
                    State::ByHand
                }
                Reading::Elsewhere => State::Elsewhere,
                Reading::Head => {
                    let before = steps.all.len();
                    self.list(&node.children, steps)?;
                    // What stands under it would be done always, and its condition would go by unseen.
                    let has_case = read.as_ref().is_ok_and(|all| all.iter().any(|own| own.clause.has_case()));
                    ensure!(
                        !has_case || steps.all.len() == before,
                        "{} {}: a head with a condition, and steps under it",
                        self.section,
                        node.number
                    );
                    State::ByHand
                }
                Reading::Means(..) => {
                    let mut inside = Steps::default();
                    self.list(&node.children, &mut inside)?;
                    let mut means = reading.steps(&self.sets)?;
                    let has_items = put_items(&mut means, &inside).with_context(|| self.section.clone())?;
                    let is_all = has_items || inside.all.is_empty();
                    ensure!(is_all, "{} {}: what stands under it is lost", self.section, node.number);
                    // It is one step, whatever else is done before it.
                    if self.spec.counts_together && means.len() > 1 {
                        means = vec![Stmt::Block(vec![Stmt::Block(means)])];
                    }
                    let place = format!("{}/{}", self.section, node.number);
                    means.iter_mut().for_each(|own| own.placed(&place));
                    steps.all.extend(means);
                    State::ByHand
                }
                Reading::Case(..) | Reading::Each(..) | Reading::As(..) => {
                    bail!("{} {}: this cannot be said here", self.section, node.number)
                }
            };
            self.state(node.number, state);
            return Ok(());
        }
        if self.states.contains_key(&(self.section.clone(), node.number)) {
            // An input or an output. The value of an expression is one that is given back.
            steps.all.extend(given_back(node.signs(), self.phrases).map(|own| Stmt::Return(Some(own))));
            return Ok(());
        }
        match read {
            Ok(sentences) => {
                self.state(node.number, State::Read);
                // An `Otherwise` goes into the case before it, and gives no step of its own.
                let (before, last) = (steps.all.len(), steps.all.last().cloned());
                if let Err(why) = self.sentences(sentences, &node.units, &node.children, steps) {
                    self.open(node.number, &format!("{why:#}"), steps);
                }
                let is_same = steps.all.len() == before && steps.all.last() == last.as_ref();
                let does = steps.all.get(before..).unwrap_or_default().iter().any(|own| !is_open(own));
                ensure!(
                    !node.has_case || !does,
                    "{} {}: a mark calls it a head, and it has a condition and steps under it",
                    self.section,
                    node.number
                );
                let from = if steps.all.len() > before { before } else { before.saturating_sub(1) };
                let is_open = || first_open(steps.all.get(from..).unwrap_or_default()).is_some();
                if node.is_head() && (is_same || is_open()) {
                    self.hollow.insert((self.section.clone(), node.number));
                }
                repeat(steps);
            }
            Err(why) => self.open(node.number, &why.to_string(), steps),
        }
        Ok(())
    }

    /// What is not read ends the run where it stands: as a function that nobody has.
    pub fn open(&mut self, number: usize, why: &str, steps: &mut Steps) {
        self.states.insert((self.section.clone(), number), State::Open(why.to_string()));
        steps.all.push(open(&self.section, &number.to_string()));
    }

    /// What the sentences of a paragraph do, one after the other. `units` has the number of each.
    pub fn sentences(
        &mut self,
        all: &[Sentence],
        units: &[usize],
        children: &[Node],
        steps: &mut Steps,
    ) -> Result<()> {
        // What stands behind `If` in one paragraph is done in the same case.
        let mut is_inside = false;
        for (at, own) in all.iter().enumerate() {
            let children = if at + 1 == all.len() { children } else { &[] };
            let is_branch = matches!(own.clause, Clause::If { .. });
            let place = format!("{}/{}", self.section, units[at]);
            if is_inside && !is_branch {
                let mut more = Steps::default();
                self.clause(&own.clause, children, &mut more)?;
                more.all.iter_mut().for_each(|own| own.placed(&place));
                let body = last_branch(&mut steps.all).context("no case")?;
                // What is computed here is what the sentence before speaks of.
                if own.clause.is_head() && !more.all.is_empty() {
                    more.all.append(body);
                    *body = more.all;
                } else {
                    body.append(&mut more.all);
                }
            } else {
                // An `Otherwise` goes into the last step, whose other cases have their places.
                let from = steps.all.len().saturating_sub(1);
                self.clause(&own.clause, children, steps)?;
                steps.all.iter_mut().skip(from).for_each(|own| own.placed(&place));
                is_inside |= is_branch;
            }
        }
        Ok(())
    }

    /// What a clause does; what stands under it is given to the head that it ends with.
    fn clause(&mut self, own: &Clause, children: &[Node], steps: &mut Steps) -> Result<()> {
        match own {
            Clause::Nothing(_) | Clause::Remark(_) => {}
            Clause::Several(all) => {
                for (_, one) in all {
                    self.clause(one, children, steps)?;
                }
            }
            Clause::If { is_other, condition, body, .. } => {
                let is_listed = condition.as_ref().is_some_and(Condition::is_listed);
                // Behind the conditions of a list can stand what is done then.
                let count = match children.first() {
                    Some(Node { what: What::Piece(Some(_)), .. }) => 1,
                    _ => children.iter().position(|own| own.mark().is_none()).unwrap_or(children.len()),
                };
                let (children, more) = if is_listed { children.split_at(count) } else { (children, &[][..]) };
                condition.iter().for_each(|own| asked_of_frame(own, &mut self.of_frame));
                let condition = match condition {
                    Some(own) if is_listed => Some(self.with_list(own, children)?),
                    Some(own) => Some(meaning(own)?),
                    None => None,
                };
                let mut inside = Steps::default();
                let back = std::mem::take(&mut self.back);
                self.clause(body, if is_listed { more } else { children }, &mut inside)?;
                // What is written back is so in the same cases.
                let own = Stmt::Block(std::mem::replace(&mut self.back, back));
                case(&mut self.back, *is_other, condition.clone(), own, true)?;
                case(&mut steps.all, *is_other, condition, Stmt::Block(inside.all), false)?;
            }
            Clause::While { condition, .. } => {
                let condition = meaning(condition)?;
                let mut inside = Steps::default();
                self.list(children, &mut inside)?;
                steps.all.push(Stmt::While(condition, Box::new(Stmt::Block(inside.all))));
            }
            Clause::For { ranges, body, .. } => {
                let mut inside = Steps::default();
                let count = self.around.len();
                self.around.extend(ranges.iter().map(|own| own.name.clone()));
                self.clause(body, children, &mut inside)?;
                self.around.truncate(count);
                steps.all.extend(over(ranges, inside.all));
            }
            Clause::Head { words, ranges, .. } => {
                let mut inside = Steps::default();
                if self.phrases.behind(REQUIRES, 0, |at| words.get(at).map(String::as_str)).is_some() {
                    for child in children {
                        let own = meaning(&words::condition(child.signs(), self.phrases)?)?;
                        let own = own.condition_placed(&format!("{}/{}", self.section, child.last_unit()));
                        inside.all.push(Stmt::Require(own));
                        self.state(child.number, State::Read);
                    }
                } else {
                    let count = self.around.len();
                    self.around.extend(ranges.iter().map(|own| own.name.clone()));
                    self.list(children, &mut inside)?;
                    self.around.truncate(count);
                }
                // Steps that are done for each number already do not begin again with the first one: their sentence only says once more which these are.
                let is_around = |own: &Range| self.around.contains(&own.name);
                let ranges: Vec<Range> = if self.spec.counts_together {
                    ranges.iter().filter(|own| !is_around(own)).cloned().collect()
                } else {
                    ranges.clone()
                };
                // What stands under it can go through the same numbers by itself.
                let ranges: Vec<Range> = ranges
                    .iter()
                    .filter(|own| !self.spec.counts_together || are_used(&inside.all, &own.name))
                    .cloned()
                    .collect();
                let own = if ranges.is_empty() { inside.all } else { over(&ranges, inside.all) };
                steps.all.extend(own);
            }
            Clause::Set { to, how, value, ranges, .. } => {
                let mark = how.first().filter(|own| own.ends_with('=')).map_or("=", |own| own);
                self.claims(to);
                let mut all = Vec::new();
                for (_, place) in &to.names {
                    let value = match value {
                        // Arrays that are zero are so in all of their places.
                        Value::Is(own @ Expr::Number(_))
                            if matches!(place, Expr::Name(_)) && speaks_of(to, &["arrays", "array"]) =>
                        {
                            Expr::Every(Box::new(own.clone()))
                        }
                        Value::Is(own) | Value::Copy(_, own) => own.clone(),
                        Value::Reference(_, own) => {
                            self.back.push(Stmt::Set(own.clone(), "=".into(), place.clone()));
                            own.clone()
                        }
                    };
                    all.push(Stmt::Set(place.clone(), mark.into(), value));
                }
                steps.all.extend(over(&to.ranges, over(ranges, all)));
            }
            Clause::Add { to, value, ranges, .. } => {
                let all = to.names.iter().map(|(_, own)| Stmt::Set(own.clone(), "+=".into(), value.clone()));
                steps.all.extend(over(&to.ranges, over(ranges, all.collect())));
            }
            Clause::Call { calls, ranges, .. } => {
                let all = calls.iter().map(|(_, own)| Stmt::Do(own.clone())).collect();
                steps.all.extend(over(ranges, all));
            }
            Clause::Exchange { a, b, .. } => {
                let other = Expr::Name("exchanged".into());
                let all = [(other.clone(), a.clone()), (a.clone(), b.clone()), (b.clone(), other)];
                steps.all.extend(all.into_iter().map(|(to, from)| Stmt::Set(to, "=".into(), from)));
            }
            Clause::Return { value, .. } => {
                steps.all.extend(self.back.iter().filter(|own| does(own)).cloned());
                steps.all.push(Stmt::Return(value.clone()));
            }
            // Each place by itself: a range can be longer than what a condition has room for.
            Clause::Require {
                condition: Condition::There { places, is_all: true, is: true, .. }, ..
            } => {
                for (place, ranges) in places {
                    let own = Stmt::Require(Expr::There(Box::new(place.clone())));
                    steps.all.extend(over(ranges, vec![own]));
                }
            }
            Clause::Require { condition, .. } => steps.all.push(Stmt::Require(meaning(condition)?)),
            Clause::OneOf { from, to, .. } => steps.all.push(self.one_of(from, to)?),
            // The list that it is in knows the steps.
            Clause::Repeat { from, to, .. } => steps.all.push(Stmt::Do(Expr::Call(
                REPEAT.into(),
                vec![Expr::Number(from.to_string()), Expr::Number(to.to_string())],
            ))),
            Clause::Mark { places, is, .. } => {
                for (place, ranges) in places.iter().filter(|_| !is) {
                    steps.all.extend(over(ranges, vec![Stmt::Forget(place.clone())]));
                }
            }
            Clause::Start(own) => {
                // A syntax table starts no process: who decodes does it.
                let is_process = self.signatures.contains_key(&self.section);
                ensure!(is_process, "a process is started where the text says what elements mean");
                let step = self.start(own)?;
                steps.all.extend(over(&own.ranges, vec![step]));
            }
            Clause::Invoke(own) => {
                let step = self.invoke(own)?;
                steps.all.extend(over(&own.ranges, vec![step]));
            }
        }
        Ok(())
    }

    /// What a sentence calls a variable is one of the process, whatever has the same name.
    fn claims(&mut self, to: &Subject) {
        if speaks_of(to, &["variable", "variables", "array", "arrays"]) {
            to.names.iter().for_each(|(_, own)| self.claim(own));
        }
    }

    fn claim(&mut self, own: &Expr) {
        if let Some(name) = own.base().filter(|name| name.starts_with(|c: char| c.is_ascii_lowercase())) {
            self.own.insert(name.to_string());
        }
    }

    /// A condition whose last part is a list, with the list: what stands before that holds together with it.
    fn with_list(&mut self, own: &Condition, children: &[Node]) -> Result<Expr> {
        Ok(match own {
            Condition::All(_) => self.listed(children, "&&")?,
            Condition::Any(_) => self.listed(children, "||")?,
            Condition::Several(all) => {
                let (last, before) = all.split_last().context("no condition")?;
                ensure!(last.0.last().is_some_and(|word| word == "and"), "a list behind `or`");
                let is_or =
                    |(words, _): &(Vec<String>, Condition)| words.last().is_some_and(|word| word == "or");
                ensure!(!before.iter().any(is_or), "`or` before a list");
                let before = meaning(&Condition::Several(before.to_vec()))?;
                between("&&", before, Expr::Paren(Box::new(self.with_list(&last.1, children)?)))
            }
            _ => bail!("a condition without a list"),
        })
    }

    /// All of the conditions in a list, or any of them.
    fn listed(&mut self, children: &[Node], mark: &str) -> Result<Expr> {
        let mut all: Option<Expr> = None;
        for child in children {
            // A formula.
            if let What::Piece(Some(read)) = &child.what {
                let [Item::Value(own)] = &read.items[..] else { bail!("{}: no condition", read.place) };
                self.pieces.insert((self.section.clone(), child.number));
                ensure!(all.is_none(), "{}: a formula in a list of conditions", read.place);
                all = Some(own.clone().condition_placed(&format!("{}/{}", self.section, child.number)));
                continue;
            }
            let own = words::condition(&self.readings.reworded(child.signs()), self.phrases)?;
            let is_several = matches!(own, Condition::Several(_));
            // A condition can have a list of its own under it, and nothing under it is lost.
            let own = if own.is_listed() {
                self.with_list(&own, &child.children)?
            } else {
                let is_all = child.children.is_empty();
                ensure!(is_all, "{} {}: what stands under it is lost", self.section, child.number);
                meaning(&own)?
            };
            // `a and b, or`: each item is one condition.
            let own = if is_several && mark == "||" { Expr::Paren(Box::new(own)) } else { own };
            let own = own.condition_placed(&format!("{}/{}", self.section, child.last_unit()));
            self.state(child.number, State::Read);
            all = Some(match all {
                Some(all) => between(mark, all, own),
                None => own,
            });
        }
        all.context("no conditions")
    }

    fn invoke(&mut self, own: &Invoke) -> Result<Stmt> {
        let process = self.signatures.get(&own.section);
        let process = process.or_else(|| self.signatures.get(&format!("{}.1", own.section)));
        let process = process.with_context(|| format!("section {} is no process", own.section))?.clone();
        // Where what goes in and comes out is said in other words than names, it is by these.
        if self.readings.takes(&own.section).is_some() {
            let input = |one: &Input| (one.name.as_ref().map(|(name, _)| name.clone()), one.value.clone());
            return self.start(&Start {
                words: vec![],
                section: own.section.clone(),
                inputs: own.inputs.iter().map(input).collect(),
                outputs: own.outputs.iter().flat_map(|own| own.to.iter().map(|(_, to)| to.clone())).collect(),
                ranges: vec![],
                written: vec![],
            });
        }
        let inputs = self.inputs(&own.inputs, &process)?;
        let outputs = own.outputs.iter().flat_map(|own| {
            own.to.iter().map(|(_, to)| Output {
                name: Some(own.name.clone().unwrap_or(NUMBERED.into())),
                to: to.clone(),
                merged: own.how.iter().any(|word| word == "merged"),
            })
        });
        for (_, to) in own.outputs.iter().flat_map(|own| &own.to) {
            if matches!(to, Expr::Name(_)) {
                self.claim(to);
            }
        }
        Ok(Stmt::Invoke(process.name, inputs, outputs.collect()))
    }

    /// The process whose title has the name of a value, for each value of an element: a table says which name has which value.
    fn one_of(&mut self, from: &str, to: &str) -> Result<Stmt> {
        let (above, first) = from.rsplit_once('.').context("a section below another one")?;
        let last = to.strip_prefix(above).and_then(|own| own.strip_prefix('.')).context("another section")?;
        let (first, last): (usize, usize) = (first.parse()?, last.parse()?);
        let mut chain: Option<Stmt> = None;
        for number in (first..=last).rev() {
            let section = format!("{above}.{number}");
            let title = self.titles.get(&section).with_context(|| format!("no section {section}"))?;
            let is_it = |own: &&(String, Expr, Expr)| title.split_whitespace().any(|word| word == own.0);
            let known = self.modes.iter().find(is_it);
            let (_, element, value) = known.with_context(|| format!("no table has a value for {section}"))?;
            let test = between("==", element.clone(), value.clone());
            let step = self.start(&Start {
                words: vec![],
                section,
                inputs: vec![],
                outputs: vec![],
                ranges: vec![],
                written: vec![],
            })?;
            chain = Some(Stmt::If(test, Box::new(step), chain.map(Box::new)));
        }
        chain.context("no process")
    }

    /// The same by the names that the process has: an input that has none here is given by its place, and one that is not said at all has the same name here.
    fn start(&mut self, own: &Start) -> Result<Stmt> {
        let process = self.signatures.get(&own.section);
        let process = process.with_context(|| format!("section {} is no process", own.section))?.clone();
        let is_named = |one: &(Option<String>, Expr), name: &String| match one {
            (Some(own), _) => own == name,
            (None, Expr::Name(own)) => own == name,
            _ => false,
        };
        let mut left: Vec<&(Option<String>, Expr)> = own.inputs.iter().collect();
        let mut inputs: Vec<Option<Expr>> = Vec::new();
        for name in &process.inputs {
            let at = left.iter().position(|one| is_named(one, name));
            let mut own = at.map(|at| left.remove(at).1.clone());
            // `a[ 0 ]` and `a[ 1 ]`, where the process takes `a`: that is the array.
            let array = Expr::Name(name.clone());
            let is_place = |one: &&(Option<String>, Expr)| matches!(one, (None, Expr::At(own, at)) if **own == array && matches!(**at, Expr::Number(_)));
            if own.is_none() && left.iter().any(is_place) {
                left.retain(|one| !is_place(one));
                own = Some(array.clone());
            }
            inputs.push(own);
        }
        if let Some((name, _)) = left.iter().find(|(name, _)| name.is_some()) {
            bail!("{} has no input {name:?}", process.name);
        }
        // What is there for all needs no place of its own.
        let everywhere = self.readings.everywhere();
        let is_for_all =
            |own: &Expr| own.base().is_some_and(|name| scopes::is_shared(name) || everywhere.contains(name));
        if left.len() > inputs.iter().filter(|own| own.is_none()).count() {
            left.retain(|(_, own)| !is_for_all(own));
        }
        // With fewer than it takes, and without their names, nobody knows which ones these are.
        let missing = inputs.iter().filter(|own| own.is_none()).count();
        ensure!(
            left.is_empty() || left.len() >= missing,
            "{} takes {missing} more inputs, and {} are given without a name",
            process.name,
            left.len()
        );
        let mut left = left.into_iter();
        let mut all = Vec::new();
        for (one, name) in inputs.into_iter().zip(&process.inputs) {
            all.push(match one.or_else(|| left.next().map(|(_, own)| own.clone())) {
                Some(own) => own,
                None => {
                    let note = format!("{}: {} is given {name} by its name", self.section, process.name);
                    self.notes.push(note);
                    Expr::Name(name.clone())
                }
            });
        }
        ensure!(
            left.next().is_none(),
            "{} has {} inputs, and more are given",
            process.name,
            process.inputs.len()
        );

        let is_there = |to: &Expr| process.outputs.iter().any(|own| Some(&**own) == to.base());
        let by_names = !own.outputs.is_empty() && own.outputs.iter().all(is_there);
        // The first and the second place of an array, each by itself: that is the array.
        let mut taken: Vec<Expr> = own.outputs.clone();
        let is_number = |own: &Expr| matches!(own, Expr::At(_, index) if matches!(&**index, Expr::Number(_)));
        if by_names && taken.len() > 1 && taken.iter().all(is_number) {
            taken = taken.iter().filter_map(|own| Some(Expr::Name(own.base()?.to_string()))).collect();
            let mut seen = std::collections::BTreeSet::new();
            taken.retain(|own| own.base().is_some_and(|name| seen.insert(name.to_string())));
        }
        if taken.len() > process.outputs.len() {
            taken.retain(|own| !is_for_all(own));
        }
        let is_too_many = taken.len() > process.outputs.len();
        ensure!(!is_too_many, "{} has {} outputs, and more are taken", process.name, process.outputs.len());
        // Where nothing is said of them they are what they are called.
        if taken.is_empty() {
            taken = process.outputs.iter().map(|own| Expr::Name(own.clone())).collect();
        }
        let outputs = taken.iter().zip(&process.outputs).map(|(to, name)| Output {
            name: Some(if by_names { to.base().unwrap_or(name).to_string() } else { name.clone() }),
            to: to.clone(),
            merged: false,
        });
        let outputs: Vec<Output> = outputs.collect();
        taken.iter().filter(|to| matches!(to, Expr::Name(_))).for_each(|to| self.claim(to));
        let start = Stmt::Invoke(process.name, all, outputs);
        let Some((.., ranges)) = own.written.first() else { return Ok(start) };
        ensure!(own.written.iter().all(|one| one.2 == *ranges), "arrays with other ranges");
        own.written.iter().for_each(|(place, ..)| self.claim(place));
        let set = |(place, value, _): &(Expr, Expr, _)| Stmt::Set(place.clone(), "=".into(), value.clone());
        let mut all = over(ranges, own.written.iter().map(set).collect());
        all.push(start);
        Ok(Stmt::Block(all))
    }

    /// What a process is given, in its own order.
    fn inputs(&mut self, own: &[Input], process: &Signature) -> Result<Vec<Expr>> {
        // Those that are all called as the process calls them can stand in another order.
        let bare = |one: &Input| match (&one.name, &one.value) {
            (Some((name, _)), _) | (None, Expr::Name(name)) => Some(name.clone()),
            _ => None,
        };
        let given: Vec<Option<String>> = own.iter().map(bare).collect();
        let is_in_order = given.iter().zip(&process.inputs).all(|(own, name)| own.as_ref() == Some(name));
        let is_named = given.iter().all(|own| own.as_ref().is_some_and(|own| process.inputs.contains(own)));
        if own.len() == process.inputs.len() && (is_in_order || !is_named) {
            for ((one, name), own) in own.iter().zip(&process.inputs).zip(&given) {
                let is_elsewhere =
                    own.as_ref().is_some_and(|own| own != name && process.inputs.contains(own));
                let is_right = one.name.is_none() && !is_elsewhere || own.as_ref() == Some(name);
                ensure!(is_right, "input {own:?} of {} is called {name}", process.name);
            }
            return Ok(own.iter().map(|one| one.value.clone()).collect());
        }
        let mut inputs = Vec::new();
        for name in &process.inputs {
            let is_it = |one: &&Input| match &one.name {
                Some((own, _)) => own == name,
                None => one.value == Expr::Name(name.clone()),
            };
            inputs.push(match own.iter().find(is_it) {
                Some(one) => one.value.clone(),
                None => {
                    self.notes
                        .push(format!("{}: {} is given {name} by its name", self.section, process.name));
                    Expr::Name(name.clone())
                }
            });
        }
        Ok(inputs)
    }
}

fn speaks_of(own: &Subject, words: &[&str]) -> bool {
    own.names.iter().any(|(before, _)| before.iter().any(|word| words.contains(&&**word)))
}

/// Add a case, or what is done otherwise behind the last one. Where nothing is before it, `can_begin` lets it be a case of its own.
fn case(
    all: &mut Vec<Stmt>,
    is_other: bool,
    condition: Option<Expr>,
    body: Stmt,
    can_begin: bool,
) -> Result<()> {
    if !is_other {
        all.push(Stmt::If(condition.context("no condition")?, Box::new(body), None));
        return Ok(());
    }
    let is_left = has_ended(all);
    let is_always = condition.is_none();
    let own = match condition {
        Some(condition) => Stmt::If(condition, Box::new(body), None),
        None => body,
    };
    match last_else(all) {
        Some(last) => *last = Some(Box::new(own)),
        None if is_left => all.push(own),
        // Another case can stand behind this one.
        None if can_begin && is_always => all.push(Stmt::If(Expr::Number("1".into()), Box::new(own), None)),
        None => {
            ensure!(can_begin, "`Otherwise` without a case before it");
            all.push(own);
        }
    }
    Ok(())
}

/// Whether the process has ended in a case that is before: then `Otherwise` is for all that is left.
fn has_ended(all: &[Stmt]) -> bool {
    all.iter().rev().any(|own| {
        let Stmt::If(_, yes, None) = own else { return false };
        matches!(&**yes, Stmt::Block(all) if matches!(all.last(), Some(Stmt::Return(_))))
    })
}

/// Where the next `Otherwise` of the last case goes.
fn last_else(all: &mut [Stmt]) -> Option<&mut Option<Box<Stmt>>> {
    fn of(own: &mut Stmt) -> Option<&mut Option<Box<Stmt>>> {
        let Stmt::If(_, _, no) = own else { return None };
        if no.is_none() { Some(no) } else { of(no.as_mut()?) }
    }
    of(all.last_mut()?)
}

/// What is done in the last case.
fn last_branch(all: &mut [Stmt]) -> Option<&mut Vec<Stmt>> {
    fn of(own: &mut Stmt) -> Option<&mut Vec<Stmt>> {
        match own {
            Stmt::If(_, yes, no) => match no {
                Some(next) => of(next),
                None => of(yes),
            },
            Stmt::Block(all) => Some(all),
            _ => None,
        }
    }
    of(all.last_mut()?)
}

/// Whether a statement does something: a case with nothing in it does not.
pub fn does(own: &Stmt) -> bool {
    match own {
        Stmt::Block(all) => all.iter().any(does),
        Stmt::If(_, yes, no) => does(yes) || no.as_ref().is_some_and(|no| does(no)),
        _ => true,
    }
}

/// Whether a statement looks at a variable, or one in it does.
fn uses(own: &Stmt, name: &str) -> bool {
    let mut has = false;
    own.walk(&mut |step| {
        for one in step.expressions() {
            one.walk(&mut |one| has |= matches!(one, Expr::Name(own) if own == name));
        }
    });
    has
}

/// Put an array that the text writes down behind its first use, `where t is specified as:`, before that.
pub fn first_told(all: &mut Vec<Stmt>) {
    for at in 0..all.len() {
        let is_list = |own: &Expr| match own {
            Expr::Of(_, own) => matches!(**own, Expr::List(..)),
            own => matches!(own, Expr::List(..)),
        };
        if let Stmt::Set(Expr::Name(name), _, value) = &all[at]
            && is_list(value)
            && let Some(first) = all[..at].iter().position(|own| uses(own, name))
        {
            let own = all.remove(at);
            all.insert(first, own);
        }
    }
}

/// Put statements in the place of each call of a function. Gives how many there were.
fn put(one: &mut Stmt, name: &str, own: &dyn Fn(&[Expr]) -> Option<Vec<Stmt>>) -> usize {
    match one {
        Stmt::Do(Expr::Call(called, inputs)) if called == name => match own(inputs) {
            Some(own) => {
                *one = Stmt::Block(own);
                1
            }
            None => 0,
        },
        Stmt::Block(all) => all.iter_mut().map(|one| put(one, name, own)).sum(),
        Stmt::If(_, yes, no) => {
            put(yes, name, own) + no.iter_mut().map(|one| put(one, name, own)).sum::<usize>()
        }
        Stmt::While(_, body) | Stmt::DoWhile(body, _) | Stmt::For(_, _, _, body) => put(body, name, own),
        _ => 0,
    }
}

/// `items( )` is all that stands under a sentence, and `items( 2, 5 )` the items of its list with these numbers. Then each item has to be somewhere, and once.
fn put_items(all: &mut [Stmt], own: &Steps) -> Result<bool> {
    let start = |number: usize| {
        let mark = format!("{number}.");
        own.items.iter().find(|(own, _)| *own == mark).map(|(_, at)| *at)
    };
    let taken = std::cell::RefCell::new(Vec::new());
    let of = |inputs: &[Expr]| {
        let numbers: Option<Vec<usize>> = inputs
            .iter()
            .map(|own| if let Expr::Number(own) = own { own.parse().ok() } else { None })
            .collect();
        let (from, to) = match numbers?[..] {
            [] => (0, own.all.len()),
            [from, to] => (start(from)?, start(to + 1).unwrap_or(own.all.len())),
            _ => return None,
        };
        taken.borrow_mut().extend(from..to);
        Some(own.all.get(from..to)?.to_vec())
    };
    let count = all.iter_mut().map(|one| put(one, ITEMS, &of)).sum::<usize>();
    let mut taken = taken.into_inner();
    taken.sort_unstable();
    ensure!(
        count == 0 || taken == (0..own.all.len()).collect::<Vec<_>>(),
        "items that are nowhere, or twice"
    );
    Ok(count > 0)
}

/// Do steps of a list again where its last one says so.
fn repeat(steps: &mut Steps) {
    let Some(mut last) = steps.all.pop() else { return };
    let start = |own: &Expr, more: usize| {
        let Expr::Number(number) = own else { return None };
        let mark = format!("{}.", number.parse::<usize>().ok()? + more);
        steps.items.iter().find(|(own, _)| *own == mark).map(|(_, at)| *at)
    };
    let of = |inputs: &[Expr]| {
        let [from, to] = inputs else { return None };
        Some(steps.all.get(start(from, 0)?..start(to, 1)?)?.to_vec())
    };
    put(&mut last, REPEAT, &of);
    steps.all.push(last);
}

/// Give the outputs that are meant by their places their names. One that is given to several places is given to each.
pub fn name_outputs(own: &mut Stmt, outputs: &dyn Fn(&str) -> Vec<String>) {
    match own {
        Stmt::Invoke(process, _, to) => {
            let known = outputs(Stmt::invoked(process).0);
            for (at, one) in to.iter_mut().enumerate() {
                if one.name.as_deref() == Some(NUMBERED) {
                    one.name = known.get(if known.len() == 1 { 0 } else { at }).cloned();
                }
            }
        }
        Stmt::Block(all) => all.iter_mut().for_each(|one| name_outputs(one, outputs)),
        Stmt::If(_, yes, no) => {
            name_outputs(yes, outputs);
            no.iter_mut().for_each(|one| name_outputs(one, outputs));
        }
        Stmt::While(_, body) | Stmt::DoWhile(body, _) | Stmt::For(_, _, _, body) => {
            name_outputs(body, outputs)
        }
        _ => {}
    }
}
