//! How each syntax element of VP9 is read as a symbol: one section says which tree it has, one which probability each node of the tree has, one how a tree is gone
//! through, and one what is counted. Here they are put together: a function for each element.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};

use crate::constants;
use crate::markdown::{Kind, Section};
use crate::parse;
use crate::processes::meaning::{between, set};
use crate::processes::steps::Steps;
use crate::processes::tree::Node;
use crate::processes::{Reader, State};
use crate::scopes::{self, Routine};
use crate::signs::{Form, Piece, Sign};
use crate::spec::Trees;
use crate::tree::{Expr, Function, Item, Stmt};

/// The names that the steps have here.
const TREE: &str = "tree";
const PROBABILITY: &str = "probability";
/// The value itself, as the table of counts calls it.
const VALUE: &str = "syntax";
const NODE: &str = "node";
const PLACE: &str = "n";

fn name(own: &str) -> Expr {
    Expr::Name(own.into())
}

fn number(own: u32) -> Expr {
    Expr::Number(own.to_string())
}

/// The elements that a paragraph is about, `a and b:`, and what it says behind that.
fn heads(signs: &[Sign]) -> Option<(Vec<String>, &[Sign])> {
    let end = signs.iter().position(|own| own.text == ":")?;
    let is_list = signs[..end]
        .iter()
        .enumerate()
        .all(|(at, own)| if at % 2 == 0 { parse::is_name(&own.text) } else { own.text == "and" });
    is_list.then(|| (signs[..end].iter().step_by(2).map(|own| own.text.clone()).collect(), &signs[end + 1..]))
}

/// Whether something in a statement looks at a variable.
fn uses(own: &Stmt, what: &str) -> bool {
    let mut has = false;
    own.walk(&mut |step| {
        for one in step.expressions() {
            one.walk(&mut |one| has |= matches!(one, Expr::Name(own) if own == what));
        }
    });
    has
}

/// The variables that some steps give a value.
fn written(all: &[Stmt]) -> BTreeSet<String> {
    let mut own = BTreeSet::new();
    all.iter().for_each(|step| {
        step.walk(&mut |one| {
            if let Stmt::Set(to, ..) = one {
                own.extend(to.base().map(str::to_string));
            }
        });
    });
    own
}

/// Each place where a variable is given a value with other steps there.
fn instead(own: &Stmt, what: &str, by: &dyn Fn(&Expr) -> Stmt) -> Stmt {
    let inside = |one: &Stmt| Box::new(instead(one, what, by));
    match own {
        Stmt::Set(Expr::Name(own), _, value) if own == what => by(value),
        Stmt::If(condition, yes, no) => {
            Stmt::If(condition.clone(), inside(yes), no.as_ref().map(|no| inside(no)))
        }
        Stmt::Block(all) => Stmt::Block(all.iter().map(|one| instead(one, what, by)).collect()),
        other => other.clone(),
    }
}

impl Reader<'_> {
    /// The paragraphs of a section by the elements that they are about: those behind one belong to it, up to the next.
    fn by_elements<'n, 's>(&mut self, nodes: &'n [Node<'s>]) -> Vec<(Vec<String>, Vec<&'n Node<'s>>)> {
        let mut all: Vec<(Vec<String>, Vec<&Node>)> = Vec::new();
        for node in nodes {
            if let Some((names, _)) = heads(node.signs()) {
                all.push((names, vec![]));
            }
            match all.last_mut() {
                Some((_, own)) => own.push(node),
                None => {
                    Node::walk(std::slice::from_ref(node), &mut |own| self.state(own.number, State::ByHand))
                }
            }
        }
        all
    }

    /// The function that reads each element.
    pub fn trees(
        &mut self,
        own: &Trees,
        sections: &[Section],
        nodes: &BTreeMap<&str, &[Node]>,
    ) -> Result<Vec<Routine>> {
        let of = |section: &'static str| {
            nodes.get(section).copied().with_context(|| format!("no section {section}"))
        };
        let mut chosen: BTreeMap<String, Vec<Stmt>> = BTreeMap::new();
        let mut order = Vec::new();
        self.section = own.selection.into();
        for (names, nodes) in self.by_elements(of(own.selection)?) {
            let steps = self.told(&nodes)?;
            for name in names {
                order.push(name.clone());
                ensure!(chosen.insert(name.clone(), steps.clone()).is_none(), "{name} has two trees");
            }
        }
        let mut probabilities: BTreeMap<String, Vec<Stmt>> = BTreeMap::new();
        self.section = own.probabilities.into();
        for (names, nodes) in self.by_elements(of(own.probabilities)?) {
            let mut steps = self.told(&nodes)?;
            // One that has the variables of another: what that computes comes first.
            let signs = nodes[0].signs();
            let known = |sign: &Sign| probabilities.get(&sign.text).filter(|_| !names.contains(&sign.text));
            let other =
                signs.windows(2).filter(|both| both[0].text == "element").find_map(|both| known(&both[1]));
            if let Some(other) = other {
                let is_context =
                    |step: &&Stmt| !matches!(step, Stmt::Set(Expr::Name(own), ..) if own == PROBABILITY);
                steps.splice(0..0, other.iter().filter(is_context).cloned());
            }
            for name in names {
                ensure!(
                    probabilities.insert(name.clone(), steps.clone()).is_none(),
                    "{name} has two probabilities"
                );
            }
        }
        // What these say is what is made here, by hand: nothing reads their words.
        for section in [own.parsing, own.decoding, own.counting] {
            self.section = section.into();
            Node::walk(of(section)?, &mut |node| {
                if node.is_words() {
                    self.states.insert((section.into(), node.number), State::ByHand);
                }
            });
        }
        self.pieces.insert((own.decoding.into(), 1));
        let counts = self.counts(own.counting, sections)?;
        ensure!(counts.keys().all(|name| chosen.contains_key(name)), "something is counted that has no tree");
        let mut all = Vec::new();
        for element in order {
            let probability =
                probabilities.get(&element).with_context(|| format!("{element} has no probability"))?;
            let count =
                counts.get(&element).with_context(|| format!("nothing says whether {element} is counted"))?;
            all.push(self.symbol_of(own.decoding, &element, &chosen[&element], probability, count.as_ref()));
        }
        Ok(all)
    }

    /// What the paragraphs about an element say, as steps: the first one is its head.
    fn told(&mut self, nodes: &[&Node]) -> Result<Vec<Stmt>> {
        let mut steps = Steps::default();
        for (at, node) in nodes.iter().enumerate() {
            if at > 0 || self.by_hand(node).is_some() {
                self.node(node, &mut steps)?;
                continue;
            }
            let signs = heads(node.signs()).context("a head")?.1;
            let read = crate::words::sentences(signs, self.phrases).and_then(|own| {
                let units = vec![node.number; own.len()];
                self.sentences(&own, &units, &node.children, &mut steps)
            });
            match read {
                Ok(()) => self.state(node.number, State::Read),
                Err(why) => self.open(node.number, &format!("{why:#}"), &mut steps),
            }
        }
        // What is computed below is computed first, and what depends on that behind it.
        let is_last = |step: &Stmt| written(std::slice::from_ref(step)).contains(PROBABILITY);
        let (last, mut all): (Vec<Stmt>, Vec<Stmt>) = steps.all.into_iter().partition(is_last);
        crate::processes::steps::first_told(&mut all);
        // A piece that says what another one before it looks at and does not say itself: `where … is computed as follows`, behind its use.
        for at in 1..all.len() {
            let own = written(&all[at..=at]);
            let needs = |step: &Stmt| {
                let there = written(std::slice::from_ref(step));
                own.iter().any(|name| !there.contains(name) && uses(step, name))
            };
            if let Some(first) = all[..at].iter().position(needs) {
                let step = all.remove(at);
                all.insert(first, step);
            }
        }
        all.extend(last);
        Ok(all)
    }

    /// What is counted for each element: nothing where the table says so.
    fn counts(&mut self, section: &str, sections: &[Section]) -> Result<BTreeMap<String, Option<Expr>>> {
        let own = sections.iter().find(|own| own.number == section).context("no such section")?;
        let table = own.blocks.iter().find(|block| block.kind == Kind::Table).context("no table")?;
        self.choices.insert((section.into(), 1));
        let mut all = BTreeMap::new();
        for row in constants::rows(table).iter().skip(1) {
            let [element, what, ..] = &row[..] else { continue };
            // One name begins with a capital letter by mistake: docs/spec-issues/vp9-slips.md.
            let element = element.to_lowercase();
            let what = if what == "NA" {
                None
            } else {
                Some(parse::expression(&Piece::cut(what, Form::Code, table.line)?.signs)?)
            };
            ensure!(all.insert(element.clone(), what).is_none(), "{element} is counted twice");
        }
        Ok(all)
    }

    /// Go through the tree with the probability of each node, and count.
    fn symbol_of(
        &self,
        section: &str,
        element: &str,
        chosen: &[Stmt],
        probability: &[Stmt],
        count: Option<&Expr>,
    ) -> Routine {
        let is_for_all = |step: &&Stmt| {
            !uses(step, NODE)
                && !uses(step, "node2")
                && !written(std::slice::from_ref(step)).contains(PROBABILITY)
        };
        let mut body: Vec<Stmt> = probability.iter().filter(is_for_all).cloned().collect();
        let of_node: Vec<Stmt> = probability.iter().filter(|step| !is_for_all(step)).cloned().collect();
        let through = |tree: &Expr| {
            let read = |own: &Expr| {
                let next = between("+", name(PLACE), Expr::Call("read_bool".into(), vec![own.clone()]));
                set(PLACE, Expr::At(Box::new(tree.clone()), Box::new(next)))
            };
            let mut inside = vec![set(NODE, between(">>", name(PLACE), number(1)))];
            inside.extend(of_node.iter().map(|step| instead(step, PROBABILITY, &read)));
            Stmt::Block(vec![
                set(PLACE, number(0)),
                Stmt::DoWhile(Box::new(Stmt::Block(inside)), between(">", name(PLACE), number(0))),
                set(VALUE, Expr::Before("-".into(), Box::new(name(PLACE)))),
            ])
        };
        let value = |own: &Expr| set(VALUE, own.clone());
        body.extend(chosen.iter().map(|step| instead(&instead(step, TREE, &through), "value", &value)));
        body.extend(count.map(|own| Stmt::Set(own.clone(), "+=".into(), number(1))));
        body.push(Stmt::Return(Some(name(VALUE))));
        Routine {
            section: section.into(),
            first: 0,
            function: Function { name: scopes::symbol(element), parameters: vec![], body },
            outputs: vec![],
            own: BTreeSet::new(),
            kind: scopes::Kind::Symbol,
        }
    }
}

/// Descriptors by what they do: the text says of each that it is what a function gives back.
pub fn described(item: &mut Item, descriptors: &[(&str, &str)]) {
    fn of(own: &mut Stmt, all: &[(&str, &str)]) {
        match own {
            Stmt::Read(_, Some(how)) => {
                let known =
                    |name: &str| all.iter().find(|(own, _)| *own == name).map(|(_, by)| by.to_string());
                match how {
                    Expr::Name(own) => {
                        if let Some(by) = known(own) {
                            *how = Expr::Call(by, vec![]);
                        }
                    }
                    Expr::Call(own, _) => {
                        if let Some(by) = known(own) {
                            *own = by;
                        }
                    }
                    _ => {}
                }
            }
            Stmt::Block(inside) => inside.iter_mut().for_each(|one| of(one, all)),
            Stmt::If(_, yes, no) => {
                of(yes, all);
                no.iter_mut().for_each(|one| of(one, all));
            }
            Stmt::While(_, body) | Stmt::DoWhile(body, _) | Stmt::For(_, _, _, body) => of(body, all),
            _ => {}
        }
    }
    match item {
        Item::Function(own) => own.body.iter_mut().for_each(|step| of(step, descriptors)),
        Item::Step(step) => of(step, descriptors),
        Item::Table(..) | Item::Value(_) => {}
    }
}
