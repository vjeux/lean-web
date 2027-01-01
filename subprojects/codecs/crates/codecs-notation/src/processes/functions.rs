//! The functions that words define, and the calls that start a process.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, ensure};

use crate::markdown::Section;
use crate::parse;
use crate::processes::meaning::between;
use crate::processes::steps::Steps;
use crate::processes::tree::{Node, What};
use crate::processes::{Reader, State};
use crate::scopes::{self, Routine};
use crate::tree::{Expr, Function, Item, Stmt};
use crate::words::{self, Body, cursor};

/// The functions that an item calls.
pub fn calls_of(item: &Item, called: &mut BTreeSet<String>) {
    let mut look = |step: &Stmt| {
        for own in step.expressions() {
            own.walk(&mut |one| {
                if let Expr::Call(name, _) = one {
                    called.insert(name.clone());
                }
            });
        }
    };
    match item {
        Item::Function(own) => own.body.iter().for_each(|step| step.walk(&mut look)),
        Item::Step(step) => step.walk(&mut look),
        Item::Table(..) | Item::Value(_) => {}
    }
}

impl Reader<'_> {
    /// The calls that start a process: what the text says beside a function that nothing defines. `This process` is that of its section.
    pub fn starts(
        &mut self,
        trees: &[(&Section, Vec<Node>)],
        missing: &BTreeSet<String>,
    ) -> Result<BTreeMap<String, String>> {
        let mut calls: BTreeMap<String, String> = BTreeMap::new();
        if !self.spec.calls_start_processes {
            return Ok(calls);
        }
        for (section, nodes) in trees {
            let mut found = Vec::new();
            Node::walk(nodes, &mut |node| {
                let signs = node.signs();
                let word = |at: usize| signs.get(at).map(|sign| &*sign.text);
                let Some(at) = signs.iter().position(|own| missing.contains(&own.text)) else { return };
                let is_own = cursor::behind(0, "This process is triggered|invoked when?", word).is_some();
                let linked = signs.iter().filter_map(|own| {
                    let own = cursor::section(&own.text)?;
                    [own.clone(), format!("{own}.1")]
                        .into_iter()
                        .find(|own| self.signatures.contains_key(own))
                });
                let linked: Vec<String> = linked.collect();
                let process = match &linked[..] {
                    _ if is_own => section.number.clone(),
                    [one] if signs.iter().any(|own| own.text == "invokes" || own.text == "invoked") => {
                        one.clone()
                    }
                    _ => return,
                };
                // `init( n )` names its input when nothing else does.
                let is_open = word(at + 1) == Some("(");
                let inside = signs[at + 1..].iter().take_while(|own| is_open && own.text != ")");
                let inputs: Vec<String> =
                    inside.map(|own| own.text.clone()).filter(|own| parse::is_name(own)).collect();
                found.push((node.number, signs[at].text.clone(), process, inputs));
            });
            self.section.clone_from(&section.number);
            for (number, name, process, inputs) in found {
                let Some(own) = self.signatures.get_mut(&process) else { continue };
                if own.inputs.is_empty() {
                    own.inputs = inputs;
                }
                let process = own.name.clone();
                if let Some(other) = calls.insert(name.clone(), process.clone()) {
                    ensure!(other == process, "{name} starts {other} and {process}");
                }
                self.state(number, State::Read);
            }
        }
        Ok(calls)
    }

    /// The functions that paragraphs define, where the pseudo-code does not.
    pub fn definitions(
        &mut self,
        section: &Section,
        nodes: &[Node],
        defined: &BTreeSet<String>,
    ) -> Result<Vec<Routine>> {
        let mut all: Vec<Routine> = Vec::new();
        for node in nodes.iter().filter(|node| matches!(node.what, What::Words { .. })) {
            let key = (section.number.clone(), node.number);
            if self.states.contains_key(&key) || self.by_hand(node).is_some() {
                continue;
            }
            let Some(own) = words::definition(&self.readings.reworded(node.signs())) else { continue };
            self.state(node.number, State::Read);
            if defined.contains(&own.name) {
                // Its code stands below.
                continue;
            }
            let mut steps = Steps::default();
            self.back.clear();
            match own.body {
                Body::Value(value) => steps.all.push(Stmt::Return(Some(value))),
                Body::Items => self.list(&node.children, &mut steps)?,
                Body::Variable(name) => {
                    self.list(&node.children, &mut steps)?;
                    steps.all.push(Stmt::Return(Some(Expr::Name(name))));
                }
                Body::Sentences(from) => {
                    let read = words::sentences(&node.signs()[from..], self.phrases).and_then(|own| {
                        let units = vec![node.number; own.len()];
                        self.sentences(&own, &units, &node.children, &mut steps)
                    });
                    if let Err(why) = read {
                        self.open(node.number, &format!("{why:#}"), &mut steps);
                    }
                }
            }
            let place = format!("{}/{}", section.number, node.number);
            steps.all.iter_mut().for_each(|own| own.placed(&place));
            let (mut parameters, mut body) = (own.parameters, steps.all);
            // One with a number in the place of a parameter is a case of a function.
            for (at, name) in parameters.iter_mut().enumerate().filter(|(_, name)| !parse::is_name(name)) {
                let number = std::mem::replace(name, format!("case{at}"));
                let test = between("==", Expr::Name(name.clone()), Expr::Number(number));
                body = vec![Stmt::If(test, Box::new(Stmt::Block(body)), None)];
            }
            match all.iter_mut().find(|other| other.function.name == own.name) {
                Some(other) => {
                    let is_same = parameters == other.function.parameters;
                    ensure!(
                        is_same,
                        "{} has other parameters in {} {}",
                        own.name,
                        section.number,
                        node.number
                    );
                    other.function.body.extend(body);
                }
                None => all.push(Routine {
                    section: section.number.clone(),
                    first: 0,
                    function: Function { name: own.name, parameters, body },
                    outputs: vec![],
                    own: BTreeSet::new(),
                    kind: scopes::Kind::Code,
                }),
            }
        }
        Ok(all)
    }
}
