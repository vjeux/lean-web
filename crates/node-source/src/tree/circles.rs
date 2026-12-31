//! A class that has itself in a container of the library, `struct Node { std::unique_ptr<Node> next; }`: its end calls the end of the pointer, which is by hand and calls the end of what it leads
//! to. Lean takes a function that calls itself when it can see each such call, and in what a function by hand is told it can't. So those calls go through the parameter that knows all calls which
//! a pointer or an object decides (`super::through`), and no function by hand is in a circle.

use std::collections::BTreeSet;

use super::lean::{Function, Step, components};
use super::lower::{Lowering, word};

/// The words of a text, with some of them changed.
fn changed(text: &str, of: &dyn Fn(&str) -> Option<String>) -> String {
    let is_part = |c: char| c.is_alphanumeric() || matches!(c, '_' | '.' | '\'');
    let (mut out, mut word) = (String::new(), String::new());
    for c in text.chars().chain(['\0']) {
        if is_part(c) {
            word.push(c);
            continue;
        }
        out += &of(&word).unwrap_or_else(|| word.clone());
        word.clear();
        if c != '\0' {
            out.push(c);
        }
    }
    out
}

/// What a call of a function is as one that goes through the parameter.
pub fn again(name: &str) -> String {
    format!("again_{}", word(&name.replace('.', "_")))
}

/// The functions, without circles that a function by hand or an element of a container is in.
pub fn cut(l: &mut Lowering, mut all: Vec<Function>) -> Vec<Function> {
    if !l.has_through {
        return all;
    }
    let names: BTreeSet<String> = all.iter().map(|f| f.name.clone()).collect();
    let at: std::collections::HashMap<String, usize> =
        all.iter().enumerate().map(|(i, f)| (f.name.clone(), i)).collect();
    let calls: Vec<Vec<usize>> =
        all.iter().map(|f| f.calls(&names).iter().map(|n| at[n]).collect()).collect();
    let is_value = |f: &Function| f.ret.starts_with("= ");
    let mut asked: BTreeSet<usize> = BTreeSet::new();
    for group in components(&calls) {
        if group.len() == 1 && !calls[group[0]].contains(&group[0]) {
            continue;
        }
        for i in group.iter().copied() {
            if !is_value(&all[i]) && !l.handed.contains(&all[i].name) {
                continue;
            }
            // An element is no call: its own calls are changed.
            let own: BTreeSet<usize> =
                calls[i].iter().copied().filter(|j| group.contains(j) && !is_value(&all[*j])).collect();
            let of = |w: &str| {
                own.iter().find(|j| all[**j].name == w).map(|j| format!("through.{}", again(&all[*j].name)))
            };
            let steps: Vec<Step> = all[i]
                .steps
                .iter()
                .map(|s| match s {
                    Step::Do(t) => Step::Do(changed(t, &of)),
                    Step::Return(t) => Step::Return(changed(t, &of)),
                    s => s.clone(),
                })
                .collect();
            all[i].steps = steps;
            asked.extend(own);
        }
    }
    for i in asked {
        let (name, params, ret) = (all[i].name.clone(), all[i].params.clone(), all[i].ret.clone());
        let types: Vec<String> = params.iter().map(|p| p.1.clone()).collect();
        l.throughs.insert(again(&name), (types, ret.clone()));
        let args: String = (0..params.len()).map(|k| format!(" a{k}")).collect();
        all.push(Function {
            name: format!("called.{}", again(&name)),
            of: format!("{} for a function by hand", all[i].of),
            place: "made here".to_string(),
            params: params.iter().enumerate().map(|(k, p)| (format!("a{k}"), p.1.clone())).collect(),
            ret,
            steps: vec![Step::Return(format!("(← {name}{args})"))],
        });
    }
    all
}
