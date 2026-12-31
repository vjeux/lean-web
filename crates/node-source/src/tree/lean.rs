//! The Lean that the steps of C++ become: a `do` block for each function, statement by statement, with the line of the C++ beside it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// A statement of a `do` block. What stands in it as Lean is text.
#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    /// `let x : T := e`
    Let(String, String, String),
    /// `let mut x : T := e`
    Mut(String, String, String),
    /// `let x : T ← e`
    Bind(String, String, String),
    /// `x := e`
    Set(String, String),
    /// Something that is done for its effect.
    Do(String),
    If(String, Vec<Step>, Vec<Step>),
    /// `if let some x := e then …`
    IfSome(String, String, Vec<Step>),
    /// For each number below one: its name, how many, and what is done.
    Each(String, String, Vec<Step>),
    /// `repeat`, with the line of the C++.
    Loop(u32, Vec<Step>),
    /// What stands behind a label: a function of its own, by the label's name, that says with which label the loop around it goes on.
    Named(String, u32, Vec<Step>),
    Break,
    Continue,
    Return(String),
    /// Something that isn't known stops the function.
    Stop(String),
    /// The line of the C++ that the next steps come from.
    Line(u32),
}

pub struct Function {
    pub name: String,
    /// The name in C++, and where it is.
    pub of: String,
    pub place: String,
    pub params: Vec<(String, String)>,
    pub ret: String,
    pub steps: Vec<Step>,
}

/// Whether a list of steps always leaves the block.
pub fn leaves(steps: &[Step]) -> bool {
    match steps.iter().rev().find(|s| !matches!(s, Step::Line(_))) {
        Some(Step::Break | Step::Continue | Step::Return(_) | Step::Stop(_)) => true,
        Some(Step::If(_, yes, no)) => leaves(yes) && leaves(no),
        Some(Step::Loop(_, body)) => !breaks_out(body),
        Some(Step::Named(_, _, body)) => leaves(body),
        _ => false,
    }
}

/// Whether every way through some steps ends the function.
pub fn ends(steps: &[Step]) -> bool {
    match steps.iter().rev().find(|s| !matches!(s, Step::Line(_))) {
        Some(Step::Return(_) | Step::Stop(_)) => !jumps_within(steps),
        Some(Step::If(_, yes, no)) => ends(yes) && ends(no) && !jumps_within(steps),
        Some(Step::Named(_, _, body)) => ends(body),
        _ => false,
    }
}

/// Whether something in them goes on in the loop around them, or ends it.
fn jumps_within(steps: &[Step]) -> bool {
    steps.iter().any(|s| match s {
        Step::Break | Step::Continue => true,
        Step::If(_, a, b) => jumps_within(a) || jumps_within(b),
        Step::IfSome(_, _, a) | Step::Named(_, _, a) => jumps_within(a),
        _ => false,
    })
}

/// Whether something in a loop leaves the function.
pub fn returns(steps: &[Step]) -> bool {
    steps.iter().any(|s| match s {
        Step::Return(_) => true,
        Step::If(_, yes, no) => returns(yes) || returns(no),
        Step::Loop(_, body) | Step::Each(_, _, body) | Step::Named(_, _, body) | Step::IfSome(_, _, body) => {
            returns(body)
        }
        _ => false,
    })
}

fn print(steps: &[Step], depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    let mut line = None;
    let mut is_empty = true;
    for (i, s) in steps.iter().enumerate() {
        if let Step::Line(n) = s {
            line = Some(*n);
            continue;
        }
        is_empty = false;
        let note = line.take().map_or(String::new(), |n| format!(" -- :{n}"));
        match s {
            Step::Let(x, ty, e) => writeln!(out, "{pad}let {x} : {ty} := {e}{note}"),
            Step::Mut(x, ty, e) => writeln!(out, "{pad}let mut {x} : {ty} := {e}{note}"),
            Step::Bind(x, ty, e) => writeln!(out, "{pad}let {x} : {ty} ← {e}{note}"),
            Step::Set(x, e) => writeln!(out, "{pad}{x} := {e}{note}"),
            Step::Do(e) => writeln!(out, "{pad}{e}{note}"),
            Step::If(c, yes, no) => {
                writeln!(out, "{pad}if {c} then{note}").unwrap();
                print(yes, depth + 1, out);
                // A chain of them stays on one level.
                let mut no = no;
                while let [Step::If(c, yes, next)] = &no[..] {
                    writeln!(out, "{pad}else if {c} then").unwrap();
                    print(yes, depth + 1, out);
                    no = next;
                }
                if !no.iter().all(|s| matches!(s, Step::Line(_))) {
                    writeln!(out, "{pad}else").unwrap();
                    print(no, depth + 1, out);
                }
                Ok(())
            }
            Step::Named(_, _, body) => {
                print(body, depth, out);
                Ok(())
            }
            Step::Loop(n, body) => {
                writeln!(out, "{pad}for _ in Rounds.mk do -- :{n}").unwrap();
                print(body, depth + 1, out);
                if !breaks_out(body) {
                    writeln!(out, "{pad}stop .forever").unwrap();
                }
                Ok(())
            }
            Step::Each(i, count, body) => {
                writeln!(out, "{pad}let mut {i}' : Nat := 0").unwrap();
                writeln!(out, "{pad}for _ in Rounds.mk do").unwrap();
                writeln!(out, "{pad}  if {i}' ≥ {count} then").unwrap();
                writeln!(out, "{pad}    break").unwrap();
                writeln!(out, "{pad}  let {i} : Nat := {i}'").unwrap();
                print(body, depth + 1, out);
                writeln!(out, "{pad}  {i}' := {i}' + 1").unwrap();
                Ok(())
            }
            Step::IfSome(x, e, then) => {
                writeln!(out, "{pad}if let some {x} := {e} then{note}").unwrap();
                print(then, depth + 1, out);
                Ok(())
            }
            Step::Stop(e) => writeln!(out, "{pad}{e}{note}"),
            Step::Break => writeln!(out, "{pad}break{note}"),
            Step::Continue => writeln!(out, "{pad}continue{note}"),
            Step::Return(e) => writeln!(out, "{pad}return {e}{note}"),
            Step::Line(_) => Ok(()),
        }
        .unwrap();
        // What stands behind a step that leaves is never done.
        if leaves(&steps[i..=i]) {
            break;
        }
    }
    if is_empty {
        writeln!(out, "{pad}pure ()").unwrap();
    }
}

/// Whether a loop can be left so that the steps behind it are done.
pub fn breaks_out(steps: &[Step]) -> bool {
    steps.iter().any(|s| match s {
        Step::Break => true,
        Step::If(_, yes, no) => breaks_out(yes) || breaks_out(no),
        Step::IfSome(_, _, then) | Step::Named(_, _, then) => breaks_out(then),
        _ => false,
    })
}

/// Whether a text has a name in it as a word.
pub fn has_word(text: &str, name: &str) -> bool {
    let is_part = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    text.match_indices(name).any(|(i, _)| {
        !text[..i].chars().next_back().is_some_and(|c| is_part(c) || c == '.')
            && !text[i + name.len()..].chars().next().is_some_and(is_part)
    })
}

impl Function {
    pub fn text(&self) -> String {
        let mut body = String::new();
        print(&self.steps, 1, &mut body);
        body
    }

    /// The file of the source that has it; nothing for one that this program made.
    fn file(&self) -> Option<&str> {
        self.place.contains(':').then(|| self.place.split(':').next().unwrap_or(&self.place))
    }

    /// The other functions that it calls.
    pub fn calls(&self, names: &BTreeSet<String>) -> BTreeSet<String> {
        let body = self.text();
        let words = body.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.' || c == '\''));
        // A field of an element of a container, which is a value with a name: `element_Seen.copy`. `f.loop_821` is a piece of the function `f` and no call of it.
        let known = |w: &'_ str| {
            names
                .contains(w)
                .then_some(w)
                .or_else(|| {
                    let of = w.rsplit_once('.')?.0;
                    (of.starts_with("element_") && names.contains(of)).then_some(of)
                })
                .map(str::to_string)
        };
        words.filter_map(known).collect()
    }

    fn write(&self, is_recursive: bool, asks: &Asks, out: &mut String) {
        let mut params: String = self.params.iter().map(|(x, t)| format!(" ({x} : {t})")).collect();
        params.insert_str(0, asks.params(&self.name));
        writeln!(out, "/-- `{}`, {} -/", self.of.replace("-/", "- /"), self.place).unwrap();
        // A value, and no function: `= Std.Element`.
        if let (Some(ty), [Step::Do(text)]) = (self.ret.strip_prefix("= "), &self.steps[..]) {
            writeln!(out, "def {}{params} : {ty} :=\n  {}\n", self.name, passed_on(text, asks)).unwrap();
            return;
        }
        let ret = if self.ret.contains(' ') { format!("({})", self.ret) } else { self.ret.clone() };
        writeln!(out, "def {}{params} : M {ret} := do", self.name).unwrap();
        out.push_str(&passed_on(&self.text(), asks));
        if is_recursive {
            out.push_str("partial_fixpoint\n");
        }
        out.push('\n');
    }
}

/// The functions that ask for something which stands before their own parameters.
#[derive(Default)]
pub struct Asks {
    /// What others have: `outside`.
    pub outside: BTreeSet<String>,
    /// The calls that a pointer or an object decides: `through`.
    pub through: BTreeSet<String>,
}

impl Asks {
    /// What a call of a function gives it first.
    pub fn given(&self, name: &str) -> &'static str {
        match (self.outside.contains(name), self.through.contains(name)) {
            (false, false) => "",
            (true, false) => " outside",
            (false, true) => " through",
            (true, true) => " outside through",
        }
    }

    /// The parameters that a function has for it.
    pub fn params(&self, name: &str) -> &'static str {
        match self.given(name) {
            " outside" => " (outside : Outside)",
            " through" => " (through : Through)",
            " outside through" => " (outside : Outside) (through : Through)",
            _ => "",
        }
    }
}

/// The text of a function in which each call of one that asks others gives those on.
fn passed_on(text: &str, asks: &Asks) -> String {
    let is_part = |c: char| c.is_alphanumeric() || matches!(c, '_' | '.' | '\'');
    let (mut out, mut word) = (String::new(), String::new());
    for c in text.chars().chain(['\0']) {
        if is_part(c) {
            word.push(c);
            continue;
        }
        out.push_str(&word);
        out.push_str(asks.given(&word));
        word.clear();
        if c != '\0' {
            out.push(c);
        }
    }
    out
}

/// The functions that ask others, themselves or through what they call.
pub fn asking(all: &[Function]) -> Asks {
    let names: BTreeSet<String> = all.iter().map(|f| f.name.clone()).collect();
    let calls: Vec<(&str, BTreeSet<String>)> =
        all.iter().map(|f| (f.name.as_str(), f.calls(&names))).collect();
    Asks { outside: asking_for(all, &calls, "outside."), through: asking_for(all, &calls, "through.") }
}

fn asking_for(all: &[Function], calls: &[(&str, BTreeSet<String>)], what: &str) -> BTreeSet<String> {
    let mut asks: BTreeSet<String> =
        all.iter().filter(|f| f.text().contains(what)).map(|f| f.name.clone()).collect();
    loop {
        let more: Vec<&str> = calls
            .iter()
            .filter(|(f, c)| !asks.contains(*f) && !c.is_disjoint(&asks))
            .map(|(f, _)| *f)
            .collect();
        if more.is_empty() {
            return asks;
        }
        asks.extend(more.into_iter().map(str::to_string));
    }
}

/// The functions in modules, one for each file of the source: the name of the module, those that it imports, and its text. Where two files call each other a
/// file has several, `Session` and `Session2`. The modules stand in an order in which each comes behind those that it imports.
pub fn modules(all: Vec<Function>, name_of: impl Fn(&str) -> String) -> Vec<(String, Vec<String>, String)> {
    let names: BTreeSet<String> = all.iter().map(|f| f.name.clone()).collect();
    let of: BTreeMap<String, usize> = all.iter().enumerate().map(|(i, f)| (f.name.clone(), i)).collect();
    let calls: Vec<Vec<usize>> =
        all.iter().map(|f| f.calls(&names).iter().map(|n| of[n]).collect()).collect();
    let asks = asking(&all);
    let groups = components(&calls);
    let mut group_of = vec![0; all.len()];
    for (g, group) in groups.iter().enumerate() {
        group.iter().for_each(|i| group_of[*i] = g);
    }
    let next: Vec<BTreeSet<usize>> = groups
        .iter()
        .enumerate()
        .map(|(g, group)| {
            group.iter().flat_map(|i| &calls[*i]).map(|j| group_of[*j]).filter(|h| *h != g).collect()
        })
        .collect();
    // A function that this program made, such as a call through a pointer, is of no file.
    let file = |g: usize| groups[g].iter().find_map(|i| all[*i].file()).unwrap_or("");
    // How often the calls behind a group come into another file: a module can be all groups of a file with one such number.
    let mut depth = vec![0; groups.len()];
    for g in 0..groups.len() {
        depth[g] = next[g].iter().map(|h| depth[*h] + usize::from(file(*h) != file(g))).max().unwrap_or(0);
    }
    let mut parts: Vec<(&str, Vec<usize>)> = Vec::new();
    let mut part_of = vec![0; groups.len()];
    let mut order: Vec<usize> = (0..groups.len()).collect();
    order.sort_by_key(|g| (depth[*g], *g));
    for g in order {
        // Into the last module of its file, unless that is needed by something that this one calls from elsewhere.
        let own = parts.iter().rposition(|(f, _)| *f == file(g));
        let fits = own.filter(|p| {
            let mut left: Vec<usize> = next[g].iter().map(|h| part_of[*h]).filter(|q| q != p).collect();
            let mut seen = BTreeSet::new();
            while let Some(q) = left.pop() {
                if q == *p {
                    return false;
                }
                if seen.insert(q) {
                    left.extend(
                        parts[q].1.iter().flat_map(|h| &next[*h]).map(|h| part_of[*h]).filter(|r| *r != q),
                    );
                }
            }
            true
        });
        let p = fits.unwrap_or_else(|| {
            parts.push((file(g), vec![]));
            parts.len() - 1
        });
        parts[p].1.push(g);
        part_of[g] = p;
    }
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    let titles: Vec<String> = parts
        .iter()
        .map(|(f, _)| {
            let name = name_of(f);
            let n = count.entry(name.clone()).or_default();
            *n += 1;
            if *n == 1 { name } else { format!("{name}{n}") }
        })
        .collect();
    let imports: Vec<Vec<usize>> = parts
        .iter()
        .enumerate()
        .map(|(p, (_, own))| {
            let all: BTreeSet<usize> =
                own.iter().flat_map(|g| &next[*g]).map(|h| part_of[*h]).filter(|q| *q != p).collect();
            all.into_iter().collect()
        })
        .collect();
    let mut out = Vec::new();
    for p in components(&imports).into_iter().flatten() {
        let mut text = String::new();
        let mut own = parts[p].1.clone();
        own.sort_unstable();
        own.iter().for_each(|g| write_group(&all, &groups[*g], &calls, &asks, &mut text));
        out.push((titles[p].clone(), imports[p].iter().map(|q| titles[*q].clone()).collect(), text));
    }
    out
}

/// Functions that call each other, or one alone.
fn write_group(all: &[Function], group: &[usize], calls: &[Vec<usize>], asks: &Asks, out: &mut String) {
    let is_recursive = group.len() > 1 || calls[group[0]].contains(&group[0]);
    if group.len() > 1 {
        out.push_str("mutual\n");
    }
    for i in group {
        all[*i].write(is_recursive, asks, out);
    }
    if group.len() > 1 {
        out.push_str("end\n\n");
    }
}

/// The strongly connected components of a graph, those that others lead to first.
pub fn components(next: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = next.len();
    let (mut index, mut low, mut on) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut stack, mut out, mut count) = (Vec::new(), Vec::new(), 0);
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut work = vec![(root, 0)];
        while let Some((v, i)) = work.pop() {
            if i == 0 {
                (index[v], low[v], on[v]) = (count, count, true);
                count += 1;
                stack.push(v);
            }
            if let Some(&w) = next[v].get(i) {
                work.push((v, i + 1));
                if index[w] == usize::MAX {
                    work.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            if low[v] == index[v] {
                let mut group = Vec::new();
                while let Some(w) = stack.pop() {
                    on[w] = false;
                    group.push(w);
                    if w == v {
                        break;
                    }
                }
                group.sort_unstable();
                out.push(group);
            }
            if let Some((u, _)) = work.last() {
                low[*u] = low[*u].min(low[v]);
            }
        }
    }
    out
}
