//! Each loop of a function, and each long branch, becomes a function of its own, named by the line of the C++. So something that is said about one of them
//! stays right when the C++ changes elsewhere in the function.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use processors::in_parallel;

use super::lean::{Function, Step, breaks_out, ends, leaves, returns, words};

/// A branch with as many steps is a function of its own.
const LONG: usize = 20;

/// A block with more steps than the first is cut behind as many as the second: what stands behind is a function of its own, `from_2230`, which is called at the end. What Lean needs for a block grows
/// with the square of its steps: 28 s and 8 GB for the 1,500 of `DefineZlibConstants`.
const LONGEST: usize = 90;
const BLOCK: usize = 60;

/// A variable that a piece can see: its name, its type, and whether it can be set.
type Known = (String, String, bool);

/// What `return` becomes.
#[derive(Clone)]
enum Way {
    /// It ends the function of C++.
    Plain,
    /// It ends the piece, which says so and gives its variables.
    Piece(String),
    /// It ends the loop first.
    Loop,
    /// The piece behind a label: `continue` ends it, too. Whether it says that the function of C++ ends.
    Arm(String, bool),
}

/// What becomes a function of its own.
#[derive(Clone, Copy, PartialEq)]
enum Sort {
    Loop,
    Branch,
    Arm,
}

struct Maker<'f> {
    f: &'f Function,
    done: Vec<Function>,
    /// How often a line has given a name.
    names: BTreeMap<String, usize>,
    known: Vec<Known>,
}

pub fn of(all: Vec<Function>) -> Vec<Function> {
    let cut = in_parallel(&all, |f| {
        let mut f = f.clone();
        // So what stands behind a cut ends the function, too.
        if f.ret == "Unit" && size(&f.steps) > LONGEST && !leaves(&f.steps) {
            f.steps.push(Step::Return("()".to_string()));
        }
        let known = f.params.iter().map(|(x, t)| (x.clone(), t.clone(), false)).collect();
        let mut m = Maker { f: &f, done: vec![], names: BTreeMap::new(), known };
        let steps = m.split(&f.steps, &Way::Plain);
        let mut pieces = m.done;
        pieces.push(Function { steps, ..f });
        pieces
    });
    cut.into_iter().flatten().collect()
}

fn size(steps: &[Step]) -> usize {
    steps
        .iter()
        .map(|s| match s {
            Step::Line(_) => 0,
            Step::If(_, a, b) => 1 + size(a) + size(b),
            Step::Loop(_, a) | Step::Each(_, _, a) | Step::IfSome(_, _, a) | Step::Named(_, _, a) => {
                1 + size(a)
            }
            _ => 1,
        })
        .sum()
}

/// Where a long block is cut, with the line there: between two statements when there is a place soon, and nowhere before something that leaves the loop around it.
fn cut(steps: &[Step]) -> Option<(usize, u32)> {
    let all = size(steps);
    if all <= LONGEST {
        return None;
    }
    let (mut before, mut line) = (0, 0);
    for (i, s) in steps.iter().enumerate() {
        let is_new = matches!(s, Step::Line(_));
        if let Step::Line(n) = s {
            line = *n;
        }
        let is_enough = before >= BLOCK && (is_new || before >= 2 * BLOCK);
        if is_enough && all - before > LONG && !jumps(&steps[i..]) {
            return Some((i, line));
        }
        before += size(&steps[i..=i]);
    }
    None
}

/// Whether a branch leaves the loop that it's in.
pub fn jumps(steps: &[Step]) -> bool {
    steps.iter().any(|s| match s {
        Step::Break | Step::Continue => true,
        Step::If(_, a, b) => jumps(a) || jumps(b),
        Step::IfSome(_, _, a) | Step::Named(_, _, a) => jumps(a),
        _ => false,
    })
}

fn first_line(steps: &[Step]) -> Option<u32> {
    steps.iter().find_map(|s| match s {
        Step::Line(n) | Step::Loop(n, _) => Some(*n),
        Step::If(_, a, b) => first_line(a).or_else(|| first_line(b)),
        Step::Named(_, n, _) => Some(*n),
        _ => None,
    })
}

/// The words that some steps read, and the variables that they set.
fn used(steps: &[Step], text: &mut Vec<String>, set: &mut BTreeSet<String>) {
    for s in steps {
        match s {
            Step::Let(_, _, e)
            | Step::Mut(_, _, e)
            | Step::Bind(_, _, e)
            | Step::Do(e)
            | Step::Return(e)
            | Step::Stop(e) => text.push(e.clone()),
            Step::Set(x, e) => {
                text.push(e.clone());
                set.insert(x.clone());
            }
            Step::If(c, a, b) => {
                text.push(c.clone());
                used(a, text, set);
                used(b, text, set);
            }
            Step::Each(_, e, a) | Step::IfSome(_, e, a) => {
                text.push(e.clone());
                used(a, text, set);
            }
            Step::Loop(_, a) | Step::Named(_, _, a) => used(a, text, set),
            Step::Break | Step::Continue | Step::Line(_) => {}
        }
    }
}

impl Maker<'_> {
    fn split(&mut self, steps: &[Step], way: &Way) -> Vec<Step> {
        let before = self.known.len();
        let mut out = Vec::new();
        let cut = cut(steps);
        for (i, s) in steps.iter().enumerate() {
            if let Some((at, line)) = cut
                && i == at
            {
                self.piece(&format!("from_{line}"), line, &steps[i..], (Sort::Branch, before), way, &mut out);
                break;
            }
            match s {
                Step::Let(x, t, _) | Step::Bind(x, t, _) => self.known.push((x.clone(), t.clone(), false)),
                Step::Mut(x, t, _) => self.known.push((x.clone(), t.clone(), true)),
                _ => {}
            }
            match s {
                Step::Return(e) => self.back(e, way, &mut out),
                Step::Continue if matches!(way, Way::Arm(..)) => {
                    let Way::Arm(vars, has_back) = way else { unreachable!() };
                    let mut all = if *has_back { vec!["none".to_string()] } else { vec![] };
                    all.push(vars.trim_start_matches('(').trim_end_matches(')').to_string());
                    out.push(Step::Return(tuple(&all)));
                }
                Step::Loop(line, body) => {
                    let all = self.known.len();
                    self.piece(&format!("loop_{line}"), *line, body, (Sort::Loop, all), way, &mut out)
                }
                Step::Named(name, line, body) => {
                    // One that ends the loop stays in it.
                    if breaks_out(body) {
                        let body = self.split(body, way);
                        out.extend(body);
                    } else {
                        let sort = if ends(body) { Sort::Branch } else { Sort::Arm };
                        self.piece(name, *line, body, (sort, self.known.len()), way, &mut out);
                    }
                }
                Step::If(c, yes, no) => {
                    let arm = |m: &mut Self, body: &[Step]| {
                        let line = first_line(body);
                        if size(body) < LONG || jumps(body) || line.is_none() {
                            return m.split(body, way);
                        }
                        let mut one = Vec::new();
                        let (line, all) = (line.unwrap(), m.known.len());
                        m.piece(&format!("part_{line}"), line, body, (Sort::Branch, all), way, &mut one);
                        one
                    };
                    let (yes, no) = (arm(self, yes), arm(self, no));
                    out.push(Step::If(c.clone(), yes, no));
                }
                Step::Each(x, n, body) => {
                    self.known.push((x.clone(), "Nat".to_string(), false));
                    let body = self.split(body, way);
                    self.known.pop();
                    out.push(Step::Each(x.clone(), n.clone(), body));
                }
                other => out.push(other.clone()),
            }
            // What stands behind a step that leaves is never done.
            if leaves(&steps[i..=i]) {
                break;
            }
        }
        self.known.truncate(before);
        out
    }

    fn back(&self, e: &str, way: &Way, out: &mut Vec<Step>) {
        match way {
            Way::Plain => out.push(Step::Return(e.to_string())),
            Way::Piece(vars) if vars == "()" => {
                out.push(Step::Return(format!("some {}", super::body::paren(e))))
            }
            Way::Piece(vars) => out.push(Step::Return(tuple(&[
                format!("some {}", super::body::paren(e)),
                vars.trim_start_matches('(').trim_end_matches(')').to_string(),
            ]))),
            Way::Loop => {
                out.push(Step::Set("back".to_string(), format!("some {}", super::body::paren(e))));
                out.push(Step::Break);
            }
            Way::Arm(vars, _) => out.push(Step::Return(tuple(&[
                format!("some {}", super::body::paren(e)),
                vars.trim_start_matches('(').trim_end_matches(')').to_string(),
            ]))),
        }
    }

    /// Makes a function of some steps, and calls it in their place. The first `outer` variables that are known are there behind it, too.
    fn piece(
        &mut self,
        short: &str,
        line: u32,
        body: &[Step],
        (sort, outer): (Sort, usize),
        way: &Way,
        out: &mut Vec<Step>,
    ) {
        let is_loop = sort == Sort::Loop;
        let n = self.names.entry(short.to_string()).or_insert(0);
        *n += 1;
        let short = if *n == 1 { short.to_string() } else { format!("{short}_{n}") };
        let name = format!("{}.{short}", self.f.name);
        let (mut text, mut set) = (Vec::new(), BTreeSet::new());
        used(body, &mut text, &mut set);
        let words: HashSet<&str> = text.iter().flat_map(|t| words(t)).collect();
        let seen: Vec<Known> = self
            .known
            .iter()
            .filter(|(x, _, _)| set.contains(x) || words.contains(x.as_str()))
            .cloned()
            .collect();
        let changed: Vec<Known> = seen.iter().filter(|(x, _, m)| *m && set.contains(x)).cloned().collect();
        // A branch that always leaves gives what the function gives.
        let is_last = sort == Sort::Branch && leaves(body);
        let has_back = !is_last && returns(body);
        let is_outer = |k: &&Known| self.known[..outer].iter().any(|(x, _, _)| *x == k.0);
        let vars: Vec<String> = changed.iter().filter(is_outer).map(|k| k.0.clone()).collect();
        let mut types: Vec<String> = changed.iter().filter(is_outer).map(|k| k.1.clone()).collect();
        if has_back {
            types.insert(0, format!("Option {}", self.f.ret));
        }
        let ret = if is_last {
            self.f.ret.clone()
        } else if types.is_empty() {
            "Unit".to_string()
        } else {
            types.join(" × ")
        };
        let given = tuple(&vars);

        let mut steps: Vec<Step> = Vec::new();
        for (x, t, _) in &changed {
            steps.push(Step::Mut(x.clone(), t.clone(), format!("{x}₀")));
        }
        if is_loop {
            if has_back {
                steps.push(Step::Mut(
                    "back".to_string(),
                    format!("Option {}", self.f.ret),
                    "none".to_string(),
                ));
            }
            let inner = self.split(body, &Way::Loop);
            steps.push(Step::Loop(line, inner));
            if breaks_out(body) || has_back {
                let mut all = vars.clone();
                if has_back {
                    all.insert(0, "back".to_string());
                }
                steps.push(Step::Return(tuple(&all)));
            }
        } else if sort == Sort::Arm {
            steps.extend(self.split(body, &Way::Arm(given.clone(), has_back)));
        } else if is_last {
            steps.extend(self.split(body, &Way::Plain));
        } else {
            steps.extend(self.split(body, &Way::Piece(given.clone())));
            let mut all = vars.clone();
            if has_back {
                all.insert(0, "none".to_string());
            }
            steps.push(Step::Return(tuple(&all)));
        }
        let is_changed = |x: &String| changed.iter().any(|k| k.0 == *x);
        let params = seen
            .iter()
            .map(|(x, t, _)| (if is_changed(x) { format!("{x}₀") } else { x.clone() }, t.clone()))
            .collect();
        self.done.push(Function {
            name: name.clone(),
            of: self.f.of.clone(),
            place: format!("{} :{line}", self.f.place),
            params,
            ret: ret.clone(),
            steps,
        });

        // The call.
        let args: String = seen.iter().map(|(x, _, _)| format!(" {x}")).collect();
        out.push(Step::Line(line));
        if ret == "Unit" && !is_last {
            out.push(Step::Do(format!("{name}{args}")));
        } else {
            out.push(Step::Bind(
                short.clone(),
                if ret.contains(' ') { format!("({ret})") } else { ret },
                format!("{name}{args}"),
            ));
        }
        if is_last {
            return self.back(&short, way, out);
        }
        let count = vars.len() + usize::from(has_back);
        let place = |i: usize| -> String {
            if count == 1 {
                return short.clone();
            }
            format!("{short}{}{}", ".2".repeat(i), if i + 1 == count { "" } else { ".1" })
        };
        for (i, x) in vars.iter().enumerate() {
            out.push(Step::Set(x.clone(), place(i + usize::from(has_back))));
        }
        if has_back {
            let mut then = Vec::new();
            self.back("answer", way, &mut then);
            out.push(Step::IfSome("answer".to_string(), place(0), then));
        }
        if is_loop && !breaks_out(body) {
            out.push(Step::Stop("stop .forever".to_string()));
        }
        if sort == Sort::Arm {
            out.push(Step::Continue);
        }
    }
}

fn tuple(of: &[String]) -> String {
    let of: Vec<&String> = of.iter().filter(|x| !x.is_empty()).collect();
    match of[..] {
        [] => "()".to_string(),
        [one] => one.clone(),
        _ => format!(
            "({})",
            of.iter()
                .map(|x| x.trim_start_matches('(').to_string().clone())
                .zip(&of)
                .map(|(_, x)| x.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}
