//! Several files of C++ as one program (spec 021 FR25). Each is lowered by itself, with numbers and names of its own for what is outside of a function; here they get those of the program, as a linker
//! gives them: a function and a variable by the linker's name, a text by what it says, a table of virtual functions by its class. A call that an object or a pointer decides can lead to every file,
//! so these are made here, of what each file says about its own objects and pointers.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::sync::Mutex;

use anyhow::{Context as _, Result, bail, ensure};
use processors::in_parallel;

use super::json::Tree;
use super::lean::{self, Function, Step, components};
use super::lower::{ArmOf, Global, Lowering, NONE_OF_ITS_OWN, Outside, ascii, word};
use super::program::Program;
use super::{circles, pieces};
use crate::owners::{Whose, one_of_variants};

/// A place in the memory that the program begins with, by what it is for the linker.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Place {
    /// A variable, by its name.
    Variable(String),
    /// Whether the `static` of a function has begun, by the name of that.
    Guard(String),
    Text(Vec<u8>, usize),
}

/// What is there.
#[derive(Clone, Debug)]
pub struct Cell {
    pub place: Place,
    /// Its name in C++ and where it stands, for a variable.
    pub of: String,
    /// The Lean of it, with the numbers of its file in it, and the definitions for long lists before it.
    pub text: String,
    pub before: String,
    /// Whether another file can have the same one with a value: `extern int x;`.
    pub is_empty: bool,
}

/// A function whose address is asked for.
#[derive(Clone, Debug)]
pub struct Target {
    /// The linker's name, or none for one that this program made.
    pub of: String,
    /// Its name in this file.
    pub name: String,
    pub types: Vec<&'static str>,
    pub ret: &'static str,
}

/// What one file has.
#[derive(Default)]
pub struct Part {
    pub file: String,
    pub functions: Vec<Function>,
    /// The linker's names of its functions, by those here.
    pub linked: HashMap<String, String>,
    /// What a name was to be before another one had it.
    pub likes: HashMap<String, String>,
    pub outside: BTreeMap<String, Outside>,
    pub cells: Vec<Cell>,
    /// Its tables of virtual functions, by the names of their classes and the way to each.
    pub tables: Vec<String>,
    pub pointed: Vec<Target>,
    pub by_pointer: BTreeMap<String, (Vec<&'static str>, &'static str)>,
    pub arms: Vec<ArmOf>,
    /// The virtual calls, by the names that they have here, each with the linker's name of the function that is called.
    pub virtuals: BTreeMap<String, String>,
    /// How large classes are and where their fields are: a name with its number and what it is.
    pub numbers: Vec<Number>,
    pub handed: BTreeSet<String>,
    /// What is done before `main`, in this order.
    pub begun: Vec<String>,
    /// Why a function stops, by its name.
    pub refused: BTreeMap<String, String>,
}

/// A number with a name: the size of a class, the place of a field, or a constant of an enumeration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Number {
    pub name: String,
    pub doc: String,
    pub ty: String,
    pub value: String,
}

/// The program: its functions with their names, and everything that they call by a number.
pub struct Whole {
    pub functions: Vec<Function>,
    pub numbers: Vec<Number>,
    /// What stands elsewhere, by whose it is and its name: `v8` and `v8_Array_New`.
    pub outside: BTreeMap<(String, String), Outside>,
    /// What only stops when somebody calls it, by why (`REFUSED`, `NOBODY`) and its name.
    pub stopping: BTreeMap<(&'static str, String), Outside>,
    pub throughs: BTreeMap<String, (Vec<String>, String)>,
    pub cells: Vec<Cell>,
    pub begun: Vec<String>,
    /// The Lean name of each function that the linker knows.
    pub names: BTreeMap<String, String>,
}

/// One file as a part, from the functions that a program reaches, or from all that it has itself, without those that C's and C++'s own headers give it. `closed` has the linker's names of those that are refused
/// (`Owners::closed`).
pub fn part(
    tree: impl std::io::Read,
    file: &str,
    roots: Option<&BTreeSet<String>>,
    closed: &BTreeSet<String>,
) -> Result<Part> {
    let mut tree = Tree::read_all(std::iter::once(Ok(tree)))?;
    tree.name_inner_by(file);
    let mut l = Lowering::of(Program::of(&tree));
    (l.has_outside, l.is_whole, l.has_through, l.is_part) = (true, true, true, true);
    (l.hands, l.p.has_streams) = (Some(std::rc::Rc::new(super::hand::Hands::read()?)), true);
    l.closed = closed.clone();
    let bare = |name: &str| one_of_variants(name.split('@').next().unwrap_or(name));
    let roots: Option<BTreeSet<String>> =
        roots.map(|roots| roots.iter().map(|name| one_of_variants(name)).collect());
    let mut known: Vec<u32> =
        l.p.defined
            .iter()
            .filter(|(name, id)| {
                // What the library does inside is nothing that anybody asks for.
                let of_others = tree.files[l.p.node(**id).file as usize].contains("/include/");
                roots.as_ref().map_or(!of_others, |roots| roots.contains(&bare(name)))
                    && l.p.qualified.get(id).is_none_or(|q| !q.starts_with("std::"))
            })
            .map(|(_, id)| *id)
            .collect();
    known.sort_unstable();
    // What somebody else answers is none of this file's, though a header has its steps.
    known.retain(|id| !l.is_elsewhere(*id));
    for id in known {
        l.function(id);
    }
    // A variable of this file that only others use.
    for id in l.p.variables() {
        let n = l.p.node(id);
        let is_asked = roots.as_ref().is_none_or(|roots| roots.contains(&bare(&n.mangled)));
        if is_asked && let Ok(ty) = l.p.ty(n.whole_type(), id) {
            l.global(id, ty);
        }
    }
    of(&mut l, file)
}

/// What a file that is lowered says to the linker.
fn of(l: &mut Lowering, file: &str) -> Result<Part> {
    let begun = l.finish()?;
    let mut linked: HashMap<String, String> = HashMap::new();
    for (of, name) in &l.names {
        if !l.handed.contains(name) {
            linked.insert(name.clone(), of.clone());
        }
    }
    // A variable that several files have, `inline` or of a template, begins once.
    for (id, f) in begun.iter().filter(|(_, f)| !f.is_empty()) {
        linked.insert(f.clone(), format!("begin of {}", name_of_variable(l, *id, file)));
    }
    let mut cells = Vec::new();
    for (i, g) in l.globals.clone().into_iter().enumerate() {
        cells.push(match g {
            Global::Text(units, size) => {
                let all: Vec<String> = units
                    .chunks(size)
                    .map(|c| c.iter().rev().fold(0u64, |n, b| n * 256 + u64::from(*b)).to_string())
                    .collect();
                let text = plain(&units, size).unwrap_or_else(|| {
                    format!("Node.Cpp.numbers {} {size} [{}]", units.len(), all.join(", "))
                });
                Cell {
                    place: Place::Text(units, size),
                    of: String::new(),
                    text,
                    before: String::new(),
                    is_empty: false,
                }
            }
            Global::Guard => {
                let of = *l.guards.get(&i).context("whose guard it is")?;
                Cell {
                    place: Place::Guard(name_of_variable(l, of, file)),
                    of: format!("whether `{}` has begun", l.p.node(of).name),
                    text: "Node.Cpp.zeros 1".to_string(),
                    before: String::new(),
                    is_empty: false,
                }
            }
            Global::Variable(id, ty) => {
                let place = Place::Variable(name_of_variable(l, id, file));
                let n = l.p.node(id);
                let of = format!("`{}`, {}", n.name, l.p.place(n));
                let mut before = String::new();
                let (text, is_empty) = match (l.layout(&ty), l.known.get(&i).cloned()) {
                    (Err(_), _) => (".ended".to_string(), true),
                    (Ok(_), Some(data)) => {
                        let blank = l.blank(&ty)?;
                        // The name says which number the cell has, which the linker changes.
                        (data.text(&blank, &format!("data_{i}"), &mut before), false)
                    }
                    (Ok(_), None) => {
                        let is_computed = begun.iter().any(|(b, _)| *b == id);
                        (format!("Node.Cpp.zeros {}", l.blank(&ty)?), !is_computed)
                    }
                };
                Cell { place, of, text, before, is_empty }
            }
        });
    }
    let mut tables = Vec::new();
    for (class, path) in l.tables.clone() {
        tables.push(format!("{} {path:?}", class_named(l, class, file)));
    }
    let mut pointed = Vec::new();
    for p in l.pointed.clone() {
        pointed.push(match p.id {
            Some(id) => {
                let (own, ret) = super::lower::signature(l, id);
                let name = l.named(id).with_context(|| format!("the address of `{}`", p.of))?;
                Target { of: p.of, name, types: own.iter().map(|o| o.1).collect(), ret }
            }
            None => Target { of: String::new(), name: p.of, types: p.types, ret: p.ret },
        });
    }
    let virtuals =
        l.virtuals.iter().map(|(name, (f, _))| (name.clone(), l.p.node(*f).mangled.to_string())).collect();
    // The names of sizes come last: what stands above can ask for more of them.
    let numbers = l.numbers()?;
    Ok(Part {
        file: file.to_string(),
        functions: std::mem::take(&mut l.done),
        linked,
        likes: std::mem::take(&mut l.likes),
        outside: std::mem::take(&mut l.outside),
        cells,
        tables,
        pointed,
        by_pointer: std::mem::take(&mut l.by_pointer),
        arms: std::mem::take(&mut l.arms_of),
        virtuals,
        numbers,
        handed: std::mem::take(&mut l.handed),
        begun: begun.into_iter().map(|(_, f)| f).collect(),
        refused: std::mem::take(&mut l.refused),
    })
}

/// A text of characters that a text of Lean can have as they are, `Node.Cpp.text "abc"`: its bytes and a zero behind them, or as many units.
fn plain(units: &[u8], size: usize) -> Option<String> {
    let all: Vec<u32> =
        units.chunks(size).map(|c| c.iter().rev().fold(0u32, |n, b| (n << 8) | u32::from(*b))).collect();
    let (last, rest) = all.split_last()?;
    if *last != 0
        || size == 4
        || rest.iter().any(|c| *c == 0 || *c > 0x7e || *c < 0x20 && *c != 0x0a && *c != 0x09)
    {
        return None;
    }
    let mut text = String::new();
    for c in rest {
        match char::from_u32(*c)? {
            '\\' => text += "\\\\",
            '"' => text += "\\\"",
            '\n' => text += "\\n",
            '\t' => text += "\\t",
            c => text.push(c),
        }
    }
    Some(format!("Node.Cpp.text {size} \"{text}\""))
}

/// The linker's name of a variable. One of a function that the linker has no name of gets that of the function.
fn name_of_variable(l: &Lowering, id: u32, file: &str) -> String {
    let n = l.p.node(id);
    if n.mangled.is_empty() {
        let f = l.p.around(id, super::program::is_function);
        let f = f.map_or(String::new(), |f| l.p.node(f).mangled.to_string());
        return format!("{f} {} {file} {}:{}", n.name, n.line, n.start);
    }
    // A name without the mark of its function: `x` in C's `static int x`.
    match l.p.around(l.p.parent[id as usize], super::program::is_function) {
        Some(f) if !n.mangled.starts_with("_ZZ") => format!("{} {}", l.p.node(f).mangled, n.mangled),
        _ => n.mangled.to_string(),
    }
}

/// A name for a class that is the same in each file: that of a function which only it has, or else its name and its arguments. One of a file is only that file's.
fn class_named(l: &Lowering, class: u32, file: &str) -> String {
    let n = l.p.node(class);
    let whole = l.p.name_of_class(class);
    let args = super::program::arguments(&l.p, n).join(", ");
    let is_own = whole.contains("(anonymous")
        || n.name.is_empty()
        || args.contains("(lambda")
        || args.contains("(anonymous");
    let is_local = l.p.around(class, super::program::is_function).is_some();
    let place =
        if is_own || is_local { format!(" {file} {}:{}", l.p.place(n), n.start) } else { String::new() };
    format!("{whole}<{args}>{place}")
}

/// The words of a text, with some of them changed.
pub fn changed(text: &str, of: &dyn Fn(&str) -> Option<String>) -> String {
    let is_part = |c: char| c.is_alphanumeric() || matches!(c, '_' | '.' | '\'');
    let (mut out, mut from, mut start) = (String::with_capacity(text.len()), 0, None);
    for (i, c) in text.char_indices().chain([(text.len(), '\0')]) {
        if is_part(c) && i < text.len() {
            start.get_or_insert(i);
            continue;
        }
        if let Some(s) = start.take()
            && let Some(new) = of(&text[s..i])
        {
            out += &text[from..s];
            out += &new;
            from = i;
        }
    }
    out += &text[from..];
    out
}

fn steps_changed(steps: Vec<Step>, of: &dyn Fn(String) -> String) -> Vec<Step> {
    let all = |steps| steps_changed(steps, of);
    steps
        .into_iter()
        .map(|s| match s {
            Step::Let(x, t, e) => Step::Let(x, t, of(e)),
            Step::Mut(x, t, e) => Step::Mut(x, t, of(e)),
            Step::Bind(x, t, e) => Step::Bind(x, t, of(e)),
            Step::Set(x, e) => Step::Set(x, of(e)),
            Step::Do(e) => Step::Do(of(e)),
            Step::If(c, a, b) => Step::If(of(c), all(a), all(b)),
            Step::IfSome(x, e, a) => Step::IfSome(x, of(e), all(a)),
            Step::Each(x, e, a) => Step::Each(x, of(e), all(a)),
            Step::Loop(n, a) => Step::Loop(n, all(a)),
            Step::Named(x, n, a) => Step::Named(x, n, all(a)),
            Step::Return(e) => Step::Return(of(e)),
            Step::Stop(e) => Step::Stop(of(e)),
            Step::Break | Step::Continue | Step::Line(_) => s,
        })
        .collect()
}

/// Steps in which some parameters and variables have other names.
fn with_variables(steps: Vec<Step>, of: &BTreeMap<String, String>) -> Vec<Step> {
    let all = |steps| with_variables(steps, of);
    let name = |x: String| of.get(&x).cloned().unwrap_or(x);
    let text = |e: String| {
        changed(&e, &|w| match w.split_once('.') {
            Some((first, rest)) => of.get(first).map(|new| format!("{new}.{rest}")),
            None => of.get(w).cloned(),
        })
    };
    let steps = steps.into_iter().map(|s| match s {
        Step::Let(x, t, e) => Step::Let(name(x), t, text(e)),
        Step::Mut(x, t, e) => Step::Mut(name(x), t, text(e)),
        Step::Bind(x, t, e) => Step::Bind(name(x), t, text(e)),
        Step::Set(x, e) => Step::Set(name(x), text(e)),
        Step::IfSome(x, e, a) => Step::IfSome(name(x), text(e), all(a)),
        Step::Each(x, e, a) => Step::Each(name(x), text(e), all(a)),
        Step::If(c, a, b) => Step::If(text(c), all(a), all(b)),
        Step::Loop(n, a) => Step::Loop(n, all(a)),
        Step::Named(x, n, a) => Step::Named(x, n, all(a)),
        Step::Do(e) => Step::Do(text(e)),
        Step::Return(e) => Step::Return(text(e)),
        Step::Stop(e) => Step::Stop(text(e)),
        Step::Break | Step::Continue | Step::Line(_) => s,
    });
    steps.collect()
}

/// A text of Lean in which the numbers of variables, functions and tables are those of the program: `Ptr.to 3 0`, `Ptr.code 4`, `Ptr.table 1`.
fn renumbered(text: &str, to: &[usize], code: &[usize], table: &[usize]) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("Ptr.") {
        let (before, behind) = rest.split_at(at + 4);
        out += before;
        rest = behind;
        for (word, of, as_) in [("to ", to, "to "), ("code ", code, "code "), ("table ", table, "code ")] {
            if let Some(digits) = rest.strip_prefix(word) {
                let end = digits.find(|c: char| !c.is_ascii_digit()).unwrap_or(digits.len());
                // `Ptr.to o k` with variables is no number of ours.
                if let Some(new) = digits[..end].parse::<usize>().ok().and_then(|i| of.get(i)) {
                    write!(out, "{as_}{new}").expect("a text takes everything");
                    rest = &digits[end..];
                }
                break;
            }
        }
    }
    out + rest
}

/// A name for what its file calls so, that nobody has yet.
fn free(taken: &mut BTreeSet<String>, like: &str) -> String {
    let mut name = like.to_string();
    let mut n = 2;
    while !taken.insert(name.clone()) {
        name = format!("{like}_{n}");
        n += 1;
    }
    name
}

/// What the functions by hand are, whatever a file calls them and what they call: two with the same number are the same one. A name of a file says nothing in another one, where somebody else can have it.
#[derive(Default)]
struct Alike {
    numbers: HashMap<String, usize>,
}

/// The functions of a file by their names, and the numbers that are known of them. None is for one that only its file can have.
struct Known<'p> {
    functions: HashMap<&'p str, &'p Function>,
    numbers: HashMap<&'p str, Option<usize>>,
}

impl Alike {
    fn number<'p>(&mut self, part: &'p Part, known: &mut Known<'p>, name: &str) -> Option<usize> {
        if let Some(number) = known.numbers.get(name) {
            return *number;
        }
        let (name, f) = known.functions.get_key_value(name).map(|(name, f)| (*name, *f))?;
        // Until it is known: one that calls itself through others is only its file's.
        known.numbers.insert(name, None);
        let text = format!("{}\n{}\n{:?}\n{}", f.of, f.place, f.params, f.text());
        if !part.handed.contains(name) || has_numbers(&text) {
            return None;
        }
        let called = RefCell::new(BTreeMap::new());
        changed(&text, &|w| {
            if known.functions.contains_key(w) && !part.linked.contains_key(w) {
                called.borrow_mut().insert(w.to_string(), 0);
            }
            None
        });
        let mut called = called.into_inner();
        for (w, number) in &mut called {
            *number = self.number(part, known, w)?;
        }
        let text = changed(&text, &|w| {
            if let Some(linked) = part.linked.get(w) {
                return Some(format!("«{linked}»"));
            }
            if let Some(number) = called.get(w) {
                return Some(format!("«{number}»"));
            }
            if let Some(number) = part.numbers.iter().find(|number| number.name == w) {
                return Some(format!("«{} {} {}»", number.doc, number.ty, number.value));
            }
            if let Some(o) = w.strip_prefix("outside.").and_then(|w| part.outside.get(w)) {
                return Some(format!("«{}»", o.of));
            }
            w.strip_prefix("through.").and_then(|w| part.virtuals.get(w)).map(|linked| format!("«{linked}»"))
        });
        let next = self.numbers.len();
        let number = *self.numbers.entry(text).or_insert(next);
        known.numbers.insert(name, Some(number));
        Some(number)
    }
}

/// The type of a function in Lean: its parameters, and what it gives.
pub type Signature = (&'static [&'static str], &'static str);

/// The files as one program. `owner` says whose a name of the linker is that no file has: nothing is left without anybody. `called` has the types of functions that only others call by their pointers, and
/// `asked_by_others` the virtual functions that only they call, by their names for the linker.
pub fn link(
    mut parts: Vec<Part>,
    owner: impl Fn(&str) -> Result<Whose>,
    called: &[Signature],
    asked_by_others: &[&str],
) -> Result<Whole> {
    let mut taken: BTreeSet<String> = OURS.iter().map(|name| name.to_string()).collect();
    // What the linker knows by name. The first file that has it gives it.
    let mut names: BTreeMap<String, String> = BTreeMap::new();
    let mut place_of: BTreeMap<Place, usize> = BTreeMap::new();
    let mut cells: Vec<Cell> = Vec::new();
    let mut codes: Vec<(String, String, Vec<&'static str>, &'static str)> = Vec::new();
    let mut code_of: HashMap<String, usize> = HashMap::new();
    let mut tables: Vec<String> = Vec::new();
    let mut table_of: HashMap<String, usize> = HashMap::new();
    let mut outside: BTreeMap<(String, String), Outside> = BTreeMap::new();
    let mut stopping: BTreeMap<(&'static str, String), Outside> = BTreeMap::new();
    let mut outside_of: HashMap<String, String> = HashMap::new();
    let mut numbers: Vec<Number> = Vec::new();
    let mut number_of: HashMap<(String, String, String), String> = HashMap::new();
    let mut handed: BTreeSet<String> = BTreeSet::new();
    let mut alike = Alike::default();
    let mut by_hand: HashMap<usize, String> = HashMap::new();
    for part in &parts {
        for of in part.functions.iter().filter_map(|f| part.linked.get(&f.name)) {
            names.entry(of.clone()).or_default();
        }
    }
    // Every name first, since a file can call what a later one has.
    let mut renamed: Vec<HashMap<String, String>> = Vec::new();
    let mut is_kept: Vec<Vec<bool>> = Vec::new();
    for part in &parts {
        let mut of: HashMap<String, String> = HashMap::new();
        let like = |name: &String| part.likes.get(name).unwrap_or(name).clone();
        let mut kept = Vec::new();
        let mut known_here = Known {
            functions: part.functions.iter().map(|f| (f.name.as_str(), f)).collect(),
            numbers: HashMap::new(),
        };
        for f in &part.functions {
            let linked = part.linked.get(&f.name);
            // What two files make of the same declaration has the same name and the same steps, but for the numbers in them.
            let own = linked.map(|linked| names.get_mut(linked).expect("each of them has one"));
            match own {
                Some(known) if !known.is_empty() => {
                    of.insert(f.name.clone(), known.clone());
                    kept.push(false);
                }
                Some(known) => {
                    *known = free(&mut taken, &like(&f.name));
                    of.insert(f.name.clone(), known.clone());
                    kept.push(true);
                }
                None => {
                    // One by hand that is filled in the same way is the same one.
                    let number = alike.number(part, &mut known_here, &f.name);
                    match number.and_then(|number| by_hand.get(&number)) {
                        Some(known) => {
                            of.insert(f.name.clone(), known.clone());
                            kept.push(false);
                        }
                        None => {
                            let name = free(&mut taken, &like(&f.name));
                            of.insert(f.name.clone(), name.clone());
                            number.map(|number| by_hand.insert(number, name));
                            kept.push(true);
                        }
                    }
                }
            }
        }
        handed.extend(part.handed.iter().filter_map(|name| of.get(name).cloned()));
        renamed.push(of);
        is_kept.push(kept);
    }
    for (part, of) in parts.iter().zip(&mut renamed) {
        for number in &part.numbers {
            let key = (number.doc.clone(), number.ty.clone(), number.value.clone());
            let name = number_of.entry(key).or_insert_with(|| {
                let name = free(&mut taken, part.likes.get(&number.name).unwrap_or(&number.name));
                numbers.push(Number { name: name.clone(), ..number.clone() });
                name
            });
            of.insert(number.name.clone(), name.clone());
        }
        for (name, o) in &part.outside {
            let as_word = format!("outside.{name}");
            if let Some(own) = names.get(&o.of) {
                of.insert(as_word, own.clone());
                continue;
            }
            if o.is_variable
                && let Some(own) = is_defined(&parts, &o.of)
            {
                let _ = own;
                of.insert(as_word, format!("({})", place_text(&o.of)));
                continue;
            }
            let own = match outside_of.get(&o.of) {
                Some(own) => own.clone(),
                None => {
                    let whose = owner(&o.of).with_context(|| format!("`{}` in {}", o.whole, part.file))?;
                    let like = part.likes.get(name).unwrap_or(name);
                    let why = if whose == Whose::Refused { REFUSED } else { NOBODY };
                    let own = match whose {
                        Whose::Of(whose) => {
                            let name =
                                nobodys(like, |name| outside.contains_key(&(whose.clone(), name.into())));
                            outside.insert((whose.clone(), name.clone()), o.clone());
                            format!("outside.{whose}.{name}")
                        }
                        Whose::Refused | Whose::Nobody => {
                            let name = nobodys(like, |name| stopping.contains_key(&(why, name.into())));
                            stopping.insert((why, name.clone()), o.clone());
                            format!("{why}.{name}")
                        }
                    };
                    outside_of.insert(o.of.clone(), own.clone());
                    own
                }
            };
            of.insert(as_word, own);
        }
        for (name, linked) in &part.virtuals {
            of.insert(format!("through.{name}"), format!("through.{}", virtual_named(linked)));
        }
    }
    // The numbers.
    let mut maps: Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> = Vec::new();
    for (part, of) in parts.iter().zip(&renamed) {
        let mut to = Vec::new();
        for cell in &part.cells {
            let next = cells.len();
            let i = *place_of.entry(cell.place.clone()).or_insert(next);
            if i == next {
                cells.push(Cell {
                    text: String::new(),
                    before: String::new(),
                    is_empty: true,
                    ..cell.clone()
                });
            }
            to.push(i);
        }
        let mut code = Vec::new();
        for target in &part.pointed {
            let name = of.get(&target.name).unwrap_or(&target.name).clone();
            let next = codes.len();
            let i = *code_of.entry(name.clone()).or_insert(next);
            if i == next {
                codes.push((target.of.clone(), name, target.types.clone(), target.ret));
            }
            code.push(i);
        }
        let mut table = Vec::new();
        for own in &part.tables {
            let next = tables.len();
            let i = *table_of.entry(own.clone()).or_insert(next);
            if i == next {
                tables.push(own.clone());
            }
            table.push(i);
        }
        maps.push((to, code, table));
    }
    // The tables have the numbers behind the functions.
    let first_table = codes.len();
    for (_, _, table) in &mut maps {
        table.iter_mut().for_each(|i| *i += first_table);
    }
    let places: HashMap<String, usize> = place_of
        .iter()
        .filter_map(|(place, i)| match place {
            Place::Variable(name) => Some((name.clone(), *i)),
            _ => None,
        })
        .collect();
    let mut functions = Vec::new();
    let mut by_pointer: BTreeMap<String, (Vec<&'static str>, &'static str)> =
        called.iter().map(|(types, ret)| (by_pointer_named(types, ret), (types.to_vec(), *ret))).collect();
    let mut arms: BTreeMap<String, (ArmOf, BTreeMap<usize, Vec<Step>>)> = BTreeMap::new();
    let mut begun: Vec<String> = Vec::new();
    let mut asked: BTreeSet<String> = BTreeSet::new();
    // The functions whose names have no point in them, as all of C: a variable of another file can be called so, too, where that file never heard of the function.
    let plain: BTreeSet<String> =
        (renamed.iter().flat_map(|of| of.values())).filter(|name| !name.contains('.')).cloned().collect();
    // Every text of every file gets the names and the numbers of the program: each file by itself, and then they come together in their order.
    let own: Vec<Mutex<Part>> = std::mem::take(&mut parts).into_iter().map(Mutex::new).collect();
    let numbered: Vec<usize> = (0..own.len()).collect();
    let parts: Vec<Part> = in_parallel(&numbered, |k| {
        let k = *k;
        let mut part = own[k].lock().expect("no thread panicked");
        let (to, code, table) = &maps[k];
        let of = &renamed[k];
        let text = |t: String| -> String {
            // The definitions of long lists are named by the numbers of their cells.
            let named = changed(&t, &|w| {
                of.get(w).cloned().or_else(|| {
                    let (of_cell, rest) = w.strip_prefix("data_")?.split_once('_')?;
                    Some(format!("data_{}_{rest}", to.get(of_cell.parse::<usize>().ok()?)?))
                })
            });
            let known = renumbered(&named, to, code, table);
            placed(&known, &places)
        };
        let functions = std::mem::take(&mut part.functions).into_iter().zip(&is_kept[k]);
        let functions = functions.filter(|(_, kept)| **kept).map(|(f, _)| {
            let others = f.hiding(&|x| plain.contains(x));
            let params = f.params.into_iter().map(|(x, t)| (others.get(&x).cloned().unwrap_or(x), t));
            let params = params.collect();
            let steps = if others.is_empty() { f.steps } else { with_variables(f.steps, &others) };
            Function {
                name: of[&f.name].clone(),
                ret: f.ret,
                steps: steps_changed(steps, &text),
                ..f_head(f.of, f.place, params)
            }
        });
        let functions = functions.collect();
        let cells = std::mem::take(&mut part.cells).into_iter();
        let cells =
            cells.map(|cell| Cell { text: text(cell.text), before: text(cell.before), ..cell }).collect();
        let arms = std::mem::take(&mut part.arms).into_iter();
        let arms = arms.map(|arm| ArmOf {
            at: text(arm.at),
            table: arm.table.map(|(i, steps)| (i, steps_changed(steps, &text))),
            ..arm
        });
        let arms = arms.collect();
        Part {
            functions,
            cells,
            arms,
            file: std::mem::take(&mut part.file),
            by_pointer: std::mem::take(&mut part.by_pointer),
            virtuals: std::mem::take(&mut part.virtuals),
            begun: std::mem::take(&mut part.begun),
            ..Part::default()
        }
    });
    for (k, mut part) in parts.into_iter().enumerate() {
        let (to, _, table) = &maps[k];
        let of = &renamed[k];
        functions.append(&mut part.functions);
        for (i, cell) in std::mem::take(&mut part.cells).into_iter().enumerate() {
            let own = &mut cells[to[i]];
            if own.text.is_empty() || own.is_empty && !cell.is_empty {
                *own = cell;
            }
        }
        by_pointer.extend(std::mem::take(&mut part.by_pointer));
        for arm in std::mem::take(&mut part.arms) {
            let (own, all) = arms.entry(arm.of.clone()).or_insert_with(|| {
                let head = ArmOf {
                    at: arm.at.clone(),
                    table: None,
                    of: arm.of.clone(),
                    whole: arm.whole.clone(),
                    declared: arm.declared.clone(),
                    params: arm.params.clone(),
                    ret: arm.ret,
                };
                (head, BTreeMap::new())
            });
            ensure!(
                own.params.iter().map(|p| p.1).eq(arm.params.iter().map(|p| p.1)) && own.ret == arm.ret,
                "`{}` is called in two ways, in {} too: {:?} {}, {:?} {}",
                arm.whole,
                part.file,
                own.params,
                own.ret,
                arm.params,
                arm.ret
            );
            if let Some((i, steps)) = arm.table {
                all.entry(table[i]).or_insert(steps);
            }
        }
        for name in &part.begun {
            let name = &of[name];
            // A variable of a template or `inline` begins once.
            if !begun.contains(name) {
                begun.push(name.clone());
            }
        }
        asked.extend(std::mem::take(&mut part.virtuals).into_values());
    }
    asked.extend(asked_by_others.iter().map(|of| of.to_string()));
    let mut throughs: BTreeMap<String, (Vec<String>, String)> = BTreeMap::new();
    for of in &asked {
        let (head, all) = arms.remove(of).with_context(|| format!("what `{of}` does for an object"))?;
        let name = virtual_named(of);
        let mut steps = vec![Step::Bind(
            "t0".to_string(),
            "Ptr".to_string(),
            format!("load Ptr {}", super::body::paren(&head.at)),
        )];
        // Classes with the same function in the same place of an object have one arm.
        let mut same: Vec<(Vec<String>, Vec<Step>)> = Vec::new();
        for (i, arm) in all {
            let is_it = format!("t0 == Ptr.code {i}");
            match same.iter_mut().find(|own| own.1 == arm) {
                Some(own) => own.0.push(is_it),
                None => same.push((vec![is_it], arm)),
            }
        }
        for (which, arm) in same {
            steps.push(Step::If(which.join(" || "), arm, vec![]));
        }
        // An object without a table of the program is one that V8 made, where the class is V8's.
        if head.whole.starts_with("v8::") {
            let like: Vec<String> = head.whole.split("::").map(word).collect();
            let like = like.join("_").replace('~', "end_");
            let own = nobodys(&like, |name| outside.contains_key(&(V8.to_string(), name.to_string())));
            let args: String = head.params.iter().map(|p| format!(" {}", p.0)).collect();
            steps.push(Step::Return(format!("(← outside.{V8}.{own}{args})")));
            outside.insert(
                (V8.to_string(), own),
                Outside {
                    is_variable: false,
                    is_variadic: false,
                    of: of.clone(),
                    whole: head.whole.clone(),
                    declared: head.declared.clone(),
                    types: head.params.iter().map(|p| p.1).collect(),
                    ret: head.ret,
                },
            );
        } else {
            steps.push(Step::Stop(NONE_OF_ITS_OWN.to_string()));
        }
        throughs.insert(
            name.clone(),
            (head.params.iter().map(|p| p.1.to_string()).collect(), head.ret.to_string()),
        );
        functions.push(Function {
            name: format!("called.{name}"),
            of: format!("a virtual call of `{}`", head.whole),
            place: "made here".to_string(),
            params: head.params.iter().map(|(x, t)| (x.clone(), t.to_string())).collect(),
            ret: head.ret.to_string(),
            steps,
        });
    }
    for (name, (types, ret)) in by_pointer {
        let mut params = vec![("f".to_string(), "Ptr".to_string())];
        params.extend(types.iter().enumerate().map(|(i, t)| (format!("a{i}"), t.to_string())));
        let args: String = (0..types.len()).map(|i| format!(" a{i}")).collect();
        let mut steps = vec![];
        for (i, (_, g, own, gives)) in codes.iter().enumerate() {
            if *own == types && *gives == ret {
                let arm = vec![Step::Return(format!("(← {g}{args})"))];
                steps.push(Step::If(format!("f == Ptr.code {i}"), arm, vec![]));
            }
        }
        // The function of somebody else: what it does is up to them.
        outside.insert(
            (GIVEN.to_string(), name.clone()),
            Outside {
                is_variable: false,
                is_variadic: false,
                of: String::new(),
                whole: "a function that others gave".to_string(),
                declared: String::new(),
                types: std::iter::once("Ptr").chain(types.iter().copied()).collect(),
                ret,
            },
        );
        steps.push(Step::If(
            "f == Ptr.null".to_string(),
            vec![Step::Do("undefined \"a call of null\"".to_string())],
            vec![],
        ));
        steps.push(Step::Return(format!("(← outside.{GIVEN}.{name} f{args})")));
        throughs.insert(name.clone(), (params.iter().map(|p| p.1.clone()).collect(), ret.to_string()));
        functions.push(Function {
            name: format!("called.{name}"),
            of: "a call through a pointer".to_string(),
            place: "made here".to_string(),
            params,
            ret: ret.to_string(),
            steps,
        });
    }
    let functions = circles::cut_in(&mut throughs, &handed, pieces::of(functions));
    let whole = Whole { functions, numbers, outside, stopping, throughs, cells, begun, names };
    whole.check()?;
    Ok(whole)
}

/// The functions that others give, which a pointer leads to.
pub const GIVEN: &str = "given";

/// Whose the objects of V8's classes are that no function of the program made.
const V8: &str = "v8";

/// In front of the name of a function that is refused (spec 021 FR21), and of one that nobody calls: what either does is to stop.
const REFUSED: &str = "refused";
const NOBODY: &str = "nobody";

/// The name of a call by a pointer to a function of this type.
pub fn by_pointer_named(types: &[&str], ret: &str) -> String {
    format!("byPointer_{}_{ret}", types.join("_"))
}

/// The first name of these that nobody has: `f`, `f_2`, `f_3`.
fn nobodys(like: &str, is_taken: impl Fn(&str) -> bool) -> String {
    let all = std::iter::once(like.to_string()).chain((2..).map(|n| format!("{like}_{n}")));
    all.into_iter().find(|name| !is_taken(name)).expect("there is always one more")
}

/// The names that the modules have beside those of C++.
const OURS: &[&str] = &["variables", "begin_", "calls", "decided", "deep", "never", "through", "outside"];

fn f_head(of: String, place: String, params: Vec<(String, String)>) -> Function {
    Function { name: String::new(), of, place, params, ret: String::new(), steps: vec![] }
}

/// Whether a text has numbers in it that only its file knows.
fn has_numbers(text: &str) -> bool {
    ["Ptr.to ", "Ptr.code ", "Ptr.table "].iter().any(|w| text.contains(w))
}

/// The name of a virtual call by the linker's name of the function that is called.
fn virtual_named(linked: &str) -> String {
    format!("virtual_{}", word(&linked.replace(['.', '$'], "_")))
}

/// A variable of another file, where nobody knows its number yet.
fn place_text(linked: &str) -> String {
    format!("«{linked}»")
}

fn placed(text: &str, places: &HashMap<String, usize>) -> String {
    let mut out = String::new();
    for (i, part) in text.split('«').enumerate() {
        match part.split_once('»').filter(|_| i > 0) {
            Some((name, rest)) => {
                match places.get(name) {
                    Some(n) => write!(out, "pure (Ptr.to {n} 0)").expect("a text takes everything"),
                    None => write!(out, "missing \"the variable {name}\"").expect("a text takes everything"),
                }
                out += rest;
            }
            None => out += part,
        }
    }
    out
}

/// Whether one of the files has a variable of this name with a value.
fn is_defined(parts: &[Part], linked: &str) -> Option<usize> {
    parts.iter().position(|part| {
        part.cells.iter().any(|cell| matches!(&cell.place, Place::Variable(name) if name == linked))
    })
}

impl Whole {
    /// Every name that a function uses is there once.
    fn check(&self) -> Result<()> {
        let mut seen = BTreeSet::new();
        for f in &self.functions {
            ensure!(seen.insert(&f.name), "two functions are called `{}`", f.name);
        }
        for f in &self.functions {
            if let Some((_, behind)) = f.text().split_once("Ptr.table ") {
                bail!("`{}` has a table without a number: {}", f.name, behind.lines().next().unwrap_or(""));
            }
        }
        Ok(())
    }

    /// The calls of functions without a namespace that a test asks for: `virtual_calls 2 = 7` on a line of its own, with numbers of 32 bits, and what the compiled program gives.
    fn calls(&self, all: &str) -> Result<String> {
        let asks = lean::asking(&self.functions);
        let mut out = String::from(
            "/-- The calls, each with what the compiled program gives. -/\ndef calls (outside : Outside) : List (String × M String × String) := let through := through outside; [\n",
        );
        for (i, line) in all.lines().filter(|l| !l.trim().is_empty()).enumerate() {
            let (call, wanted) = line.split_once(" = ").unwrap_or((line, ""));
            let mut words = call.split_whitespace();
            let own = words.next().context("a call")?;
            let args: String = words.map(|w| format!(" ({w} : Int32)")).collect();
            // A name of C++ without a namespace is a length and the word: `_Z9variablesv`.
            let start = format!("_Z{}{own}", own.len());
            let mut found = self.names.iter().filter(|(of, _)| of.starts_with(&start)).map(|(_, name)| name);
            let own = found.next().with_context(|| format!("nobody has `{own}`"))?;
            writeln!(
                out,
                "  {}({call:?}, do return shown (← {own}{}{args}), {:?})",
                if i == 0 { "" } else { ", " },
                asks.given(own),
                super::forms::wanted(wanted)
            )?;
        }
        out += "]\n";
        Ok(out)
    }

    /// Everything in the program that stops because nobody has said yet what it does: the function, by what it is in C++ and by its place, and why. It goes by what is written, so nothing can be left out.
    pub fn stops(&self) -> Vec<(&Function, String)> {
        let of = |f: &Function| -> Vec<String> {
            let text = f.text();
            let found = text.split("missing \"").skip(1);
            found.map(|rest| rest.split('"').next().unwrap_or(rest).to_string()).collect()
        };
        let all = in_parallel(&self.functions, of);
        let own = self.functions.iter().zip(all);
        own.flat_map(|(f, whys)| whys.into_iter().map(move |why| (f, why))).collect()
    }

    /// Of each function whether the program comes to it: from `main`, from what is done before that, or from a call that an object or a pointer decides. The others are for somebody who isn't in the program, such as what
    /// c-ares gets to call back.
    pub fn is_called(&self) -> Vec<bool> {
        let calls = lean::calls_of(&self.functions);
        let is_first = |f: &Function| {
            f.name.starts_with("called.")
                || self.names.get("main") == Some(&f.name)
                || self.begun.contains(&f.name)
        };
        let mut left: Vec<usize> =
            (0..self.functions.len()).filter(|i| is_first(&self.functions[*i])).collect();
        let mut is_called = vec![false; self.functions.len()];
        left.iter().for_each(|i| is_called[*i] = true);
        while let Some(i) = left.pop() {
            for j in &calls[i] {
                if !std::mem::replace(&mut is_called[*j], true) {
                    left.push(*j);
                }
            }
        }
        is_called
    }

    /// How many circles there are, and the largest of them.
    pub fn circles(&self) -> (usize, usize) {
        let calls = lean::calls_of(&self.functions);
        let all = components(&calls);
        let circles = all.iter().filter(|g| g.len() > 1 || calls[g[0]].contains(&g[0]));
        (circles.clone().count(), circles.map(Vec::len).max().unwrap_or(0))
    }

    /// The modules in a namespace, by their paths in its directory.
    pub fn modules(
        self,
        namespace: &str,
        name_of: impl Fn(&str) -> String,
    ) -> Result<BTreeMap<String, String>> {
        let of_a_module = |m: Module| {
            let imports: String = match m.imports[..] {
                [] => "import Node.Cpp.Std.All\n".to_string(),
                _ => m.imports.iter().map(|i| format!("import {namespace}.{i}\n")).collect(),
            };
            let text = format!(
                "-- Generated by `cargo xtask gen` from Node's source. Do not edit.\n{imports}\n/-! {} -/\n\n{SETTINGS}\n\nnamespace {namespace}\n\nopen Node.Cpp\n\nvariable [Surroundings]\n\n{}\n\nend {namespace}\n",
                m.doc,
                m.text.trim_end()
            );
            (format!("{}.lean", m.name), text)
        };
        Ok(self.parts(name_of, LONGEST)?.into_iter().map(of_a_module).collect())
    }

    /// All of it as the text of one module behind its `namespace`, for tests.
    pub fn text(self) -> Result<String> {
        let parts = self.parts(|_| String::new(), usize::MAX)?;
        Ok(parts.into_iter().map(|m| m.text.trim_end().to_string() + "\n\n").collect())
    }

    /// The same with calls and what they have to give.
    pub fn in_one(self, calls: &str) -> Result<String> {
        let calls = self.calls(calls)?;
        Ok(self.text()? + &calls)
    }

    /// The call of a function without parameters, by the linker's name of it, where `outside` and `through` are there.
    pub fn call(&self, linked: &str) -> Option<String> {
        let own = self.names.get(linked)?;
        Some(format!("{own}{}", lean::asking(&self.functions).given(own)))
    }

    /// What the modules have, each behind those that it imports.
    fn parts(self, name_of: impl Fn(&str) -> String, most: usize) -> Result<Vec<Module>> {
        let mut out = Vec::new();
        let mut types = String::new();
        for n in &self.numbers {
            writeln!(
                types,
                "/-- {} -/\n@[simp] abbrev {} : {} := {}\n",
                n.doc.replace("-/", "- /"),
                n.name,
                n.ty,
                n.value
            )?;
        }
        out.push(Module {
            name: "Numbers".to_string(),
            imports: vec![],
            doc: "How large the classes of Node's C++ are, where their fields are, and the names of its numbers (spec 021 FR25).",
            text: types,
        });
        out.push(Module {
            name: "Others".to_string(),
            imports: vec!["Numbers".to_string()],
            doc: "What Node's C++ calls of others, and the calls that a pointer or an object decides (spec 021 FR25).",
            text: self.of_others()?,
        });
        let variables = self.variables()?;
        let imports = match variables.len() {
            1 => vec!["Numbers".to_string()],
            n => (1..n).map(|k| format!("Variables{k}")).collect(),
        };
        let last = variables.len() - 1;
        for (k, text) in variables.into_iter().enumerate() {
            let (name, imports) = match k == last {
                true => ("Variables".to_string(), imports.clone()),
                false => (format!("Variables{}", k + 1), vec!["Numbers".to_string()]),
            };
            let doc = "The variables, tables and texts of Node's C++, as they are before anything runs (spec 021 FR25).";
            out.push(Module { name, imports, doc, text });
        }
        let asks = lean::asking(&self.functions);
        let mut last = Vec::new();
        for (name, mut imports, text) in lean::modules(self.functions, &name_of, most) {
            if imports.is_empty() {
                imports.push("Others".to_string());
            }
            last.push(name.clone());
            out.push(Module {
                name,
                imports,
                doc: "Node's C++, function by function (spec 021 FR25).",
                text,
            });
        }
        // The memory that a program begins with is a part of it.
        last.push("Variables".to_string());
        let mut begin = decided(&self.throughs, &asks);
        writeln!(
            begin,
            "/-- What is done before `main`. -/\ndef begin_ (outside : Outside) : M Unit := do\n  let through := through outside"
        )?;
        for f in &self.begun {
            writeln!(begin, "  {f}{}", asks.given(f))?;
        }
        writeln!(begin, "  pure ()")?;
        out.push(Module {
            name: "All".to_string(),
            imports: last,
            doc: "All of Node's C++, the calls that a pointer or an object decides, and what is done before `main` (spec 021 FR25).",
            text: begin,
        });
        Ok(out)
    }

    /// The structures of what comes from outside, one for each owner, and of the calls that are decided while the program runs.
    fn of_others(&self) -> Result<String> {
        let mut out = String::new();
        let mut whose: BTreeMap<&str, Vec<(&String, &Outside)>> = BTreeMap::new();
        for ((of, name), o) in &self.outside {
            whose.entry(of).or_default().push((name, o));
        }
        for (of, all) in &whose {
            writeln!(
                out,
                "/-- What is called here and stands elsewhere, of `{of}`. -/\nstructure {} where",
                structure_of(of)
            )?;
            for (name, o) in all {
                let types: String = o.types.iter().map(|t| format!("{t} → ")).collect();
                writeln!(out, "  /-- `{}` -/\n  {name} : {types}M {}", o.whole.replace("-/", "- /"), o.ret)?;
            }
            out.push('\n');
        }
        for ((why, name), o) in &self.stopping {
            let whole = o.whole.replace("-/", "- /");
            let types: String = o.types.iter().map(|t| format!("{t} → ")).collect();
            let args = if o.types.is_empty() {
                String::new()
            } else {
                format!("fun{} => ", " _".repeat(o.types.len()))
            };
            let stop = match *why {
                REFUSED => format!("unsupported {:?}", ascii(&o.whole)),
                _ => format!("missing {:?}", ascii(&format!("`{}`, which nobody uses", o.whole))),
            };
            writeln!(out, "/-- `{whole}` -/\ndef {why}.{name} : {types}M {} := {args}{stop}\n", o.ret)?;
        }
        writeln!(
            out,
            "/-- What is called here and stands elsewhere, by whose it is. -/\nstructure Outside where"
        )?;
        for of in whose.keys() {
            writeln!(out, "  {of} : {}", structure_of(of))?;
        }
        writeln!(out, "\n/-- The calls that a pointer or an object decides. -/\nstructure Through where")?;
        for (name, (types, ret)) in &self.throughs {
            let all: String = types.iter().map(|t| format!("{t} → ")).collect();
            writeln!(out, "  {name} : {all}M {ret}")?;
        }
        Ok(out)
    }

    /// The memory in some texts, each with a few lists of places, for one list of all is too much for a compiler; and in the last one the whole of it.
    fn variables(&self) -> Result<Vec<String>> {
        let (mut out, mut text, mut lists) = (Vec::new(), String::new(), Vec::new());
        for (k, some) in self.cells.chunks(CELLS).enumerate() {
            let first = k * CELLS;
            let mut list = format!("/-- The places from {first} on. -/\ndef cells_{k} : List Object := [\n");
            for (i, cell) in some.iter().enumerate() {
                text += &cell.before;
                let own = if cell.text.len() > 200 {
                    writeln!(
                        text,
                        "/-- {} -/\ndef data_{} : Object := {}\n",
                        cell.of.replace("-/", "- /"),
                        first + i,
                        cell.text
                    )?;
                    format!("data_{}", first + i)
                } else {
                    cell.text.clone()
                };
                writeln!(list, "  {own}{}", if i + 1 == some.len() { "]" } else { "," })?;
            }
            text += &list;
            text.push('\n');
            lists.push(format!("cells_{k}"));
            if text.len() > OF_A_MODULE || first + some.len() == self.cells.len() {
                out.push(std::mem::take(&mut text));
            }
        }
        out.push(format!(
            "/-- The variables of the program, and its texts. -/\ndef variables : Store := (List.flatten [{}]).toArray\n",
            lists.join(", ")
        ));
        Ok(out)
    }
}

/// A module without what stands around it: its name, and those that it imports by theirs.
struct Module {
    name: String,
    imports: Vec<String>,
    doc: &'static str,
    text: String,
}

/// Nobody reads what a program writes for the marks of a linter, and a list of many places is deep.
const SETTINGS: &str = "set_option linter.all false\nset_option maxRecDepth 100000";

/// How many places of the memory are in a list, and how long a module with such lists gets.
const CELLS: usize = 200;
const OF_A_MODULE: usize = 200_000;

/// How long the functions of a module are: Lean takes 25 s for a million bytes, and all that need the module wait for it.
const LONGEST: usize = 60_000;

/// The structure with what belongs to somebody: `OutsideV8`.
fn structure_of(whose: &str) -> String {
    format!("Outside{}{}", whose[..1].to_uppercase(), &whose[1..])
}

/// The module of a file: `Src.Crypto.CryptoUtilHeader` for `src/crypto/crypto_util.h`, and `Library.…` for a header of others.
pub fn module_of(file: &str) -> String {
    if file.is_empty() {
        return "Decided".to_string();
    }
    let (path, ending) = file.rsplit_once('.').unwrap_or((file, ""));
    let words: Vec<String> = path
        .split('/')
        .map(|part| {
            let words = part.split(|c: char| !c.is_ascii_alphanumeric()).filter(|w| !w.is_empty());
            words.map(|w| w[..1].to_uppercase() + &w[1..]).collect::<String>()
        })
        .filter(|w: &String| !w.is_empty())
        .map(|w| if w.starts_with(|c: char| c.is_ascii_digit()) { format!("N{w}") } else { w })
        .collect();
    let is_node = file.starts_with("src/") || file.starts_with("deps/");
    let name = words.join("");
    let name = if ending == "h" { format!("{name}Header") } else { name };
    if is_node { name } else { format!("Library{name}") }
}

/// How many calls that a pointer or an object decides can stand one in the other.
const DEEPEST: u64 = 1 << 40;

/// What these calls do, with the same for the calls in them.
fn decided(throughs: &BTreeMap<String, (Vec<String>, String)>, asks: &lean::Asks) -> String {
    let mut out = String::from("/-- One that is too deep never ends. -/\ndef never : Through where\n");
    for (name, (types, _)) in throughs {
        writeln!(out, "  {name}{} := stop .forever", " _".repeat(types.len()))
            .expect("a text takes everything");
    }
    out += "\n/-- What they do, with the same for the calls in them. -/\ndef decided (outside : Outside) (through : Thunk Through) : Through where\n";
    for (name, (types, _)) in throughs {
        let args: String = (0..types.len()).map(|i| format!(" a{i}")).collect();
        let given = asks.given(&format!("called.{name}")).replace(" through", " through.get");
        writeln!(out, "  {name}{args} := called.{name}{given}{args}").expect("a text takes everything");
    }
    write!(
        out,
        "\n/-- The calls with so many of them one in the other. -/\ndef deep (outside : Outside) : Nat → Thunk Through\n  | 0 => Thunk.pure never\n  | n + 1 => Thunk.mk fun _ => decided outside (deep outside n)\n\ndef through (outside : Outside) : Through := (deep outside {DEEPEST}).get\n\n"
    )
    .expect("a text takes everything");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR25, spec 006 FR17: the program comes to what `main` calls, to what is done before it, and to what a pointer or an object can lead to. What only calls others is called by nobody.
    #[test]
    fn what_nothing_comes_to_is_told() {
        let function = |name: &str, calls: &[&str]| Function {
            name: name.to_string(),
            steps: calls.iter().map(|call| Step::Do(format!("{call} a"))).collect(),
            ..f_head(name.to_string(), "src/a.cc:1".to_string(), vec![])
        };
        let all = [
            function("main", &["node.start"]),
            function("node.start", &["node.run"]),
            function("node.run", &[]),
            function("before", &["node.table"]),
            function("node.table", &[]),
            function("called.byPointer", &["node.callback"]),
            function("node.callback", &[]),
            function("node.forNobody", &["node.run", "node.alone"]),
            function("node.alone", &[]),
        ];
        let whole = Whole {
            functions: all.to_vec(),
            numbers: vec![],
            outside: BTreeMap::new(),
            stopping: BTreeMap::new(),
            throughs: BTreeMap::new(),
            cells: vec![],
            begun: vec!["before".to_string()],
            names: BTreeMap::from([("main".to_string(), "main".to_string())]),
        };
        let is_called = whole.is_called();
        let left: Vec<&str> =
            all.iter().zip(is_called).filter(|(_, is)| !is).map(|(f, _)| f.name.as_str()).collect();
        assert_eq!(left, ["node.forNobody", "node.alone"]);
    }
}
