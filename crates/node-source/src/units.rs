//! The units of Node's C++ (spec 004 FR25, spec 021 FR1): each function that a program can call through `lib/`, each value that C++ makes while Node
//! starts, and for each object that has constants all of them together, for these are generated.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context, Result};
use units::{Kind, Unit, read_line};

use crate::bindings::{Callback, Content, Id, Member, Val};
use crate::config::{LIBRARIES, REFUSED_FUNCTIONS};
use crate::functions::Program;
use crate::js::Asked;
use crate::list::{ASKED_FOR, List, REFUSED, What, callback, within};
use crate::token::Place;
use crate::{config, files};

/// What a function of C or C++ waits for before it is Lean.
const NOT_MADE: &str = "its steps from clang's tree";

/// What one waits for that is Lean in the program of Node's own C++, which `lean-web-node` runs: somebody who reads the rules by which C++ becomes Lean (spec 006 FR15). Where nothing in the program comes to it, it waits
/// for whoever calls it, such as the functions that c-ares gets to call back. No build of everything has that program, so the list of these is written with it, and `cargo xtask callers --apart` holds the list to what
/// Lean says (spec 003 FR17, spec 006 FR17). A member of a binding waits for the same as its function: those that put it into its binding are in the program too.
const NOT_READ: &str = "a second reader";
const NOT_USED: &str = "a caller";

/// Where that program is, and in it the places of the functions that it has, and of those that nothing in it comes to, as `node-program` writes them.
const PROGRAM: &str = "lean/NodeProgram/Gen";
pub const PLACES: &str = "places.txt";
pub const UNCALLED: &str = "uncalled.txt";
/// The functions that come to something which stops with a name, for nobody has written it yet, as `cargo xtask callers --apart` finds them in what Lean's kernel has checked. None of them is done.
const STOPPING: &str = "lean/NodeHost/stopping.txt";
/// What that list calls a function that stops by itself.
const BY_ITSELF: &str = "node";

/// What is written by hand between that program and V8, and the functions of V8's headers that are there and not in the program: each with the function that it is or that alone calls it, as the comment on the Lean
/// names that.
const BY_HAND: &str = "lean/NodeHost/Hand/V8.lean";
pub const OF_HEADERS: &[(&str, &str)] = &[
    // A small number has a form of its own in V8's memory. Here each value has a number.
    ("deps/v8/include/v8-internal.h:1194", "v8::ReturnValue::Set"),
    ("deps/v8/include/v8-traced-handle.h:129", "v8::BasicTracedReference::Get"),
];

/// What everything else waits for.
const NOT_DEFINED: &str = "a definition in Lean";

/// The decisions that leave something out.
const REFUSED_BY: &str = "spec 021 DEC-7";
const REACHED_BY_NOBODY: &str = "spec 021 DEC-8";

/// The name of the text in `external.toml`.
pub const TEXT: &str = "node-source";

/// The constructor of every class whose objects only C++ fills: it does nothing with the new object.
pub const EMPTY: &str = "node::BaseObject::LazilyInitializedJSTemplateConstructor";

/// What it is called here, once for all of these classes.
pub const EMPTY_NAME: &str = "BaseObject";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Function,
    Constructor,
    Getter,
    Setter,
    /// What is asked instead of an object's own properties.
    Handler,
    /// A value that C++ makes.
    Made,
    /// An object's constants, and how many.
    Constants(usize),
}

/// Something that a program gets from C++.
#[derive(Clone, Debug)]
pub struct Item {
    /// `fs.open`, `fs.FileHandle.prototype.close`, `get process.title`
    pub name: String,
    pub sort: Sort,
    /// The binding that has it, where one has.
    pub binding: Option<String>,
    /// The function of C++ that does it.
    pub function: Option<Callback>,
    /// Where it is registered.
    pub place: Place,
    /// Where the function is that makes it, of a value that C++ makes: the one that puts it into its binding.
    pub by: Option<Place>,
    /// The class whose objects a function takes as its `this`.
    pub receiver: Option<String>,
    /// What `length` says of a function.
    pub length: i128,
    /// The member of its binding that it is, or is in.
    pub member: String,
}

struct Walk<'l> {
    list: &'l List,
    out: Vec<Item>,
    /// The binding that is walked.
    binding: Option<String>,
}

/// Everything that a program gets from C++, in the order of the bindings.
pub fn items(list: &List) -> Vec<Item> {
    let mut walk = Walk { list, out: vec![], binding: None };
    for binding in &list.bindings.bindings {
        walk.binding = Some(binding.name.clone());
        walk.members(&binding.name, &list.bindings.objects[binding.object].members, binding.place);
    }
    walk.binding = None;
    let empty =
        list.bindings.templates.iter().find_map(|t| t.constructor.as_ref().filter(|f| f.name == EMPTY));
    if let Some(f) = empty {
        walk.add(EMPTY_NAME.to_string(), Sort::Constructor, Some(f), f.place.unwrap_or_default(), EMPTY_NAME);
    }
    for (id, name) in list.classes_of_no_binding() {
        walk.class(name, id);
    }
    walk.out
}

impl Walk<'_> {
    fn add(&mut self, name: String, sort: Sort, function: Option<&Callback>, place: Place, member: &str) {
        let binding = self.binding.clone();
        self.out.push(Item {
            name,
            sort,
            binding,
            receiver: function.and_then(|f| f.receiver).map(|class| self.list.classes[class].clone()),
            function: function.cloned(),
            place,
            by: None,
            length: 0,
            member: member.to_string(),
        });
    }

    fn members(&mut self, holder: &str, members: &[Member], place: Place) {
        let mut constants = 0;
        for member in members {
            let key = member.key.show();
            let name = within(holder, &member.key);
            match self.list.what(member) {
                What::Function(f, length) => {
                    self.add(name, Sort::Function, Some(f), member.place, &key);
                    if let Some(last) = self.out.last_mut() {
                        last.length = length;
                    }
                }
                What::Class(id) => {
                    // A class that two bindings have is that of the first.
                    if self.list.classes[id] == name {
                        self.class(&name, id);
                    }
                }
                What::Object(o) => self.members(&name, &self.list.bindings.objects[o].members, member.place),
                What::Accessor(get, set) | What::Native(get, set) => {
                    if get.is_some() {
                        self.add(format!("get {name}"), Sort::Getter, get, member.place, &key);
                    }
                    if set.is_some() {
                        self.add(format!("set {name}"), Sort::Setter, set, member.place, &key);
                    }
                }
                What::Made => {
                    let made = match &member.content {
                        Content::Lazy(f) => callback(f),
                        Content::Value(Val::Object(o)) => self.list.bindings.objects[*o].made.as_ref(),
                        _ => None,
                    };
                    self.add(name, Sort::Made, made, member.place, &key);
                    if let Some(last) = self.out.last_mut() {
                        last.by = Some(member.by);
                    }
                }
                What::Number(_)
                | What::BigInt(_)
                | What::Text(_)
                | What::Symbol(_)
                | What::Bool(_)
                | What::Items(_) => constants += 1,
            }
        }
        if constants > 0 {
            self.add(format!("{holder}: constants"), Sort::Constants(constants), None, place, "");
        }
    }

    fn class(&mut self, name: &str, id: Id) {
        let class = &self.list.bindings.templates[id];
        if let Some(f) = class.constructor.as_ref().filter(|f| f.name != EMPTY) {
            self.add(
                name.to_string(),
                Sort::Constructor,
                Some(f),
                class.place,
                name.rsplit('.').next().unwrap_or(name),
            );
        }
        for (kind, f) in &class.handlers {
            self.add(format!("{name}: {kind}"), Sort::Handler, Some(f), class.place, name);
        }
        self.members(&format!("{name}.prototype"), &class.prototype, class.place);
        self.members(&format!("{name}.own"), &class.instance, class.place);
        self.members(name, &class.statics, class.place);
    }
}

impl Item {
    /// Whether it is there for something that is refused: by its binding, or by what its function does.
    pub fn is_refused(&self) -> bool {
        let of_binding = self.binding.as_deref().is_some_and(|b| REFUSED.contains(&b));
        let is_function =
            self.function.as_ref().is_some_and(|f| REFUSED_FUNCTIONS.contains(&f.name.as_str()));
        (of_binding || is_function) && !ASKED_FOR.contains(&&self.name[..])
    }

    /// Its unit, with the places of the functions that the program of Node's own C++ has.
    fn unit(&self, list: &List, there: &There) -> Unit {
        let of_function = self.function.as_ref().and_then(|f| f.place);
        let place = if self.sort == Sort::Made { self.by } else { of_function }.map(|place| list.show(place));
        let waits =
            place.and_then(|place| there.lacks(&place)).unwrap_or_else(|| vec![NOT_DEFINED.to_string()]);
        let (kind, waits) = match self.sort {
            Sort::Constants(_) => (Kind::Data, vec![]),
            Sort::Made => (Kind::Structure, waits),
            _ => (Kind::Algorithm, waits),
        };
        let excluded = (self.is_refused() && !waits.is_empty()).then(|| REFUSED_BY.to_string());
        Unit { text: TEXT.to_string(), unit: self.name.clone(), kind, waits, uses: vec![], excluded }
    }
}

/// The places of the functions that a program calls only for something that is refused.
pub fn refused(list: &List) -> BTreeSet<String> {
    let refused = items(list).into_iter().filter(Item::is_refused);
    refused.filter_map(|item| Some(list.show(item.function?.place?))).collect()
}

/// The functions that are Lean and that no build of everything has, by their places: those of Node's own program, and those of V8's headers that are written by hand.
pub struct There {
    all: BTreeSet<String>,
    /// Those of them that nothing comes to.
    uncalled: BTreeSet<String>,
    /// Those that call something of others which stops, each with whose that is.
    stopping: BTreeMap<String, BTreeSet<String>>,
}

impl There {
    pub fn read() -> Result<There> {
        let path = Path::new(BY_HAND);
        let text = if asked::is_file(path) { asked::read(path)? } else { String::new() };
        let has = |(_, name): &&(&str, &str)| text.contains(&format!("`{name}`"));
        let by_hand = OF_HEADERS.iter().filter(has).map(|(place, _)| place.to_string());
        let all = places_in(PLACES)?.into_iter().chain(by_hand).collect();
        let list = Path::new(STOPPING);
        let stopping = match asked::is_file(list) {
            true => stopping(&asked::read(list)?),
            false => BTreeMap::new(),
        };
        Ok(There { all, uncalled: places_in(UNCALLED)?, stopping })
    }

    /// What the function at a place waits for, when it is there.
    pub fn lacks(&self, place: &str) -> Option<Vec<String>> {
        if !self.all.contains(place) {
            return None;
        }
        Some(match self.stopping.get(place) {
            Some(owners) => owners.iter().map(waits_for).collect(),
            None if self.uncalled.contains(place) => vec![NOT_USED.to_string()],
            None => vec![NOT_READ.to_string()],
        })
    }
}

/// What a function waits for that comes to a stop of this owner.
fn waits_for(owner: &String) -> String {
    match owner == BY_ITSELF {
        true => "a part of C++ that it has".to_string(),
        false => format!("a function of {owner} that it calls"),
    }
}

/// The lines of that list, `src/env.cc:712: c v8`: a place, and whose the functions are that stop.
fn stopping(list: &str) -> BTreeMap<String, BTreeSet<String>> {
    let lines = list.lines().filter(|line| !line.starts_with('#')).filter_map(|line| line.split_once(": "));
    lines
        .map(|(place, owners)| (place.to_string(), owners.split(' ').map(str::to_string).collect()))
        .collect()
}

/// The places in a list beside the program of Node's own C++: `src/node_file.cc: 390 401`.
fn places_in(list: &str) -> Result<BTreeSet<String>> {
    let path = Path::new(PROGRAM).join(list);
    if !asked::is_file(&path) {
        return Ok(BTreeSet::new());
    }
    let text = asked::read(&path).with_context(|| format!("reading {}", path.display()))?;
    let lines = text.lines().filter(|line| !line.starts_with('#'));
    let of = |line: &str| -> Result<Vec<String>> {
        let (file, own) = line.split_once(": ").with_context(|| format!("{}: `{line}`", path.display()))?;
        Ok(own.split(' ').map(|at| format!("{file}:{at}")).collect())
    };
    Ok(lines.map(of).collect::<Result<Vec<_>>>()?.into_iter().flatten().collect())
}

/// The lines that `cargo xtask coverage` reads: a unit for each member of a binding, and one for each function that a program of Node reaches (`functions`), by its file and line and its
/// name there. A function of `config::LIBRARIES` is Lean that is made from it and held to its C; one of the program of Node's own C++ is made in the same way, and `there` says what it waits for; one of the others waits
/// for that, and one whose source is not compiled here for somebody to write it.
pub fn lines(list: &List, source: &Path, program: &Program, there: &There) -> Result<Vec<String>> {
    let reached = &program.functions;
    let mut files: BTreeMap<String, usize> = BTreeMap::new();
    let mut out = Vec::new();
    // What a member does, its function does: the member is one of the bindings' list.
    for item in items(list) {
        *files.entry(file_of(list, &item)?).or_default() += 1;
        out.push(item.unit(list, there).line()?);
    }
    let name_of =
        |place: &String| format!("{place} {}", reached[place].names.first().map_or("", String::as_str));
    for (place, function) in reached {
        let file = place.rsplit_once(':').map_or(&place[..], |(file, _)| file);
        *files.entry(function.file.clone()).or_default() += 1;
        let is_made = LIBRARIES.iter().any(|library| file.starts_with(&format!("{}/", library.folder)));
        let unit = Unit {
            text: TEXT.to_string(),
            unit: name_of(place),
            kind: Kind::Algorithm,
            waits: match () {
                () if is_made => vec![],
                () => there.lacks(place).unwrap_or_else(|| vec![NOT_MADE.to_string()]),
            },
            uses: function.uses.iter().map(name_of).collect(),
            excluded: function.is_refused.then(|| REFUSED_BY.to_string()),
        };
        out.push(unit.line()?);
    }
    for (name, (by, is_refused)) in &program.of_node {
        *files.entry(by.clone()).or_default() += 1;
        let unit = Unit {
            text: TEXT.to_string(),
            unit: name.clone(),
            kind: Kind::Algorithm,
            waits: vec![NOT_DEFINED.to_string()],
            uses: vec![],
            excluded: is_refused.then(|| REFUSED_BY.to_string()),
        };
        out.push(unit.line()?);
    }
    for name in files::with_ending(source, "src", ".cc")?.into_iter().filter(|n| !config::is_left_out(n)) {
        if files.contains_key(&name) {
            continue;
        }
        let unit = Unit {
            text: TEXT.to_string(),
            unit: name.clone(),
            kind: Kind::Definition,
            waits: vec![],
            uses: vec![],
            // It is of the inspector, or no program of Node reaches anything in it.
            excluded: Some(
                if config::is_compiled(&name) { REACHED_BY_NOBODY } else { REFUSED_BY }.to_string(),
            ),
        };
        out.push(unit.line()?);
        files.insert(name, 1);
    }
    out.push(read_line(TEXT, &files));
    Ok(out)
}

/// The file that a unit counts for: the one that registers it. For what a header registers it is the one that its function or its binding is in, or
/// the one that the header is of: `src/histogram.cc` for `src/histogram-inl.h`.
fn file_of(list: &List, item: &Item) -> Result<String> {
    let binding =
        list.bindings.bindings.iter().find(|b| Some(&b.name) == item.binding.as_ref()).map(|b| b.place);
    let places = [Some(item.place), item.function.as_ref().and_then(|f| f.place), binding];
    let names: Vec<&str> = places.into_iter().flatten().map(|place| list.files.name(place.file)).collect();
    if let Some(name) = names.iter().find(|name| name.ends_with(".cc")) {
        return Ok(name.to_string());
    }
    let header = names.first().with_context(|| format!("`{}` is nowhere", item.name))?;
    let stem = header.trim_end_matches(".h").trim_end_matches("-inl");
    Ok(format!("{stem}.cc"))
}

/// The numbers of the list, a line for each binding, with how many no file of `lib/` has the name of.
pub fn numbers(list: &List, asked: &Asked) -> Vec<String> {
    let mut rows: BTreeMap<String, [usize; 6]> = BTreeMap::new();
    for item in items(list) {
        let row = rows
            .entry(item.binding.clone().unwrap_or_else(|| "(classes of no binding)".to_string()))
            .or_default();
        match item.sort {
            Sort::Function => row[0] += 1,
            Sort::Constructor => row[1] += 1,
            Sort::Getter | Sort::Setter | Sort::Handler => row[2] += 1,
            Sort::Made => row[3] += 1,
            Sort::Constants(n) => row[4] += n,
        }
        // Of a member of a binding it is known who asks for it, of anything else only who has its name.
        let is_member =
            item.binding.as_ref().filter(|b| item.name.ends_with(&format!("{b}.{}", item.member)));
        let uses = is_member.map_or(0, |b| asked.uses(b, &item.member)) + asked.uses_name(&item.member);
        row[5] += usize::from(uses == 0 && !matches!(item.sort, Sort::Constants(_)));
    }
    let mut total = [0; 6];
    rows.values().for_each(|row| row.iter().zip(&mut total).for_each(|(n, t)| *t += n));
    let line = |name: &str, row: &[usize; 6]| {
        let [functions, classes, accessors, made, constants, unnamed] = row;
        format!(
            "{name}: {functions} functions, {classes} constructors, {accessors} getters and setters, {made} made values, {constants} constants; \
             no file of lib/ has the name of {unnamed}"
        )
    };
    rows.iter().map(|(name, row)| line(name, row)).chain(std::iter::once(line("all", &total))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR25 (spec 004 FR25, spec 006 FR17): a function that is Lean waits for what it calls and nobody has written, then for somebody who calls it, and for a second reader only when it has both.
    #[test]
    fn a_function_waits_for_what_it_calls() {
        let list = "# head: 1\nsrc/a.cc:3: c\nsrc/b.cc:1: c node openssl\n";
        let places = |all: &[&str]| all.iter().map(ToString::to_string).collect::<BTreeSet<_>>();
        let there = There {
            all: places(&["src/a.cc:3", "src/a.cc:9", "src/a.cc:12", "src/b.cc:1"]),
            uncalled: places(&["src/a.cc:12", "src/b.cc:1"]),
            stopping: stopping(list),
        };
        let of = |place: &str| there.lacks(place).map(|own| own.join(", "));
        assert_eq!(of("src/a.cc:3").as_deref(), Some("a function of c that it calls"));
        assert_eq!(of("src/a.cc:9").as_deref(), Some("a second reader"));
        assert_eq!(of("src/a.cc:12").as_deref(), Some("a caller"));
        let both =
            "a function of c that it calls, a part of C++ that it has, a function of openssl that it calls";
        assert_eq!(of("src/b.cc:1").as_deref(), Some(both));
        assert_eq!(of("src/c.cc:1"), None);
    }
}
