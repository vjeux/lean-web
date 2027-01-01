//! The list of what Node's own JavaScript gets from C++ (spec 021 FR1): every binding with every member, each with the name that it has here.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context, Result, ensure};

use crate::bindings::{Bindings, Callback, Content, Id, Key, Member, Names, Reader, Template, Val};
use crate::preprocess::Files;
use crate::source::Source;
use crate::token::{Place, Tok, Token};
use crate::typings::{self, Typings};
use crate::{config, files};

/// The bindings that are there for what is refused (spec 021 FR21, DEC-7): their members stop with their names.
pub const REFUSED: &[&str] = &["ffi", "inspector", "mksnapshot", "profiler", "report", "sea", "trace_events"];

/// The members of these bindings that `lib/` asks for in every program, also in one that wants nothing of what is refused.
pub const ASKED_FOR: &[&str] = &[
    "inspector.console",
    "inspector.consoleCall",
    "inspector.registerAsyncHook",
    "inspector.setConsoleExtensionInstaller",
    "mksnapshot.isBuildingSnapshotBuffer",
    "trace_events.getCategoryEnabledBuffer",
    "trace_events.isTraceCategoryEnabled",
    "trace_events.setTraceCategoryStateUpdateHandler",
    "trace_events.trace",
];

/// The bindings that Node gives only to its own JavaScript, so that nobody can look at them from outside.
pub const FOR_LIB_ONLY: &[&str] = &["internal_only_v8"];

pub struct List {
    pub files: Files,
    pub bindings: Bindings,
    /// The name of each class: `fs.FileHandle`, or `HandleWrap` for one that no binding has.
    pub classes: Vec<String>,
    pub typings: BTreeMap<String, Typings>,
    /// The symbols that C++ makes for every realm, by their descriptions, and those that no program sees.
    pub symbols: Vec<String>,
    pub private_symbols: Vec<String>,
}

/// The pairs of a list that is a macro: `V(address_string, "address")`.
fn pairs(tokens: &[Token]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for w in tokens.windows(5) {
        if let [_, open, Token { tok: Tok::Ident(name), .. }, comma, Token { tok: Tok::Str(text, _), .. }] = w
            && open.is("(")
            && comma.is(",")
        {
            out.push((name.to_string(), String::from_utf8_lossy(text).into_owned()));
        }
    }
    out
}

impl List {
    /// Reads the source.
    pub fn read(source: &Path) -> Result<List> {
        let (files, _, names, bindings) = List::sources(source)?;
        List::of(files, bindings, &names, source)
    }

    /// The files of the release with all that they declare, the names that the environment keeps, and the bindings.
    pub fn sources(source: &Path) -> Result<(Files, Source, Names, Bindings)> {
        let mut files_read = Files::default();
        let mut read = Source::default();
        let mut p = config::preprocessor(source, &mut files_read);
        for name in files::with_ending(source, "src", ".cc")?.iter().filter(|n| !config::is_left_out(n)) {
            let tokens = p.read(name).with_context(|| format!("reading {name}"))?;
            read.add(tokens);
        }
        let mut names = Names::default();
        names.strings.extend(pairs(&p.line("PER_ISOLATE_STRING_PROPERTIES(V)")));
        names.own.extend(pairs(&p.line("PER_ISOLATE_SYMBOL_PROPERTIES(V)")));
        names.private.extend(pairs(&p.line("PER_ISOLATE_PRIVATE_SYMBOL_PROPERTIES(V)")));
        ensure!(
            !names.strings.is_empty() && !names.own.is_empty() && !names.private.is_empty(),
            "`env_properties.h` has another form"
        );
        names.symbols.extend(names.own.iter().chain(&names.private).cloned());
        let unread: Vec<String> = read
            .unread
            .iter()
            .filter(|(place, _)| files_read.name(place.file).starts_with("src/"))
            .map(|(place, why)| format!("{}: {why}", files_read.show(*place)))
            .collect();
        ensure!(unread.is_empty(), "declarations that could not be read: {}", unread.join("; "));
        let bindings = Reader::new(&read, &names).read();
        let open: Vec<String> =
            bindings.open.iter().map(|(place, why)| format!("{}: {why}", files_read.show(*place))).collect();
        ensure!(open.is_empty(), "what is done to a binding and could not be followed: {}", open.join("; "));
        Ok((files_read, read, names, bindings))
    }

    /// The list of what the bindings have.
    pub fn of(files: Files, bindings: Bindings, names: &Names, source: &Path) -> Result<List> {
        let classes = class_names(&bindings, &files);
        let text = |pairs: &[(String, String)]| pairs.iter().map(|(_, text)| text.clone()).collect();
        Ok(List {
            files,
            classes,
            bindings,
            typings: typings::read(&source.join("typings/internalBinding"))?,
            symbols: text(&names.own),
            private_symbols: text(&names.private),
        })
    }
}

/// A name for each class: by the binding that has it, or its own.
fn class_names(bindings: &Bindings, files: &Files) -> Vec<String> {
    let mut names: Vec<Option<String>> = vec![None; bindings.templates.len()];
    for binding in &bindings.bindings {
        let object = &bindings.objects[binding.object];
        for member in &object.members {
            if let Content::Value(Val::Template(t)) = &member.content {
                names[*t].get_or_insert_with(|| format!("{}.{}", binding.name, member.key.show()));
            }
        }
    }
    let mut taken: BTreeSet<String> =
        names.iter().flatten().chain(bindings.bindings.iter().map(|b| &b.name)).cloned().collect();
    let mut out = Vec::new();
    for (name, template) in names.into_iter().zip(&bindings.templates) {
        let name = name.unwrap_or_else(|| {
            // `WasmStreamingObject::New` makes the objects of `WasmStreamingObject`.
            let of_constructor = || {
                let (class, _) = template.constructor.as_ref()?.name.rsplit_once("::")?;
                Some(class.rsplit("::").next().unwrap_or(class).to_string())
            };
            let own = template
                .name
                .clone()
                .or_else(of_constructor)
                .unwrap_or_else(|| format!("class at {}", files.show(template.place)));
            let is_new = |n: &String| !taken.contains(n);
            let others = std::iter::once(format!("class {own}")).chain((2..).map(|n| format!("{own} ({n})")));
            std::iter::once(own.clone()).chain(others).find(is_new).unwrap_or(own)
        });
        taken.insert(name.clone());
        out.push(name);
    }
    out
}

/// What a member is.
pub enum What<'l> {
    /// A function that C++ does, and its `length`.
    Function(&'l Callback, i128),
    Class(Id),
    Number(f64),
    BigInt(i128),
    Text(&'l str),
    Symbol(&'l str),
    Bool(bool),
    Object(Id),
    Items(Vec<&'l Val>),
    /// The functions that are called when it is read and written.
    Accessor(Option<&'l Callback>, Option<&'l Callback>),
    /// A value that C++ is asked for each time, and what C++ does with a new one.
    Native(Option<&'l Callback>, Option<&'l Callback>),
    /// What C++ makes when the binding is asked for.
    Made,
}

pub fn callback(v: &Val) -> Option<&Callback> {
    if let Val::Function(f) = v { Some(f) } else { None }
}

impl List {
    pub fn what<'l>(&'l self, member: &'l Member) -> What<'l> {
        match &member.content {
            Content::Value(v) => self.value(v),
            Content::Accessor(get, set) => What::Accessor(callback(get), callback(set)),
            Content::Native(get, set) => What::Native(callback(get), callback(set)),
            Content::Lazy(_) => What::Made,
        }
    }

    pub fn value<'l>(&'l self, v: &'l Val) -> What<'l> {
        match v {
            Val::Function(f) => What::Function(f, 0),
            Val::Template(t) => match &self.bindings.templates[*t] {
                Template { no_constructor: true, constructor: Some(f), length, .. } => {
                    What::Function(f, *length)
                }
                _ => What::Class(*t),
            },
            Val::Number(n) => What::Number(*n as f64),
            Val::BigInt(n) => What::BigInt(*n),
            Val::Text(t) => What::Text(t),
            Val::Symbol(s) => What::Symbol(s),
            Val::Bool(b) => What::Bool(*b),
            Val::Object(o) if self.bindings.objects[*o].made.is_none() => What::Object(*o),
            Val::List(items) => What::Items(items.iter().collect()),
            Val::Items(id) => What::Items(self.bindings.arrays[*id].values().collect()),
            Val::Other(text) if text == "std::numeric_limits<double>::infinity()" => {
                What::Number(f64::INFINITY)
            }
            _ => What::Made,
        }
    }

    /// The classes that no binding has, and whose objects C++ gives to a program.
    pub fn classes_of_no_binding(&self) -> impl Iterator<Item = (Id, &str)> {
        let is_other = |(id, name): &(Id, &str)| {
            let class = &self.bindings.templates[*id];
            !class.no_constructor
                && !class.is_accessor
                && !self.bindings.bindings.iter().any(|b| name.starts_with(&format!("{}.", b.name)))
        };
        self.classes.iter().map(String::as_str).enumerate().filter(is_other)
    }

    pub fn show(&self, place: Place) -> String {
        self.files.show(place)
    }
}

/// The name of a member of something: `fs.open`, `fs.FileHandle.prototype.close`. One whose key is a symbol has the symbol's description.
pub fn within(holder: &str, key: &Key) -> String {
    match key {
        Key::Text(name) | Key::Symbol(name) => format!("{holder}.{name}"),
    }
}
