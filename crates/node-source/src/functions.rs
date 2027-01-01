//! Which functions a program of Node reaches (spec 021 FR25, DEC-8): clang compiles each source file of the release for debugging, and says of every function where it stands, what it
//! calls and whose place it takes. From `node::Start` on, everything that is called or pointed to is reached; the rest is there for nobody, and a linker leaves it out.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use processors::in_parallel;
use serde::{Deserialize, Serialize};

use crate::clang::Clang;
use crate::config::{self, LIBRARIES};
use crate::files;

/// Where the release begins (`src/node_main.cc`), which only calls `node::Start`.
const START: &str = "main";

/// What stands before everything else runs: the variables of C++ that are computed.
const BEFORE: &str = "llvm.global_ctors";

/// A function or a variable of a file, by its name for the linker.
#[derive(Default)]
struct Entry {
    /// Where it stands in Node's source, as `src/env.cc:12`, when it is a function that somebody wrote.
    place: Option<String>,
    /// Its name there.
    name: String,
    /// What it calls, and what it takes the place of.
    uses: BTreeSet<String>,
    /// Whether its file keeps it to itself.
    is_own: bool,
}

/// A place at which a function stands, and what is there: one of a template has a name for each thing that it is filled in with.
#[derive(Default, Serialize, Deserialize)]
pub struct Reached {
    pub names: BTreeSet<String>,
    /// The places of the functions that these need.
    pub uses: BTreeSet<String>,
    /// The source file of `src/` that it is in, or through which a program came to it first.
    pub file: String,
    /// Whether a program comes to it only through something that is refused.
    pub is_refused: bool,
}

/// The names after `@` in a line, `@puts` or `@"operator x"`, but not what stands in a string.
fn named(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = line;
    while let Some(at) = rest.find(['@', '"']) {
        let is_name = rest[at..].starts_with('@');
        rest = &rest[at + 1..];
        if is_name && !rest.starts_with('"') {
            let end = rest.find(|c: char| !(c.is_alphanumeric() || "_.$-".contains(c))).unwrap_or(rest.len());
            if end > 0 {
                out.push(rest[..end].to_string());
            }
            rest = &rest[end..];
            continue;
        }
        // A quote inside of a string is written as its number.
        let own = rest.strip_prefix('"').filter(|_| is_name).unwrap_or(rest);
        let (own, behind) = own.split_once('"').unwrap_or((own, ""));
        if is_name {
            out.push(own.to_string());
        }
        rest = behind;
    }
    out
}

/// Whether a line about a variable only says that another file has it: `@stdout = external global ptr`.
fn is_elsewhere(line: &str) -> bool {
    let how = line.split_once(" = ").map_or("", |(_, rest)| rest.split(' ').next().unwrap_or(""));
    ["external", "extern_weak", "available_externally"].contains(&how)
}

/// The value of a field of a line of debug information: `line: 57`, `name: "DecodeData"`.
fn field<'t>(line: &'t str, name: &str) -> Option<&'t str> {
    let rest = &line[line.find(&format!("{name}: "))? + name.len() + 2..];
    match rest.strip_prefix('"') {
        Some(rest) => rest.split('"').next(),
        None => rest.split([',', ')']).next().map(str::trim),
    }
}

/// A file as clang compiles it, in LLVM's language.
fn read(text: &str) -> BTreeMap<String, Entry> {
    let mut files: BTreeMap<&str, String> = BTreeMap::new();
    let mut functions: BTreeMap<&str, (String, &str, &str)> = BTreeMap::new();
    for (id, rest) in
        text.lines().filter(|line| line.starts_with('!')).filter_map(|line| line.split_once(" = "))
    {
        let of = |name: &str| field(rest, name).unwrap_or("");
        if rest.starts_with("!DIFile(") {
            // One of Node has its name from beside `src/` (`Clang::command`).
            let name = of("filename");
            let whole = match name.strip_prefix("../") {
                Some(own) => format!("/{own}"),
                None => format!("{}/{name}", of("directory")),
            };
            files.insert(id, whole);
        } else if rest.contains("!DISubprogram(") {
            // A function or a class without a name is called by its place, `(lambda at ../src/util.h:12:3)`, which is that of the file here.
            functions.insert(id, (of("name").replace(" at ../", " at "), of("file"), of("line")));
        }
    }
    let place_of = |line: &str| -> Option<(String, String)> {
        let (name, file, at) = functions.get(line.rsplit_once("!dbg ")?.1.split(' ').next()?)?;
        let file = files.get(file)?;
        let top = ["/deps/", "/src/"].iter().filter_map(|top| file.find(top)).min()?;
        let file = &file[top + 1..];
        // What clang makes itself, such as the start of the variables of a file, has no line. What stands in the header of a library that does what a standard says is not counted, only
        // gone through: it can call what Node has given it.
        let is_counted = !at.is_empty() && !config::OF_A_STANDARD.iter().any(|own| file.starts_with(own));
        is_counted.then(|| (format!("{file}:{at}"), name.to_string()))
    };
    let mut out: BTreeMap<String, Entry> = BTreeMap::new();
    let mut now: Option<String> = None;
    for line in text.lines() {
        // The debug information of a line names no function.
        let own = line.split(", !dbg ").next().unwrap_or(line);
        if line == "}" {
            now = None;
        } else if let Some(function) = &now {
            // What starts a variable of a thread, which has one only when it is computed: then its file has it.
            let names = named(own).into_iter().filter(|name| !name.starts_with("_ZTH"));
            out.get_mut(function).expect("the function that is read").uses.extend(names);
        } else if line.starts_with("define ") || line.starts_with('@') && !is_elsewhere(line) {
            let mut names = named(own).into_iter();
            let Some(linked) = names.next() else { continue };
            let (place, name) = place_of(line).filter(|_| line.starts_with("define ")).unzip();
            let is_own = [" internal ", " private "].iter().any(|how| own.contains(how));
            let entry = Entry { place, name: name.unwrap_or_default(), uses: names.collect(), is_own };
            out.insert(linked.clone(), entry);
            now = line.starts_with("define ").then_some(linked);
        }
    }
    out
}

/// A function or a variable: the file that has it, and its name for the linker.
type One<'t> = (usize, &'t str);

/// What a program reaches.
#[derive(Default, Serialize, Deserialize)]
pub struct Program {
    /// By the place of each function.
    pub functions: BTreeMap<String, Reached>,
    /// The names that something in it uses and no file has, each with a file that does.
    pub of_others: BTreeMap<String, String>,
    /// Those of them that are Node's own, by their names in C++, each with the file of `src/` that uses it first, and whether a program comes to it only through something that is refused.
    pub of_node: BTreeMap<String, (String, bool)>,
    /// By each file: the names for the linker of the functions and variables that are its own for the program, without what is refused. One that several files have is the first one's.
    pub of_files: BTreeMap<String, BTreeSet<String>>,
    /// What is refused itself, and is called or pointed to all the same by something that is not (DEC-7): the names of these for the linker. One that a file keeps to itself has `@` and that file behind it, and
    /// where it stands in a header also `@` and the header, as clang's tree has it.
    pub closed: BTreeSet<String>,
}

/// The names in front of what a linker calls something of C++: `v8::Value::IsString` of `_ZNK2v85Value8IsStringEv`, and nothing for C. The library of C++ has short forms, and `new` and
/// `delete` are its own.
fn path_of(linked: &str) -> Option<String> {
    let own = linked.strip_prefix("_Z")?;
    let own = ["TV", "TT", "TI", "TS", "GV"].iter().find_map(|kind| own.strip_prefix(kind)).unwrap_or(own);
    // In a namespace or a class there are several names, `N4node11Environment3RunE`, and otherwise one, with the types of the arguments behind it.
    let is_within = own.starts_with('N');
    let mut own = own.strip_prefix('N').map_or(own, |own| own.trim_start_matches(['r', 'V', 'K', 'R', 'O']));
    let mut path = Vec::new();
    if own.starts_with(['S', 'n', 'd']) {
        path.push("std");
        own = own.strip_prefix("St").unwrap_or("");
    }
    loop {
        // One that a file keeps to itself has an `L`.
        own = own.strip_prefix('L').unwrap_or(own);
        let Some(digits) = own.find(|c: char| !c.is_ascii_digit()).filter(|digits| *digits > 0) else {
            break;
        };
        let size: usize = own[..digits].parse().ok()?;
        path.push(own.get(digits..digits + size)?);
        own = &own[digits + size..];
        if !is_within {
            break;
        }
    }
    let mut all = path.join("::");
    if let (Some(class), Some('C' | 'D')) = (path.last(), own.chars().next()) {
        let sign = if own.starts_with('D') { "~" } else { "" };
        all.push_str(&format!("::{sign}{class}"));
    }
    Some(all)
}

/// Whose a name is that no file has.
pub fn owner_of(linked: &str, of_c: &BTreeSet<String>) -> Option<&'static str> {
    if of_c.contains(linked) {
        return Some("C's library");
    }
    let path = path_of(linked);
    let is_in = |space: &&str| {
        path.as_ref()
            .and_then(|path| path.strip_prefix(space))
            .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
    };
    // A small function that the header of a library of C has is one of C++ here, `_Z9U_SUCCESS10UErrorCode`, in no namespace.
    let plain = path.as_deref().unwrap_or(linked);
    let begins = |own: &config::Owner| own.beginnings.iter().any(|start| plain.starts_with(start));
    let is_its = |own: &&config::Owner| own.spaces.iter().any(is_in) || !plain.contains("::") && begins(own);
    config::OF_OTHERS.iter().find(is_its).map(|own| own.name)
}

/// All files as a linker sees them.
struct Linked<'t> {
    files: &'t [(String, BTreeMap<String, Entry>)],
    /// The first file that has something of this name.
    of: BTreeMap<&'t str, usize>,
}

impl<'t> Linked<'t> {
    fn of(files: &'t [(String, BTreeMap<String, Entry>)]) -> Linked<'t> {
        let mut of: BTreeMap<&str, usize> = BTreeMap::new();
        for (i, (_, file)) in files.iter().enumerate() {
            file.keys().for_each(|name| {
                of.entry(name).or_insert(i);
            });
        }
        Linked { files, of }
    }

    fn entry(&self, one: One) -> &'t Entry {
        &self.files[one.0].1[one.1]
    }

    /// What one uses. A function that several files have is the first one's; one that a file keeps to itself is its own.
    fn used(&self, one: One<'t>) -> impl Iterator<Item = One<'t>> {
        self.entry(one).uses.iter().filter_map(move |name| self.find(one, name))
    }

    /// What a name is for one that uses it.
    fn find(&self, by: One, name: &'t str) -> Option<One<'t>> {
        let i = if self.files[by.0].1.contains_key(name) { by.0 } else { *self.of.get(name)? };
        Some((i, name))
    }

    /// The places of the functions that one uses, by itself or by a table that has them.
    fn places_used(&self, one: One<'t>) -> BTreeSet<String> {
        let (mut out, mut seen) = (BTreeSet::new(), BTreeSet::new());
        let mut left: Vec<One> = self.used(one).collect();
        while let Some(next) = left.pop() {
            if !seen.insert(next) {
                continue;
            }
            match &self.entry(next).place {
                Some(place) => drop(out.insert(place.clone())),
                None => left.extend(self.used(next)),
            }
        }
        out
    }

    /// Whether one is something that only a program comes to that asks for what is refused: a member of a binding, by its place, or another function, by its name.
    fn is_refused(&self, one: One, members: &BTreeSet<String>) -> bool {
        self.entry(one).place.as_ref().is_some_and(|place| {
            members.contains(place)
                || path_of(one.1).is_some_and(|path| config::REFUSED_FUNCTIONS.contains(&&path[..]))
        })
    }

    /// What is reached from `start`, and from what stands before it, without going into what is closed.
    fn from(&self, start: &'t str, is_closed: &dyn Fn(One) -> bool) -> Program {
        let is_own = |file: &str| file.starts_with("src/") && file.ends_with(".cc");
        let mut left: Vec<(One, &str)> = Vec::new();
        let begins = self.of.get(start).map(|i| (*i, start));
        let first = begins.map_or("", |one| self.files[one.0].0.as_str());
        for (i, (file, has)) in self.files.iter().enumerate() {
            if has.contains_key(BEFORE) {
                left.push(((i, BEFORE), if is_own(file) { file } else { first }));
            }
        }
        left.extend(begins.map(|one| (one, first)));
        let mut seen: BTreeSet<One> = left.iter().map(|(one, _)| *one).collect();
        let mut out = Program::default();
        while let Some((one, by)) = left.pop() {
            let entry = self.entry(one);
            out.of_files.entry(self.files[one.0].0.clone()).or_default().insert(one.1.to_string());
            for name in entry.uses.iter().filter(|name| self.find(one, name).is_none()) {
                out.of_others.entry(name.clone()).or_insert_with(|| self.files[one.0].0.clone());
            }
            let own = entry.place.as_ref().and_then(|place| place.rsplit_once(':')).map(|(file, _)| file);
            let by = own.filter(|file| is_own(file)).unwrap_or(by);
            if let Some(place) = &entry.place {
                let own = out.functions.entry(place.clone()).or_default();
                if own.file.is_empty() {
                    own.file = by.to_string();
                }
                own.names.insert(entry.name.clone());
                own.uses.extend(self.places_used(one).into_iter().filter(|other| other != place));
            }
            for next in self.used(one) {
                if is_closed(next) {
                    let entry = self.entry(next);
                    let of_header =
                        entry.place.as_ref().and_then(|place| place.rsplit_once(':')).map(|(file, _)| file);
                    let files = [Some(self.files[next.0].0.as_str()), of_header].into_iter().flatten();
                    match entry.is_own {
                        true => out.closed.extend(files.map(|file| format!("{}@{file}", next.1))),
                        false => drop(out.closed.insert(next.1.to_string())),
                    }
                } else if seen.insert(next) {
                    left.push((next, by));
                }
            }
        }
        out
    }
}

/// Whether a name says where the source lies on this machine. clang calls a function or a class without a name by its place, `(lambda at src/util.h:12:3)`.
fn has_machine_in_it(name: &str) -> bool {
    name.contains(" at /")
}

/// Every function that a program reaches, where the members of bindings that are refused stand at some places. What it uses and no file has is somebody's whom we know, or a file is missing
/// here.
pub fn reached(clang: &Clang, source: &Path, refused: &BTreeSet<String>) -> Result<Program> {
    let mut all = files::with_ending(source, "src", ".cc")?;
    all.retain(|name| config::is_compiled(name));
    all.extend(config::SOURCES.iter().map(|name| name.to_string()));
    all.extend(
        LIBRARIES
            .iter()
            .flat_map(|library| library.files.iter().map(|file| format!("{}/{file}", library.folder))),
    );
    let files = in_parallel(&all, |name| -> Result<_> {
        let text = clang.for_debugging(name).with_context(|| format!("compiling {name}"))?;
        Ok((name.clone(), read(&String::from_utf8_lossy(&text))))
    });
    let files = files.into_iter().collect::<Result<Vec<_>>>()?;
    let linked = Linked::of(&files);
    let mut program = linked.from(START, &|_| false);
    let others = linked.from(START, &|one| linked.is_refused(one, refused));
    for (place, function) in &mut program.functions {
        function.is_refused = !others.functions.contains_key(place);
    }
    (program.of_files, program.closed) = (others.of_files, others.closed);
    let mut names = program.functions.values().flat_map(|own| &own.names);
    if let Some(name) = names.find(|name| has_machine_in_it(name)) {
        bail!("`{name}` would be another name on another machine");
    }
    let of_c = clang.names_of_c()?;
    let unknown: Vec<String> = program
        .of_others
        .iter()
        .filter(|(name, _)| owner_of(name, &of_c).is_none())
        .map(|(name, by)| format!("{name} ({by})"))
        .collect();
    ensure!(
        unknown.is_empty(),
        "{} names are used that no file has, and `config::OF_OTHERS` does not say whose they are: {}",
        unknown.len(),
        unknown.join(", ")
    );
    let of_node = program.of_others.iter().filter_map(|(name, by)| {
        let is_nodes = owner_of(name, &of_c).is_some_and(|owner| config::OF_NODE.contains(&owner));
        let path = path_of(name).filter(|_| is_nodes)?;
        let is_refused =
            !others.of_others.contains_key(name) || config::REFUSED_FUNCTIONS.contains(&&path[..]);
        Some((path, (by.clone(), is_refused)))
    });
    program.of_node = of_node.collect();
    Ok(program)
}

#[cfg(test)]
mod tests {
    use super::*;

    const ONE: &str = r#"
@table = internal constant [1 x ptr] [ptr @by_pointer], align 8
@llvm.global_ctors = appending global [1 x { i32, ptr, ptr }] [{ i32, ptr, ptr } { i32 65535, ptr @__cxx_global_var_init, ptr null }]
define internal void @__cxx_global_var_init() section ".text.startup" !dbg !9 {
  call void @before(), !dbg !10
}
define void @before() !dbg !8 {
}
define i32 @start(i32 %0) #0 !dbg !4 {
  %1 = load ptr, ptr @table, align 8, !dbg !10
  %2 = call i32 @shared(i32 1), !dbg !10
}
define internal i32 @by_pointer(i32 %0) !dbg !5 {
  %1 = call i32 @other(i32 %0), !dbg !10
}
define void @nobody() !dbg !6 {
  call void @by_pointer(), !dbg !10
}
define linkonce_odr i32 @shared(i32 %0) !dbg !7 {
}
!1 = !DIFile(filename: "src/one.cc", directory: "/x/node")
!2 = !DIFile(filename: "src/two.h", directory: "/x/node")
!4 = distinct !DISubprogram(name: "Start", linkageName: "start", scope: !1, file: !1, line: 3, type: !3)
!5 = distinct !DISubprogram(name: "ByPointer", scope: !1, file: !1, line: 5, type: !3)
!6 = distinct !DISubprogram(name: "Nobody", scope: !1, file: !1, line: 7, type: !3)
!7 = distinct !DISubprogram(name: "Shared<(lambda at ../src/one.cc:3:9)>", scope: !2, file: !2, line: 1, type: !3)
!8 = distinct !DISubprogram(name: "Before", scope: !1, file: !1, line: 9, type: !3)
!9 = distinct !DISubprogram(name: "__cxx_global_var_init", scope: !1, file: !1, type: !3)
"#;
    const TWO: &str = r#"
@stdout = external global ptr, align 8
@.str = private unnamed_addr constant [10 x i8] c"at @nobody\00", align 1
define i32 @other(i32 %0) !dbg !4 {
  %1 = call i32 @shared(i32 2), !dbg !10
  %2 = call i32 @puts(ptr @.str), !dbg !10
  %3 = load ptr, ptr @stdout, align 8, !dbg !10
}
define linkonce_odr i32 @shared(i32 %0) !dbg !7 {
}
!1 = !DIFile(filename: "deps/two.c", directory: "/x/node")
!2 = !DIFile(filename: "src/two.h", directory: "/x/node")
!4 = distinct !DISubprogram(name: "other", scope: !1, file: !1, line: 2, type: !3)
!7 = distinct !DISubprogram(name: "Shared<2>", scope: !2, file: !2, line: 1, type: !3)
"#;

    /// spec 021 FR25: what a program reaches is counted: what is called, what a table points to, and what runs before `main`, but nothing that nobody calls.
    #[test]
    fn what_a_program_reaches_is_counted() {
        let files = [("src/one.cc".to_string(), read(ONE)), ("deps/two.c".to_string(), read(TWO))];
        let program = Linked::of(&files).from("start", &|_| false);
        let found = program.functions;
        let places: Vec<&str> = found.keys().map(String::as_str).collect();
        assert_eq!(places, ["deps/two.c:2", "src/one.cc:3", "src/one.cc:5", "src/one.cc:9", "src/two.h:1"]);
        let uses = |place: &str| found[place].uses.iter().map(String::as_str).collect::<Vec<_>>();
        assert_eq!(uses("src/one.cc:3"), ["src/one.cc:5", "src/two.h:1"]);
        assert_eq!(uses("src/one.cc:5"), ["deps/two.c:2"]);
        assert_eq!(uses("deps/two.c:2"), ["src/two.h:1"]);
        assert!(found.values().all(|one| one.file == "src/one.cc"));
        // One of a template has a name for each thing that it is filled in with, and one without a name is called by its place, as any other.
        let names = ["Shared<(lambda at src/one.cc:3:9)>", "Shared<2>"].map(str::to_string);
        assert_eq!(found["src/two.h:1"].names, BTreeSet::from(names));
    }

    /// spec 021 FR25: a name that a program uses and no file has is somebody's whom we know, so a file that is missing is noticed. What a text says is no name.
    #[test]
    fn names_of_others_are_said() {
        let files = [("src/one.cc".to_string(), read(ONE)), ("deps/two.c".to_string(), read(TWO))];
        let program = Linked::of(&files).from("start", &|_| false);
        let names: Vec<(&str, &str)> =
            program.of_others.iter().map(|(name, by)| (name.as_str(), by.as_str())).collect();
        assert_eq!(names, [("puts", "deps/two.c"), ("stdout", "deps/two.c")]);
        let of_c = BTreeSet::from(["puts".to_string()]);
        let owner = |name: &str| owner_of(name, &of_c);
        assert_eq!((owner("puts"), owner("stdout")), (Some("C's library"), None));
        assert_eq!(owner("_ZNK2v85Value8IsStringEv"), Some("V8"));
        assert_eq!(owner("_ZNSt3__15mutex4lockEv"), Some("C++'s library"));
        assert_eq!(owner("_ZN4node9inspector5AgentC1EPNS_11EnvironmentE"), Some("Node's inspector"));
        assert_eq!(owner("_ZN4node11Environment3RunEv"), None);
        assert_eq!((owner("EVP_sha256"), owner("evp_sha256")), (Some("OpenSSL"), None));
        // One of a header in C that is compiled as C++, and one of Node's that only sounds so.
        assert_eq!(
            (owner("_Z9U_SUCCESS10UErrorCode"), owner("_ZL14ERR_GET_REASONm")),
            (Some("ICU"), Some("OpenSSL"))
        );
        assert_eq!(owner("_ZN4node9ERR_ThrowEv"), None);
    }

    /// spec 021 FR25, DEC-7: what a program comes to only through something that is refused is said, and what it needs all the same is not.
    #[test]
    fn what_is_refused_ends_where_others_need_it() {
        let files = [("src/one.cc".to_string(), read(ONE)), ("deps/two.c".to_string(), read(TWO))];
        let linked = Linked::of(&files);
        let without = |place: &str| -> (Vec<String>, Vec<String>) {
            let is_closed = |one: One| linked.is_refused(one, &BTreeSet::from([place.to_string()]));
            let program = linked.from("start", &is_closed);
            (program.functions.into_keys().collect(), program.closed.into_iter().collect())
        };
        // What is refused, and something that is not calls or points to, has its name there: a table has the first one, which its file keeps to itself.
        let (found, closed) = without("src/one.cc:5");
        assert_eq!(found, ["src/one.cc:3", "src/one.cc:9", "src/two.h:1"]);
        assert_eq!(closed, ["by_pointer@src/one.cc"]);
        let (found, closed) = without("deps/two.c:2");
        assert_eq!(found, ["src/one.cc:3", "src/one.cc:5", "src/one.cc:9", "src/two.h:1"]);
        assert_eq!(closed, ["other"]);
    }

    /// spec 021 FR25: a function without a name is called by its place in the source, which is the same on every machine: `Clang::for_debugging` takes away where the source lies, and a name that has it is refused.
    #[test]
    fn a_name_has_no_machine_in_it() {
        assert!(!has_machine_in_it("Run<(lambda at src/node_worker.cc:308:5)>"));
        assert!(!has_machine_in_it("Get<(lambda at deps/ncrypto/ncrypto.cc:4357:11)>"));
        assert!(has_machine_in_it("Run<(lambda at /home/a/node-source/26.15.1/src/node_worker.cc:308:5)>"));
        assert!(has_machine_in_it("Get<(unnamed struct at /tmp/deps/ncrypto/ncrypto.cc:4357:11)>"));
    }

    /// spec 021 FR25: a name of C++ is taken from what the linker has.
    #[test]
    fn names_of_a_linker_are_read() {
        let of = |linked: &str| path_of(linked);
        assert_eq!(
            of("_ZN4node3sea18IsSingleExecutableEv").as_deref(),
            Some("node::sea::IsSingleExecutable")
        );
        assert_eq!(of("_ZN4node3seaL10IsSeaLocalERKi").as_deref(), Some("node::sea::IsSeaLocal"));
        assert_eq!(of("_ZN4node9inspector5AgentD1Ev").as_deref(), Some("node::inspector::Agent::~Agent"));
        assert_eq!(of("_ZTVN3ada3urlE").as_deref(), Some("ada::url"));
        assert_eq!(of("_Znwm").as_deref(), Some("std"));
        assert_eq!(of("uv_run"), None);
    }
}
