//! Which functions and variables of a program use which others, as a compiler says it in LLVM's language, with the file and the line of each.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, ensure};

/// A function or a variable, by its name for the linker.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Entry {
    /// The path of its file as the compiler was given it, and its line there; none for what the compiler makes itself.
    pub place: Option<(String, usize)>,
    /// What it calls, points to or has the address of.
    pub uses: BTreeSet<String>,
}

pub type Graph = BTreeMap<String, Entry>;

/// The names behind `@` in a line, `@puts` or `@"operator x"`, but not what stands in a string.
fn named(line: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut rest = line;
    while let Some(at) = rest.find(['@', '"']) {
        let is_name = rest[at..].starts_with('@');
        rest = &rest[at + 1..];
        let quoted = if is_name { rest.strip_prefix('"') } else { Some(rest) };
        let Some(quoted) = quoted else {
            let end = rest.find(|c: char| !(c.is_ascii_alphanumeric() || "_.$-".contains(c)));
            let (name, behind) = rest.split_at(end.unwrap_or(rest.len()));
            found.extend((!name.is_empty()).then(|| name.to_string()));
            rest = behind;
            continue;
        };
        // A quote inside of a string is written as its number.
        let (own, behind) = quoted.split_once('"').unwrap_or((quoted, ""));
        found.extend(is_name.then(|| own.to_string()));
        rest = behind;
    }
    found
}

/// The value of a field of a line of debug information: `line: 57`, `name: "fill_window"`.
fn field<'t>(line: &'t str, name: &str) -> Option<&'t str> {
    let at = line.find(&format!("({name}: ")).or_else(|| line.find(&format!(" {name}: ")))?;
    let rest = &line[at + name.len() + 3..];
    match rest.strip_prefix('"') {
        Some(rest) => rest.split('"').next(),
        None => rest.split([',', ')']).next().map(str::trim),
    }
}

/// A file, or a whole library, as a compiler gives it for debugging.
pub fn read(text: &str) -> Graph {
    let mut files: BTreeMap<&str, String> = BTreeMap::new();
    // What says where something stands: a function, a variable, and what leads to a variable.
    let mut places: BTreeMap<&str, (&str, usize)> = BTreeMap::new();
    let mut leads: BTreeMap<&str, &str> = BTreeMap::new();
    for (id, rest) in
        text.lines().filter(|line| line.starts_with('!')).filter_map(|line| line.split_once(" = "))
    {
        let of = |name: &str| field(rest, name).unwrap_or("");
        if rest.starts_with("!DIFile(") {
            let (directory, file) = (of("directory"), of("filename"));
            let is_whole = file.starts_with('/') || directory.is_empty();
            files.insert(id, if is_whole { file.to_string() } else { format!("{directory}/{file}") });
        } else if rest.contains("!DISubprogram(") || rest.contains("!DIGlobalVariable(") {
            if let Ok(line) = of("line").parse() {
                places.insert(id, (of("file"), line));
            }
        } else if rest.contains("!DIGlobalVariableExpression(") {
            leads.insert(id, of("var"));
        }
    }
    let place_of = |line: &str| -> Option<(String, usize)> {
        let id = line.rsplit_once("!dbg ")?.1.split([' ', ',']).next()?;
        let (file, at) = places.get(leads.get(id).copied().unwrap_or(id))?;
        Some((files.get(file)?.clone(), *at))
    };
    let mut graph = Graph::new();
    let mut now: Option<String> = None;
    for line in text.lines() {
        // The debug information of a line names nothing that runs.
        let own = line.split(", !dbg ").next().unwrap_or(line);
        if line == "}" {
            now = None;
        } else if let Some(function) = &now {
            graph.get_mut(function).expect("the function that is read").uses.extend(named(own));
        } else if line.starts_with("define ") || line.starts_with('@') && !is_elsewhere(line) {
            let mut names = named(own).into_iter();
            let Some(name) = names.next() else { continue };
            graph.insert(name.clone(), Entry { place: place_of(line), uses: names.collect() });
            now = line.starts_with("define ").then_some(name);
        }
    }
    graph
}

/// Whether a line about a variable only says that another file has it: `@stdout = external global ptr`.
fn is_elsewhere(line: &str) -> bool {
    let how = line.split_once(" = ").map_or("", |(_, rest)| rest.split(' ').next().unwrap_or(""));
    ["external", "extern_weak", "available_externally"].contains(&how)
}

/// What some files have together.
pub struct Linked {
    files: Vec<Graph>,
    /// The first file that has something of a name.
    of: BTreeMap<String, usize>,
}

/// What a program comes to from some names.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Reached {
    /// Places, each with the places that what stands there uses.
    pub places: BTreeMap<(String, usize), BTreeSet<(String, usize)>>,
    /// The names that something in it uses and no file has.
    pub of_others: BTreeSet<String>,
}

impl Linked {
    pub fn of(files: Vec<Graph>) -> Linked {
        let mut of = BTreeMap::new();
        for (i, file) in files.iter().enumerate() {
            for name in file.keys() {
                of.entry(name.clone()).or_insert(i);
            }
        }
        Linked { files, of }
    }

    /// What a name is for something in a file: its own first, for what a file keeps to itself.
    fn find<'a>(&self, file: usize, name: &'a str) -> Option<(usize, &'a str)> {
        let own = self.files[file].contains_key(name).then_some(file);
        Some((own.or_else(|| self.of.get(name).copied())?, name))
    }

    /// The one name that ends so, or that is this where it has to be whole.
    pub fn ends_with(&self, end: &str, is_whole: bool) -> Result<String> {
        let is_one = |name: &&String| if is_whole { *name == end } else { name.ends_with(end) };
        let found: Vec<&String> = self.of.keys().filter(is_one).collect();
        ensure!(found.len() == 1, "{} functions are called `{end}`", found.len());
        Ok(found[0].clone())
    }

    /// Where something of this name stands.
    pub fn place(&self, name: &str) -> Option<(String, usize)> {
        self.files[*self.of.get(name)?][name].place.clone()
    }

    /// Everything that is reached from these names.
    pub fn from(&self, starts: &[String]) -> Reached {
        let mut left: Vec<(usize, &str)> =
            starts.iter().filter_map(|name| Some((*self.of.get(name)?, name.as_str()))).collect();
        let mut seen: BTreeSet<(usize, &str)> = left.iter().copied().collect();
        let mut reached = Reached::default();
        while let Some((file, name)) = left.pop() {
            let entry = &self.files[file][name];
            let found: Vec<_> = entry.uses.iter().map(|name| (name, self.find(file, name))).collect();
            if let Some(place) = &entry.place {
                let uses = found.iter().filter_map(|(_, one)| {
                    let (file, name) = (*one)?;
                    self.files[file][name].place.clone().filter(|other| other != place)
                });
                reached.places.entry(place.clone()).or_default().extend(uses);
            }
            for (name, one) in found {
                match one {
                    None => drop(reached.of_others.insert(name.clone())),
                    Some(one) if seen.insert(one) => left.push(one),
                    Some(_) => {}
                }
            }
        }
        reached
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ONE: &str = r#"
@table = internal constant [2 x ptr] [ptr @f, ptr @g], align 16, !dbg !8
@stderr = external global ptr
define dso_local i32 @start(ptr %0) #0 !dbg !4 {
  %2 = call i32 @f(ptr @table, ptr c"@no"), !dbg !9
  ret i32 0
}
define internal void @f() !dbg !5 {
  call void @"a b"(), !dbg !9
}
define internal void @g() !dbg !6 {
  call void @puts(ptr @stderr)
}
!1 = !DIFile(filename: "a.c", directory: "/x")
!2 = !DIFile(filename: "/y/b.h", directory: "/x")
!4 = distinct !DISubprogram(name: "start", scope: !1, file: !1, line: 3, type: !3)
!5 = distinct !DISubprogram(name: "f", linkageName: "f", scope: !1, file: !1, line: 9)
!6 = distinct !DISubprogram(name: "g", scope: !2, file: !2, line: 1)
!7 = distinct !DIGlobalVariable(name: "table", scope: !1, file: !1, line: 20)
!8 = !DIGlobalVariableExpression(var: !7, expr: !DIExpression())
"#;

    /// spec 062 FR17, spec 004 FR25: what a compiler says of a file: where its functions and variables stand, and what each uses.
    #[test]
    fn functions_say_what_they_use() {
        let graph = read(ONE);
        let place = |name: &str| graph[name].place.clone();
        assert_eq!(place("start"), Some(("/x/a.c".into(), 3)));
        assert_eq!(place("g"), Some(("/y/b.h".into(), 1)));
        assert_eq!(place("table"), Some(("/x/a.c".into(), 20)));
        assert_eq!(graph["start"].uses, ["f", "table"].map(str::to_string).into());
        assert_eq!(graph["table"].uses, ["f", "g"].map(str::to_string).into());
        assert_eq!(graph["f"].uses, ["a b".to_string()].into());
        assert!(!graph.contains_key("stderr"));
    }

    /// spec 062 FR17, spec 004 FR25: what is reached from a name, through tables too, and the names of others.
    #[test]
    fn what_a_name_leads_to_is_reached() {
        let two = "define void @\"a b\"() {\n  call void @f()\n}\ndefine void @f() !dbg !5 {\n}\n!1 = !DIFile(filename: \"c.c\", directory: \"/x\")\n!5 = distinct !DISubprogram(name: \"f\", file: !1, line: 7)\n";
        let linked = Linked::of(vec![read(ONE), read(two)]);
        let all = linked.from(&["start".to_string()]);
        let lines: Vec<(&str, usize)> = all.places.keys().map(|(file, line)| (&file[..], *line)).collect();
        // The `f` of the second file is its own, though the first one has one of that name.
        assert_eq!(lines, [("/x/a.c", 3), ("/x/a.c", 9), ("/x/a.c", 20), ("/x/c.c", 7), ("/y/b.h", 1)]);
        assert_eq!(all.places[&("/x/a.c".to_string(), 3)].len(), 2);
        assert_eq!(all.of_others, ["puts", "stderr"].map(str::to_string).into());
        assert_eq!(linked.place("g"), Some(("/y/b.h".into(), 1)));
        assert_eq!(linked.from(&["g".to_string()]).places.len(), 1);
        assert_eq!(linked.ends_with("art", false).unwrap(), "start");
        assert!(linked.ends_with("art", true).is_err() && linked.ends_with("puts", false).is_err());
    }
}
