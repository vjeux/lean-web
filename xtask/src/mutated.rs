//! The copy of some modules with every single change in it (spec 004 FR13), and what can't be made of them.
//!
//! `xtask/lean/Mutate.lean` says once where the places are, and this writes the copies. What doesn't type has to go back to how it is written, and the first error of a definition hides what else is wrong there. So each module is tried by itself, against the
//! project's own modules, whose types are the same as the copies': all at once, and only again when something was taken out of it. An error at a place takes that out; one at no place is something around it, and which place is to blame is found by leaving halves of
//! those that it can be: of the declaration, or of what this uses.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::mutations::{Kind, Mutation};
use processors::in_parallel;

/// The program that finds the places, and what these ask.
pub const PROGRAM: &str = "xtask/lean/Mutate.lean";
pub const CHOOSE: &str = include_str!("../lean/Choose.lean");

/// The first line of a copy, which `Choose.lean` is there for.
const FRONT: &str = "import Mutate.Choose\n";

/// What `Mutate.lean` says of the modules, each with its text.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Found {
    /// By the module, in the order in which they are asked for.
    pub modules: BTreeMap<String, Module>,
    /// The declarations that only theorems use: what is changed there no run can notice.
    pub of_theorems: BTreeSet<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    pub text: String,
    pub places: Vec<Place>,
    others: Vec<Other>,
    declared: Vec<Declared>,
    constants: Vec<Constant>,
}

/// A value that a program works out while it starts, whatever it is asked. So that only who needs it comes to its places, it's a function in the copy, and its name calls that.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Constant {
    declaration: String,
    /// Behind its name, and behind the whole command.
    behind: usize,
    to: usize,
    /// What stands behind the command then.
    now: String,
}

/// One change: the words between two bytes, and what stands there with it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub number: u32,
    module: String,
    pub declaration: String,
    kind: Kind,
    at: u32,
    line: u32,
    from: usize,
    to: usize,
    /// A step of `do`, and not a value.
    is_step: bool,
    was: String,
    now: String,
}

/// A proof, and what stands there in the copy.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Other {
    from: usize,
    to: usize,
    now: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Declared {
    name: String,
    from: usize,
    to: usize,
    /// Where the command begins that it is in: a `mutual` has several.
    block: usize,
    /// Where it says that it ends, or can.
    ends: Option<(usize, usize)>,
    uses: Vec<String>,
}

/// What Lean says of a file that it doesn't take: a line from 1 on, and a character from 0 on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failed {
    pub line: usize,
    pub column: usize,
    pub what: String,
}

/// What stays as it is written in a copy, and which declarations say that they end without a proof of it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Left {
    /// By the number, with why.
    pub places: BTreeMap<u32, String>,
    ends: BTreeSet<String>,
    /// The values that stay as they are, so that every run comes to their places. The kernel sees no difference, and the elaborator can.
    pub constants: BTreeSet<String>,
}

/// What stands where in a copy.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Stands {
    /// Each place with its bytes there.
    places: Vec<(u32, usize, usize)>,
    /// Behind each piece that is in no other, the byte here and there.
    behind: Vec<(usize, usize)>,
}

impl Stands {
    /// Where a byte of the text is that stands in no piece.
    fn moved(&self, byte: usize) -> usize {
        let last = self.behind.iter().take_while(|(own, _)| *own <= byte).last();
        let (own, there) = last.copied().unwrap_or((0, FRONT.len()));
        byte - own + there
    }
}

impl Found {
    /// What the program says of modules with these texts.
    pub fn read(said: &str, texts: &BTreeMap<String, String>) -> Result<Found> {
        let with = |(name, text): (&String, &String)| {
            (name.clone(), Module { text: text.clone(), ..Module::default() })
        };
        let mut found = Found { modules: texts.iter().map(with).collect(), of_theorems: BTreeSet::new() };
        for line in said.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            match fields[..] {
                ["place", number, module, declaration, kind, at, line_, from, to, what, was, now] => {
                    let kind = serde_json::from_value(kind.into())
                        .with_context(|| format!("`{kind}` is no kind"))?;
                    found.of(module)?.places.push(Place {
                        number: number.parse()?,
                        module: module.to_string(),
                        declaration: declaration.to_string(),
                        kind,
                        at: at.parse()?,
                        line: line_.parse()?,
                        from: from.parse()?,
                        to: to.parse()?,
                        is_step: what == "step",
                        was: unescaped(was),
                        now: unescaped(now),
                    });
                }
                ["other", module, from, to, now] => {
                    found.of(module)?.others.push(Other {
                        from: from.parse()?,
                        to: to.parse()?,
                        now: unescaped(now),
                    });
                }
                ["declared", module, name, from, to, block, ends, ends_to, uses] => {
                    let ends = (ends.parse()?, ends_to.parse()?);
                    found.of(module)?.declared.push(Declared {
                        name: name.to_string(),
                        from: from.parse()?,
                        to: to.parse()?,
                        block: block.parse()?,
                        ends: (ends != (0, 0)).then_some(ends),
                        uses: uses.split(';').filter(|name| !name.is_empty()).map(str::to_string).collect(),
                    });
                }
                ["constant", module, name, behind, to, own, front, type_] => {
                    let own = unescaped(own);
                    let now = format!("\n{} {own} {} := {own}._now ()", unescaped(front), unescaped(type_));
                    let (behind, to) = (behind.parse()?, to.parse()?);
                    found.of(module)?.constants.push(Constant {
                        declaration: name.to_string(),
                        behind,
                        to,
                        now,
                    });
                }
                ["of-theorems", _, name] => {
                    found.of_theorems.insert(name.to_string());
                }
                ["not-parsed", module, why] => bail!("{module} can't be read: {}", unescaped(why)),
                _ => bail!("{PROGRAM} says `{line}`"),
            }
        }
        Ok(found)
    }

    fn of(&mut self, name: &str) -> Result<&mut Module> {
        self.modules.get_mut(name).with_context(|| format!("{PROGRAM} speaks of {name}"))
    }

    /// The text of every declaration by its name. Private ones of several modules can have one name, and then it has the texts of all.
    pub fn definitions(&self) -> BTreeMap<String, String> {
        let mut found: BTreeMap<String, String> = BTreeMap::new();
        for module in self.modules.values() {
            for own in &module.declared {
                let text = module.text.get(own.from..own.to).unwrap_or_default();
                found.entry(own.name.clone()).or_default().push_str(text);
            }
        }
        found
    }

    /// Every change, with why those are none that were left out.
    pub fn mutations(&self, left: &Left) -> Vec<Mutation> {
        let places = self.modules.values().flat_map(|module| &module.places);
        let mut all: Vec<Mutation> =
            places.map(|own| own.mutation(left.places.get(&own.number).cloned())).collect();
        all.sort_by_key(|own| own.number);
        all
    }

    /// The copy of a module.
    pub fn copy(&self, module: &str, left: &Left) -> Result<String> {
        Ok(self.modules.get(module).with_context(|| format!("no {module}"))?.copy(left).0)
    }

    /// What has to stay as it is written for these errors of a copy: the place that an error stands at, or, for one that stands at none, whose it is.
    pub fn to_blame(&self, name: &str, left: &Left, errors: &[Failed]) -> Result<Blamed> {
        let module = self.modules.get(name).with_context(|| format!("no {name}"))?;
        let (copy, stands) = module.copy(left);
        let there: BTreeMap<u32, usize> =
            stands.places.iter().map(|(own, from, to)| (*own, to - from)).collect();
        let mut blamed = Blamed::default();
        for error in errors {
            let at = byte_of(&copy, error.line, error.column);
            let around = stands.places.iter().filter(|(_, from, to)| *from <= at && at < *to);
            if let Some((number, ..)) = around.min_by_key(|(number, ..)| there[number]) {
                blamed.places.insert(*number, error.what.clone());
                continue;
            }
            // The declaration that it stands in, or the one in front of it.
            let before = module.declared.iter().filter(|own| stands.moved(own.from.min(own.block)) <= at);
            let Some(declared) = before.max_by_key(|own| own.from) else { continue };
            let block: Vec<&Declared> =
                module.declared.iter().filter(|own| own.block == declared.block).collect();
            let is_new = |own: &&&Declared| own.ends.is_some() && !left.ends.contains(&own.name);
            // Whether it ends can be what somebody has to say: every one of a `mutual` at once.
            let is_there = |own: &&Declared| {
                own.ends.is_some_and(|(from, to)| stands.moved(from) <= at && at < stands.moved(to))
            };
            let is_about = is_about_its_end(&error.what) || block.iter().any(is_there);
            if is_about && block.iter().any(|own| is_new(&own)) {
                blamed.ends.extend(block.iter().filter(is_new).map(|own| own.name.clone()));
                continue;
            }
            blamed.near.push((block.iter().map(|own| own.name.clone()).collect(), error.what.clone()));
        }
        Ok(blamed)
    }

    /// The values that can be to blame for what is wrong with these declarations, since they are functions now: they themselves and what they use, and what this uses, and so on.
    pub fn values(&self, declarations: &[String], left: &Left) -> BTreeSet<String> {
        let mut by_name: BTreeMap<&str, &Declared> = BTreeMap::new();
        let mut constants: BTreeSet<&str> = BTreeSet::new();
        for module in self.modules.values() {
            by_name.extend(module.declared.iter().map(|own| (own.name.as_str(), own)));
            constants.extend(module.constants.iter().map(|own| own.declaration.as_str()));
        }
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut open: Vec<&str> = declarations.iter().map(String::as_str).collect();
        while let Some(name) = open.pop() {
            let mut written =
                std::iter::successors(Some(name), |name| name.rsplit_once('.').map(|(front, _)| front));
            let Some(own) = written.find_map(|name| by_name.get(name)) else { continue };
            if seen.insert(&own.name) {
                open.extend(own.uses.iter().map(String::as_str));
            }
        }
        let is_there = |name: &&str| constants.contains(name) && !left.constants.contains(*name);
        seen.into_iter().filter(is_there).map(str::to_string).collect()
    }

    /// The places that can be to blame for what is wrong with these declarations, by how far they are: their own first, then those of what they use, and so on. Those that are left already are none.
    pub fn suspects(&self, declarations: &[String], left: &Left) -> Vec<Vec<u32>> {
        let mut by_name: BTreeMap<&str, (&Module, &Declared)> = BTreeMap::new();
        for module in self.modules.values() {
            by_name.extend(module.declared.iter().map(|own| (own.name.as_str(), (module, own))));
        }
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut open: Vec<&str> = declarations.iter().map(String::as_str).collect();
        let mut levels = Vec::new();
        while !open.is_empty() {
            let mut found = Vec::new();
            let mut next = Vec::new();
            for name in open {
                // What is made of a declaration has its name in front of its own.
                let written =
                    std::iter::successors(Some(name), |name| name.rsplit_once('.').map(|(front, _)| front));
                let Some(name) = written.into_iter().find(|name| by_name.contains_key(name)) else {
                    continue;
                };
                if !seen.insert(name) {
                    continue;
                }
                let (module, own) = by_name[name];
                let places = module.places.iter().filter(|place| place.declaration == own.name);
                found.extend(
                    places.map(|place| place.number).filter(|number| !left.places.contains_key(number)),
                );
                next.extend(own.uses.iter().map(String::as_str));
            }
            levels.push(found);
            open = next;
        }
        levels.retain(|level| !level.is_empty());
        levels
    }
}

/// What is wrong with a copy.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Blamed {
    /// Places that errors stand at, with these.
    pub places: BTreeMap<u32, String>,
    /// Declarations that have to be told that they end.
    pub ends: BTreeSet<String>,
    /// The declarations of a command that has an error at no place, with the error.
    pub near: Vec<(Vec<String>, String)>,
}

impl Left {
    /// Leave these too; whether there are any.
    pub fn leave(&mut self, blamed: &Blamed) -> bool {
        self.places.extend(blamed.places.iter().map(|(number, why)| (*number, why.clone())));
        self.ends.extend(blamed.ends.iter().cloned());
        !blamed.places.is_empty() || !blamed.ends.is_empty()
    }

    /// What is left in another module, too.
    pub fn join(&mut self, other: Left) {
        self.places.extend(other.places);
        self.ends.extend(other.ends);
        self.constants.extend(other.constants);
    }
}

/// Whether Lean says that it can't see that something ends.
fn is_about_its_end(what: &str) -> bool {
    [
        "fail to show termination",
        "failed to prove termination",
        "unused `decreasing_by`",
        "structural recursion cannot be used",
    ]
    .iter()
    .any(|words| what.contains(words))
}

impl Module {
    /// The copy, and what stands where in it.
    fn copy(&self, left: &Left) -> (String, Stands) {
        let mut pieces: Vec<Piece<'_>> = Vec::new();
        pieces.extend(
            self.places.iter().filter(|own| !left.places.contains_key(&own.number)).map(Piece::Place),
        );
        pieces.extend(self.others.iter().map(|own| Piece::Other(own.from, own.to, &own.now)));
        let ends =
            self.declared.iter().filter(|own| left.ends.contains(&own.name)).filter_map(|own| own.ends);
        pieces.extend(ends.map(|(from, to)| {
            // At the value's end, or in place of a `decreasing_by` that is there.
            Piece::Other(
                from,
                to,
                if from == to { "\ndecreasing_by all_goals sorry" } else { "decreasing_by all_goals sorry" },
            )
        }));
        for own in self.constants.iter().filter(|own| !left.constants.contains(&own.declaration)) {
            // One without places is what it was, however it's written.
            let has_places = self.places.iter().any(|place| {
                place.declaration == own.declaration && !left.places.contains_key(&place.number)
            });
            if has_places {
                pieces.push(Piece::Other(own.behind, own.behind, "._now (_ : Unit)"));
                pieces.push(Piece::Other(own.to, own.to, &own.now));
            }
        }
        // The outer one first, and of a place and a proof with the same words the place.
        pieces.sort_by_key(|own| (own.from(), std::cmp::Reverse(own.to()), matches!(own, Piece::Other(..))));
        let mut stands = Stands::default();
        let mut out = String::from(FRONT);
        self.write(&mut out, 0, self.text.len(), &pieces, &mut stands, true);
        (out, stands)
    }

    /// Write the text between two bytes with the pieces that are there.
    fn write(
        &self,
        out: &mut String,
        from: usize,
        to: usize,
        pieces: &[Piece<'_>],
        stands: &mut Stands,
        is_outside: bool,
    ) {
        let mut at = from;
        let mut rest = pieces;
        while let Some((piece, others)) = rest.split_first() {
            // One without words stands beside what begins or ends there.
            let is_within = |own: &&Piece<'_>| own.from() < piece.to() && own.to() <= piece.to();
            let count = others.iter().take_while(is_within).count();
            let (within, behind) = others.split_at(count);
            rest = behind;
            out.push_str(&self.text[at..piece.from()]);
            at = piece.to();
            match piece {
                Piece::Other(_, _, now) => out.push_str(now),
                Piece::Place(own) => {
                    let first = out.len();
                    // Several lines keep their columns: they begin with one of their own, with as much space as was in front of them.
                    let line = &self.text[..own.from];
                    let column = line.len() - line.rfind('\n').map_or(0, |at| at + 1);
                    let space = if self.text[own.from..own.to].contains('\n') {
                        format!("\n{}", " ".repeat(column))
                    } else {
                        String::new()
                    };
                    let now = if own.is_step && own.now.is_empty() { "pure ()" } else { &own.now };
                    let number = own.number;
                    let _ = match own.is_step {
                        true => write!(out, "if Mutate.at {number} then {now} else {{ {space}"),
                        false => write!(out, "(if Mutate.at {number} then ({now}) else ({space}"),
                    };
                    self.write(out, own.from, own.to, within, stands, false);
                    out.push_str(if own.is_step { " }" } else { "))" });
                    stands.places.push((number, first, out.len()));
                }
            }
            if is_outside {
                stands.behind.push((piece.to(), out.len()));
            }
        }
        out.push_str(&self.text[at..to]);
    }
}

/// What isn't as it is written.
#[derive(Clone, Copy, Debug)]
enum Piece<'a> {
    Place(&'a Place),
    Other(usize, usize, &'a str),
}

impl Piece<'_> {
    fn from(&self) -> usize {
        match self {
            Piece::Place(own) => own.from,
            Piece::Other(from, ..) => *from,
        }
    }

    fn to(&self) -> usize {
        match self {
            Piece::Place(own) => own.to,
            Piece::Other(_, to, _) => *to,
        }
    }
}

impl Place {
    fn mutation(&self, broken: Option<String>) -> Mutation {
        Mutation {
            number: self.number,
            declaration: self.declaration.clone(),
            kind: self.kind,
            at: self.at,
            was: self.was.clone(),
            now: self.now.clone(),
            place: format!("{}:{}", file_of(&self.module), self.line),
            broken,
            texts: None,
        }
    }
}

pub fn file_of(module: &str) -> String {
    format!("{}.lean", module.replace('.', "/"))
}

/// What `\n`, `\t` and `\\` stand for in a field.
fn unescaped(field: &str) -> String {
    let mut out = String::new();
    let mut characters = field.chars();
    while let Some(c) = characters.next() {
        out.push(match c {
            '\\' => match characters.next() {
                Some('n') => '\n',
                Some('t') => '\t',
                Some(other) => other,
                None => '\\',
            },
            c => c,
        });
    }
    out
}

/// What Lean says of a file with `--json`, its errors alone.
pub fn errors(said: &str) -> Result<Vec<Failed>> {
    let mut found = Vec::new();
    for line in said.lines().filter(|line| line.starts_with('{')) {
        let own: serde_json::Value = serde_json::from_str(line).with_context(|| format!("`{line}`"))?;
        if own["severity"] == "error" {
            let number = |name: &str| {
                usize::try_from(own["pos"][name].as_u64().unwrap_or_default()).unwrap_or_default()
            };
            let what = own["data"].as_str().unwrap_or_default().to_string();
            found.push(Failed { line: number("line"), column: number("column"), what });
        }
    }
    Ok(found)
}

/// The byte of a character of a line.
fn byte_of(text: &str, line: usize, column: usize) -> usize {
    let before: usize = text.split_inclusive('\n').take(line.saturating_sub(1)).map(str::len).sum();
    let own = text.split_inclusive('\n').nth(line.saturating_sub(1)).unwrap_or_default();
    before + own.chars().take(column).map(char::len_utf8).sum::<usize>()
}

/// How many groups of suspects are tried at the same time at first, and into how many one is taken apart that has a culprit.
const GROUPS: usize = 32;
const PARTS: usize = 8;

/// Which of some suspects have to be left so that something builds: `builds` says whether it does with these left. The nearest ones are asked first. It is asked with one group of them made and all others left, for many groups at the same time, and a group with which it
/// doesn't build is taken apart, so that each is tried by itself that isn't in a good one.
pub fn culprits(levels: &[Vec<u32>], builds: &(dyn Fn(&[u32]) -> Result<bool> + Sync)) -> Result<Vec<u32>> {
    let mut all: Vec<u32> = Vec::new();
    let mut is_good = false;
    for level in levels {
        all.extend(level);
        is_good = builds(&all)?;
        if is_good {
            break;
        }
    }
    ensure!(is_good, "it does not build without {} changes either", all.len());
    let mut found: Vec<u32> = Vec::new();
    let mut groups: Vec<Vec<u32>> =
        all.chunks(all.len().div_ceil(GROUPS).max(1)).map(<[u32]>::to_vec).collect();
    while !groups.is_empty() {
        let without =
            |group: &Vec<u32>| all.iter().copied().filter(|own| !group.contains(own)).collect::<Vec<_>>();
        let are_good = in_parallel(&groups, |group| builds(&without(group)));
        let mut next = Vec::new();
        for (group, is_good) in groups.iter().zip(are_good) {
            match &group[..] {
                _ if is_good? => {}
                [one] => found.push(*one),
                _ => next.extend(group.chunks(group.len().div_ceil(PARTS)).map(<[u32]>::to_vec)),
            }
        }
        groups = next;
    }
    // Some can be good each by itself and not together: one after the other then. With `found` and all of `open` left it builds.
    let mut open: Vec<u32> = all.into_iter().filter(|own| !found.contains(own)).collect();
    while !builds(&found)? {
        // The smallest part at the front of `open` with which it builds has one that is to blame at its end.
        let (mut least, mut most) = (1, open.len());
        while least < most {
            let middle = (least + most) / 2;
            match builds(&[&found[..], &open[..middle]].concat())? {
                true => most = middle,
                false => least = middle + 1,
            }
        }
        found.push(open[most - 1]);
        open.truncate(most - 1);
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::processes;
    use crate::repo::Repo;
    use crate::stock::Toolchain;

    /// A module with these lines, which Lean has built, with what the program finds there; and what Lean says is wrong with a text that stands for it.
    struct Tried {
        directory: std::path::PathBuf,
        repo: Repo,
        toolchain: Toolchain,
        found: Found,
    }

    impl Tried {
        fn of(name: &str, source: &str) -> Tried {
            let repo = Repo::find().unwrap();
            let toolchain = Toolchain::pinned(&repo).unwrap();
            let directory =
                std::env::temp_dir().join(format!("lean-web-mutated-{name}-{}", std::process::id()));
            std::fs::create_dir_all(directory.join("Mutate")).unwrap();
            let build = |file: &str, text: &str| {
                let path = directory.join(file);
                std::fs::write(&path, text).unwrap();
                let mut command = toolchain.on(&repo, &toolchain.program("lean"), &directory);
                command.current_dir(&directory).arg("-o").arg(path.with_extension("olean")).arg(file);
                let output = command.output().unwrap();
                assert!(output.status.success(), "{output:?}");
            };
            build("Mutate/Choose.lean", CHOOSE);
            build("One.lean", source);
            let input = format!("{}\tOne\tplaces\n", directory.join("One.lean").display());
            let mut command = toolchain.on(&repo, &toolchain.program("lean"), &directory);
            let said = processes::answer(command.arg("--run").arg(repo.path(PROGRAM)), &input).unwrap();
            let texts = BTreeMap::from([("One".to_string(), source.to_string())]);
            let found = Found::read(&said, &texts).unwrap();
            Tried { directory, repo, toolchain, found }
        }

        /// Each change as `<name>: <was> -> <now>`.
        fn shown(&self) -> Vec<String> {
            let show =
                |own: Mutation| format!("{}: {} -> {}", own.name(), own.was.replace('\n', "⏎"), own.now);
            self.found.mutations(&Left::default()).into_iter().map(show).collect()
        }

        fn errors(&self, text: &str) -> Vec<Failed> {
            // Several can be asked at once.
            let path = self.directory.join(format!("Copy{:x}.lean", text.len()));
            let path = path
                .with_file_name(format!("{:?}.lean", std::thread::current().id()).replace(['(', ')'], ""));
            std::fs::write(&path, text).unwrap();
            let mut command = self.toolchain.on(&self.repo, &self.toolchain.program("lean"), &self.directory);
            let output = command.arg("--json").arg(&path).output().unwrap();
            errors(&String::from_utf8_lossy(&output.stdout)).unwrap()
        }

        /// What a program with these lines behind the copy prints, with this change.
        fn printed(&self, left: &Left, number: u32, more: &str) -> String {
            let path = self.directory.join("Run.lean");
            std::fs::write(&path, self.found.copy("One", left).unwrap() + more).unwrap();
            let mut command = self.toolchain.on(&self.repo, &self.toolchain.program("lean"), &self.directory);
            command.current_dir(&self.directory);
            let output = command
                .arg("--run")
                .arg(&path)
                .env("LEAN_WEB_MUTATION", number.to_string())
                .output()
                .unwrap();
            String::from_utf8_lossy(&output.stdout).lines().last().unwrap_or_default().to_string()
        }
    }

    impl Drop for Tried {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.directory);
        }
    }

    /// spec 004 FR13: the single changes of a definition are a step left out, a condition turned around, two operands exchanged and a comparison with its border, a number and a truth value as the next one, a read that stops as one that
    /// doesn't, a return before the step before it, and an early error left out. Types, patterns, proofs and what a proof is about have none, a commutative operation isn't exchanged, and a value that somebody takes is no step.
    #[test]
    fn single_changes_are_found() {
        let tried = Tried::of(
            "kinds",
            "namespace A\n\
             def f (n : Nat) (xs : Array Nat) : Except String Nat := do\n  let mut i := 0\n  if n < 2 then throw \"small\"\n  i := i + n * n\n  let x ← pure xs[n]!\n  return i - x\n\
             end A\n\
             theorem f_is : 1 + 1 = 2 := rfl\n\
             def Three : Type := Fin 3\n\
             instance (n : Nat) : Decidable (n < 3) := inferInstance\n\
             set_option maxRecDepth 1000 in\n\
             def g (b : Bool) (v : Vector Nat 3) (n : Nat) (h : n < 3) : Nat := if b && true then v[n] else (v[n]'h)\n",
        );
        assert_eq!(
            tried.shown(),
            [
                "A.f neighbor/1: 0 -> 1",
                "A.f step/1: if n < 2 then throw \"small\" -> ",
                "A.f condition/1: n < 2 -> !(n < 2)",
                "A.f exchange/1: n < 2 -> (2) < (n)",
                "A.f exchange/2: n < 2 -> (n) ≤ (2)",
                "A.f neighbor/2: 2 -> 3",
                "A.f neighbor/3: 2 -> 1",
                "A.f early/1: throw \"small\" -> ",
                "A.f step/2: i := i + n * n -> ",
                "A.f exchange/3: i - x -> (x) - (i)",
                "g condition/1: b && true -> !(b && true)",
                "g condition/2: b && true -> (b) || (true)",
                "g neighbor/1: true -> false",
            ]
            .map(str::to_string)
        );
        let copy = tried.found.copy("One", &Left::default()).unwrap();
        // One build has them all, each for itself, and what was proved is not proved again.
        assert!(copy.contains("if Mutate.at 9 then pure () else { i := i + n * n }"), "{copy}");
        assert!(copy.contains("theorem f_is : 1 + 1 = 2 := by sorry"), "{copy}");
        assert_eq!(tried.errors(&copy), []);
        let ask = "\ndef main : IO Unit := IO.println (repr (A.f 3 #[1, 2, 3, 4]))\n";
        let with = |number| tried.printed(&Left::default(), number, ask);
        assert_eq!(
            [with(0), with(3), with(9), with(10)],
            ["Except.ok 5", "Except.error \"small\"", "Except.ok 0", "Except.ok 0"]
        );
    }

    /// spec 004 FR13: a value that a program works out while it starts, whatever it's asked, is worked out in the copy when somebody needs it, so that only these runs come to its places. For the kernel and for a type it's the same value, and one that has
    /// an attribute about how it runs, or is one of several, stays as it is.
    #[test]
    fn a_value_is_reached_by_who_needs_it() {
        let tried = Tried::of(
            "values",
            "structure Rules where\n  least : Nat := 3\n  most : Nat\n\
             def Rules.first : Rules where\n  most := 7\n\
             abbrev Rules.second : Rules := { Rules.first with least := 1 }\n\
             private def table : Array Nat := #[2, 4]\n\
             @[noinline] def slow : Nat := 5\n\
             theorem is : Rules.second.most = 7 := rfl\n\
             def ask (what : Nat) : Nat := match what with\n  | 0 => Rules.first.least\n  | 1 => Rules.second.most\n  | 2 => table[1]!\n  | _ => slow\n",
        );
        let copy = tried.found.copy("One", &Left::default()).unwrap();
        assert_eq!(tried.errors(&copy), []);
        assert!(copy.contains("def Rules.first._now (_ : Unit) : Rules where"), "{copy}");
        assert!(
            copy.contains("\n@[macro_inline] private def table : Array Nat := table._now ()\n"),
            "{copy}"
        );
        assert!(copy.contains("@[noinline] def slow : Nat := (if Mutate.at"), "{copy}");
        let number = |name: &str| {
            let all = tried.found.mutations(&Left::default());
            all.iter().find(|own| own.name() == name).unwrap_or_else(|| panic!("{name}: {all:#?}")).number
        };
        let reached = |what: usize| {
            let file = tried.directory.join(format!("reached-{what}"));
            let more = format!(
                "\ndef main : IO Unit := do\n  IO.FS.writeFile \"{0}\" \"\"\n  IO.println (ask {what})\n",
                file.display()
            );
            assert!(!tried.printed(&Left::default(), 0, &more).is_empty());
            let path = tried.directory.join("Run.lean");
            let mut command =
                tried.toolchain.on(&tried.repo, &tried.toolchain.program("lean"), &tried.directory);
            command.current_dir(&tried.directory).arg("--run").arg(&path).env("LEAN_WEB_REACHED", &file);
            assert!(command.output().unwrap().status.success());
            let text = std::fs::read_to_string(&file).unwrap();
            text.lines().map(|line| line.parse::<u32>().unwrap()).collect::<BTreeSet<_>>()
        };
        let [first, second, third] = [reached(0), reached(1), reached(2)];
        assert!(
            first.contains(&number("Rules.first neighbor/1"))
                && !first.contains(&number("Rules.second neighbor/1"))
        );
        assert!(second.contains(&number("Rules.first neighbor/1")));
        assert!(
            third.contains(&number("table neighbor/1")) && !third.contains(&number("Rules.first neighbor/1"))
        );
        // Left as it is, it has its places all the same.
        let left = Left { constants: BTreeSet::from(["table".to_string()]), ..Left::default() };
        let copy = tried.found.copy("One", &left).unwrap();
        assert!(copy.contains("private def table : Array Nat := #[(if Mutate.at"), "{copy}");
        assert_eq!(
            tried.found.values(&["ask".to_string()], &left).into_iter().collect::<Vec<_>>(),
            ["Rules.first", "Rules.second"]
        );
    }

    /// spec 004 FR13: what only a statement or a proof uses, and what that uses, is told from what a program comes to: by its calls, through what is compiled for a recursive definition, by what runs in the place of another, and by the value that a field has when
    /// nobody says one. What nothing uses at all is neither.
    #[test]
    fn what_only_theorems_use_is_named() {
        let tried = Tried::of(
            "of-theorems",
            "def half (n : Nat) : Nat := n / 2\n\
             def count (n : Nat) : Nat := if h : n = 0 then 0 else 1 + count (half n)\n\
             termination_by n\ndecreasing_by unfold half; omega\n\
             def fast (n : Nat) : Nat := n + 1\n\
             @[implemented_by fast] def slow (n : Nat) : Nat := 1 + n\n\
             def most : Nat := 7\n\
             structure Rules where\n  most : Nat := most\n\
             def bound (n : Nat) : Nat := n + 3\n\
             def weight (n : Nat) : Nat := 2 * bound n\n\
             def unused (n : Nat) : Nat := n + 4\n\
             def given (n : Nat) : Nat := n + 5\n\
             theorem one (n : Nat) : n ≤ weight n := by unfold weight bound; omega\n\
             theorem two : ∃ n, 5 < n := ⟨given 1, by decide⟩\n\
             theorem three (n : Nat) : half n ≤ n := by unfold half; omega\n\
             def main : IO Unit := IO.println (repr (count 9 + slow 1 + ({} : Rules).most))\n",
        );
        let all: Vec<&str> = tried.found.of_theorems.iter().map(String::as_str).collect();
        assert_eq!(all, ["bound", "given", "weight"]);
        assert!(tried.found.definitions()["weight"].contains("2 * bound n"));
    }

    /// spec 004 FR13: a place that is left as it is keeps its number, and the text there stays as it was, with the places inside of it.
    #[test]
    fn a_place_can_be_left_as_it_is() {
        let tried = Tried::of("left", "def f (a b : Nat) : Nat := a - (b / 2)\n");
        let copy = tried.found.copy("One", &Left::default()).unwrap();
        assert!(copy.contains("(if Mutate.at 1 then (((b / 2)) - (a)) else (a - ("), "{copy}");
        let left =
            Left { places: [1, 4].map(|number| (number, "why".to_string())).into(), ..Left::default() };
        let copy = tried.found.copy("One", &left).unwrap();
        assert!(
            copy.contains(
                ":= a - ((if Mutate.at 2 then ((2) / (b)) else (b / (if Mutate.at 3 then (3) else (2)))))"
            ),
            "{copy}"
        );
        let broken: Vec<Option<String>> =
            tried.found.mutations(&left).into_iter().map(|own| own.broken).collect();
        assert_eq!(broken, [Some("why".to_string()), None, None, Some("why".to_string())]);
    }

    /// spec 004 FR13: a change that doesn't type is found by where Lean says that the error is. One where the error stands at no place is found among those of the declaration and of what it uses, and every other one stays. What a proof was needed for,
    /// that something ends, is said without one.
    #[test]
    fn what_does_not_type_is_left_alone() {
        let tried = Tried::of(
            "wrong",
            "def size : Nat := 3\n\
             def first (v : Vector Nat 3) : Nat := v[0] + 1\n\
             abbrev P : Nat → Prop := fun n => n = 4\n\
             def four : { n : Nat // P n } := ⟨4, rfl⟩\n\
             def down (n : Nat) : Nat := if h : n = 0 then 0 else down (n - 1) + 1\ntermination_by n\ndecreasing_by omega\n\
             def two (o : Option Nat) : Nat := (some 3 <|> o).get rfl\n",
        );
        let mut left = Left::default();
        for _ in 0..9 {
            let text = tried.found.copy("One", &left).unwrap();
            let errors = tried.errors(&text);
            if errors.is_empty() {
                break;
            }
            let blamed = tried.found.to_blame("One", &left, &errors).unwrap();
            if left.leave(&blamed) {
                continue;
            }
            let (declarations, why) = &blamed.near[0];
            let builds = |own: &[u32]| {
                let mut all = left.clone();
                all.places.extend(own.iter().map(|number| (*number, why.clone())));
                let errors = tried.errors(&tried.found.copy("One", &all)?);
                Ok(!tried
                    .found
                    .to_blame("One", &all, &errors)?
                    .near
                    .iter()
                    .any(|(own, _)| own == declarations))
            };
            let culprits = culprits(&tried.found.suspects(declarations, &left), &builds).unwrap();
            left.places.extend(culprits.into_iter().map(|number| (number, why.clone())));
        }
        assert_eq!(tried.errors(&tried.found.copy("One", &left).unwrap()), []);
        let all = tried.found.mutations(&left);
        let is_made = |name: &str| all.iter().any(|own| own.name() == name && own.broken.is_none());
        // Those of what has no error are all there.
        assert!(is_made("size neighbor/1") && is_made("first neighbor/1"), "{all:#?}");
        assert!(is_made("down exchange/1") && is_made("down neighbor/1"), "{all:#?}");
    }

    /// spec 004 FR13: of several suspects those are left without which something doesn't build, each for itself, and no other one; those that are nearer are asked first.
    #[test]
    fn only_culprits_are_left() {
        let asked = std::sync::atomic::AtomicUsize::new(0);
        let builds = |left: &[u32]| {
            asked.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            // Two are wrong each for itself, and of two others only one can be made.
            Ok([3, 9].iter().all(|own| left.contains(own)) && [20, 70].iter().any(|own| left.contains(own)))
        };
        let near: Vec<u32> = (1..8).collect();
        let far: Vec<u32> = (8..100).collect();
        let mut found = culprits(&[near.clone(), far, vec![200]], &builds).unwrap();
        found.sort_unstable();
        assert!(found == [3, 9, 20] || found == [3, 9, 70], "{found:?}");
        assert!(asked.into_inner() < 60);
        assert!(
            culprits(&[near], &|_| Ok(false)).unwrap_err().to_string().contains("without 7 changes either")
        );
        assert_eq!(culprits(&[vec![1, 2]], &|_| Ok(true)).unwrap(), Vec::<u32>::new());
    }

    /// spec 004 FR13: where Lean says that an error is: a line from 1 on, and a character from 0 on.
    #[test]
    fn errors_have_their_places() {
        let said = "{\"severity\":\"warning\",\"data\":\"w\",\"pos\":{\"line\":1,\"column\":0}}\n\
                    {\"severity\":\"error\",\"data\":\"type mismatch: a\\n  b\",\"pos\":{\"line\":2,\"column\":4}}\n";
        assert_eq!(
            errors(said).unwrap(),
            [Failed { line: 2, column: 4, what: "type mismatch: a\n  b".into() }]
        );
        let text = "x\n∀ aé b\n";
        assert_eq!(&text[byte_of(text, 2, 4)..], " b\n");
        assert_eq!(unescaped("a\\nb\\\\n\\t"), "a\nb\\n\t");
    }
}
