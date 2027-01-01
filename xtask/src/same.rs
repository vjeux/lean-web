//! Single changes of a text's Lean that nobody can tell from the original (spec 004 FR13): `tests/measured/<entry>/same.toml` has a line for each, with the reason. It counts when a lane has signed it that isn't the entry's own, and as long as the
//! definition that the change is in stays as it was then. `cargo xtask mutate --show <entry>` prints those that wait for that, each with its definition, and `--sign <lane>` signs them.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::mutations::Mutation;
use serde::Deserialize;
use units::marks::number_of;

use crate::repo::Repo;

/// The head of the file.
const HEAD: &str = "\
# Single changes of this entry's Lean that nobody can tell from the original (spec 004 FR13), a line for each by its name: what was there and what is there with the change, why no input shows a difference, and the lane that has read the line, with a number
# of the definition and of the line as they were then. `cargo xtask mutate --sign <lane> <entry>` writes the last two. A lane writes `why` for its own text, and another one reads it.
";

/// A line.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Line {
    pub was: String,
    pub now: String,
    pub why: String,
    #[serde(default)]
    by: Option<String>,
    #[serde(default)]
    number: Option<String>,
}

impl Line {
    /// Of a change that nobody has said anything of, for who writes why: a line without that is none yet.
    pub fn of(own: &Mutation) -> Line {
        Line { was: own.was.clone(), now: own.now.clone(), why: String::new(), by: None, number: None }
    }

    /// The line itself. What JSON writes of a text is a string of TOML too.
    pub fn show(&self, name: &str) -> Result<String> {
        let said = |text: &str| serde_json::to_string(text);
        let Line { was, now, why, by, number } = self;
        let mut out =
            format!("{} = {{ was = {}, now = {}, why = {}", said(name)?, said(was)?, said(now)?, said(why)?);
        if let (Some(by), Some(number)) = (by, number) {
            let _ = write!(out, ", by = {}, number = {}", said(by)?, said(number)?);
        }
        Ok(out + " }\n")
    }
}

/// How a change stands that nothing has noticed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stands {
    /// Nobody has said anything of it.
    Open,
    /// It has a line, and nobody has signed that as it is now.
    Waits,
    /// Another lane has signed that nobody can tell it from the original.
    Same,
}

/// The lines of an entry, by the names of the changes: `Compression.Kraft.sum neighbor/2`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Same(BTreeMap<String, Line>);

/// What the file of an entry is called, beside the record of its mutations.
pub const FILE: &str = "same.toml";

/// Where the lines of an entry are.
pub fn file(entry: &str) -> String {
    format!("tests/measured/{entry}/{FILE}")
}

/// The declarations of an entry's modules, each with its text.
pub type Definitions = BTreeMap<String, String>;

/// The changes of an entry by their names. One whose name another one has too isn't there, for no line can say which of them it is about.
pub fn by_name<'a>(all: impl IntoIterator<Item = &'a Mutation>) -> BTreeMap<String, Mutation> {
    let mut found: BTreeMap<String, Vec<&Mutation>> = BTreeMap::new();
    all.into_iter().for_each(|own| found.entry(own.name()).or_default().push(own));
    let only = |(name, own): (String, Vec<&Mutation>)| match own[..] {
        [one] => Some((name, one.clone())),
        _ => None,
    };
    found.into_iter().filter_map(only).collect()
}

/// What a line is about: the declaration that the change is in, and those that its reason names between backticks, for it rests on these. Such a name can leave out what it has in common with the first one, as in Lean.
pub fn rests_on<'a>(declaration: &str, line: &Line, all: &'a Definitions) -> Vec<(&'a str, &'a str)> {
    let above: Vec<&str> = declaration.match_indices('.').rev().map(|(at, _)| &declaration[..=at]).collect();
    let of = |name: &str| {
        let mut names = above.iter().map(|above| format!("{above}{name}")).chain([name.to_string()]);
        names.find_map(|name| all.get_key_value(&name))
    };
    let named = line.why.split('`').skip(1).step_by(2).filter_map(of);
    let mut seen = BTreeSet::new();
    let found = all.get_key_value(declaration).into_iter().chain(named);
    found.filter(|(name, _)| seen.insert(*name)).map(|(name, text)| (name.as_str(), text.as_str())).collect()
}

/// A number of these declarations without their comments and the space around their words, of the change, and of the reason: what a reader has held to each other.
fn number(own: &Mutation, line: &Line, all: &Definitions) -> String {
    let mut parts: Vec<String> = Vec::new();
    for (_, text) in rests_on(&own.declaration, line, all) {
        let split = units::lean::split(text);
        parts.push(split.code.split_whitespace().collect::<Vec<_>>().join(" "));
        parts.extend(split.literals.into_iter().map(|own| own.text));
    }
    parts.extend([&own.name(), &line.was, &line.now, &line.why].map(|part| part.to_string()));
    format!("{:016x}", number_of(&parts.join("\n")))
}

impl Same {
    /// Those of a checkout, none when there is no file.
    pub fn of(repo: &Repo, entry: &str) -> Result<Same> {
        let path = repo.path(file(entry));
        if !path.is_file() {
            return Ok(Same::default());
        }
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        Same::read(&text).with_context(|| format!("reading {}", path.display()))
    }

    pub fn read(text: &str) -> Result<Same> {
        let lines: BTreeMap<String, Line> = toml::from_str(text)?;
        if let Some((name, _)) = lines.iter().find(|(_, line)| line.why.trim().is_empty()) {
            bail!("{name}: a line says why nobody can tell the change from the original");
        }
        Ok(Same(lines))
    }

    /// The changes whose line a lane has signed that is none of these, whatever Lean stands there now: a record can't count more.
    pub fn signed(&self, lanes: &BTreeSet<String>) -> BTreeSet<&str> {
        let is_signed =
            |line: &Line| line.number.is_some() && line.by.as_ref().is_some_and(|by| !lanes.contains(by));
        self.0.iter().filter(|(_, line)| is_signed(line)).map(|(name, _)| name.as_str()).collect()
    }

    /// The file, a line for each change.
    fn show(&self) -> Result<String> {
        let lines = self.0.iter().map(|(name, line)| line.show(name));
        Ok(HEAD.to_string() + &lines.collect::<Result<String>>()?)
    }

    pub fn write(&self, repo: &Repo, entry: &str) -> Result<()> {
        let path = repo.path(file(entry));
        std::fs::write(&path, self.show()?).with_context(|| format!("writing {}", path.display()))
    }

    /// How a change stands by these lines that nothing has noticed. `lanes` are those whose entry it is: nobody signs for himself.
    pub fn stands(&self, own: &Mutation, all: &Definitions, lanes: &BTreeSet<String>) -> Stands {
        let Some(line) = self.0.get(&own.name()).filter(|line| is_about(line, own)) else {
            return Stands::Open;
        };
        let is_signed = line.by.as_ref().is_some_and(|by| !lanes.contains(by))
            && line.number.as_ref() == Some(&number(own, line, all));
        if is_signed { Stands::Same } else { Stands::Waits }
    }

    /// The lines that say nothing that is so, each with why: of no change that there is, of another one than they say, or of one that something has noticed, which `noticed` gives by its name.
    pub fn wrong(
        &self,
        all: &BTreeMap<String, Mutation>,
        noticed: &BTreeMap<String, String>,
    ) -> Vec<(String, String)> {
        let why = |name: &String, line: &Line| match all.get(name) {
            None => Some("there is no such change any more".to_string()),
            Some(own) if !is_about(line, own) => {
                Some(format!("it is another change now, `{}` as `{}`", own.was, own.now))
            }
            Some(_) => noticed.get(name).map(|by| format!("{by} tells it from the original")),
        };
        self.0.iter().filter_map(|(name, line)| Some((name.clone(), why(name, line)?))).collect()
    }

    /// Say that a lane has read all the lines that wait, but for these. Gives how many that are.
    pub fn sign(
        &mut self,
        by: &str,
        lanes: &BTreeSet<String>,
        but: &[String],
        all: &BTreeMap<String, Mutation>,
        definitions: &Definitions,
    ) -> Result<usize> {
        ensure!(!lanes.contains(by), "{by} has written these, and another lane has to read them");
        if let Some(name) = but.iter().find(|name| !self.0.contains_key(*name)) {
            bail!("no line is about `{name}`");
        }
        let waits = |(name, line): &(&String, &Line)| {
            !but.contains(name)
                && all.get(*name).is_some_and(|own| {
                    is_about(line, own) && self.stands(own, definitions, lanes) == Stands::Waits
                })
        };
        let signed: Vec<(String, String)> = self
            .0
            .iter()
            .filter(waits)
            .map(|(name, line)| (name.clone(), number(&all[name], line, definitions)))
            .collect();
        for (name, number) in &signed {
            let line = self.0.get_mut(name).expect("it's one of them");
            (line.by, line.number) = (Some(by.to_string()), Some(number.clone()));
        }
        Ok(signed.len())
    }

    /// Every line, by the name of its change.
    pub fn lines(&self) -> impl Iterator<Item = (&String, &Line)> {
        self.0.iter()
    }

    /// Take these out.
    pub fn forget(&mut self, names: &[(String, String)]) {
        names.iter().for_each(|(name, _)| {
            self.0.remove(name);
        });
    }
}

/// Whether a line says what a change of its name does.
fn is_about(line: &Line, own: &Mutation) -> bool {
    line.was == own.was && line.now == own.now
}

#[cfg(test)]
mod tests {
    use conformance::mutations::Kind;

    use super::*;

    fn change(now: &str) -> Mutation {
        Mutation {
            number: 7,
            declaration: "A.f".into(),
            kind: Kind::Neighbor,
            at: 2,
            was: "1".into(),
            now: now.into(),
            place: "A.lean:3".into(),
            texts: None,
            broken: None,
        }
    }

    const LINE: &str = "\"A.f neighbor/2\" = { was = \"1\", now = \"2\", why = \"`g` has only\\nwhat is compared with 0\" }\n";

    /// What stands in the modules: the definition that the change is in, and one that its reason names.
    fn with(f: &str, g: &str) -> Definitions {
        [("A.f", f), ("A.g", g), ("f", "def f := 0\n")].map(|(name, text)| (name.into(), text.into())).into()
    }

    /// spec 004 FR13: a line counts when a lane has signed it that isn't the entry's own, and no more when the definition, one that the reason names, the change or the reason is another one. A comment changes nothing.
    #[test]
    fn a_line_counts_once_another_lane_has_signed_it() {
        let lanes = BTreeSet::from(["compression-unicode".to_string()]);
        let (f, g) =
            ("/-- One. -/\ndef f (n : Nat) : Nat := n + 1\n", "def g (n : Nat) : Bool := f n == 0\n");
        let mut same = Same::read(LINE).unwrap();
        let stands = |same: &Same, f: &str, g: &str| same.stands(&change("2"), &with(f, g), &lanes);
        assert_eq!(stands(&Same::default(), f, g), Stands::Open);
        assert_eq!(stands(&same, f, g), Stands::Waits);
        let all = BTreeMap::from([("A.f neighbor/2".to_string(), change("2"))]);
        // Nobody signs what is his own, and `but` is for what has a line.
        let but = |name: &str| [name.to_string()];
        assert!(same.sign("compression-unicode", &lanes, &[], &all, &with(f, g)).is_err());
        assert!(same.sign("coordinator", &lanes, &but("A.g step/1"), &all, &with(f, g)).is_err());
        assert_eq!(same.sign("coordinator", &lanes, &but("A.f neighbor/2"), &all, &with(f, g)).unwrap(), 0);
        assert_eq!(same.sign("coordinator", &lanes, &[], &all, &with(f, g)).unwrap(), 1);
        assert_eq!(same.sign("coordinator", &lanes, &[], &all, &with(f, g)).unwrap(), 0);
        // It is the same when it is written and read again.
        let text = same.show().unwrap();
        assert_eq!(text.lines().filter(|line| !line.starts_with('#')).count(), 1, "{text}");
        let again = Same::read(&text).unwrap();
        assert_eq!(again, same);
        assert_eq!(stands(&again, f, g), Stands::Same);
        let same_words = "/-- Another comment. -/\ndef f (n : Nat) : Nat :=\n  n + 1\n";
        assert_eq!(stands(&again, same_words, g), Stands::Same);
        assert_eq!(stands(&again, "def f (n : Nat) : Nat := n + 2\n", g), Stands::Waits);
        assert_eq!(stands(&again, f, "def g (n : Nat) : Bool := f n == 1\n"), Stands::Waits);
        assert_eq!(again.stands(&change("0"), &with(f, g), &lanes), Stands::Open);
        let other = Same::read(&text.replace("compared with 0", "compared with 1")).unwrap();
        assert_eq!(stands(&other, f, g), Stands::Waits);
        // One that the lane itself has signed says nothing.
        let other = Same::read(&text.replace("coordinator", "compression-unicode")).unwrap();
        assert_eq!(stands(&other, f, g), Stands::Waits);
        assert_eq!([again.signed(&lanes).len(), other.signed(&lanes).len()], [1, 0]);
    }

    /// spec 004 FR13: a line of a change that isn't there, that is another one now, or that something notices is wrong, and goes.
    #[test]
    fn a_line_that_is_not_so_is_named() {
        let same = Same::read(LINE).unwrap();
        let wrong = |now: Option<&str>, noticed: Option<&str>| -> Vec<String> {
            let name = "A.f neighbor/2".to_string();
            let all = now.map(|now| (name.clone(), change(now))).into_iter().collect();
            let noticed = noticed.map(|by| (name.clone(), by.to_string())).into_iter().collect();
            let wrong = same.wrong(&all, &noticed);
            let mut left = same.clone();
            left.forget(&wrong);
            assert_eq!(left.lines().count(), 1 - wrong.len());
            wrong.into_iter().map(|(_, why)| why).collect()
        };
        assert_eq!(wrong(Some("2"), None), [""; 0]);
        assert_eq!(wrong(None, None), ["there is no such change any more"]);
        assert_eq!(wrong(Some("0"), None), ["it is another change now, `1` as `0`"]);
        assert_eq!(wrong(Some("2"), Some("case 3 of s/a")), ["case 3 of s/a tells it from the original"]);
    }

    /// spec 004 FR13: what is open is written down as the lines that are missing, each without its reason, and none of these counts before it has one. Two changes of one name have none.
    #[test]
    fn what_is_open_is_a_line_without_its_reason() {
        let open = Line::of(&change("2")).show("A.f neighbor/2").unwrap();
        assert_eq!(open, "\"A.f neighbor/2\" = { was = \"1\", now = \"2\", why = \"\" }\n");
        assert!(Same::read(&open).unwrap_err().to_string().starts_with("A.f neighbor/2: a line says why"));
        let said = open.replace("why = \"\"", "why = \"so\"");
        assert!(Same::read(&said).unwrap().signed(&BTreeSet::new()).is_empty());
        assert_eq!(by_name(&[change("2")]).len(), 1);
        assert_eq!(by_name(&[change("2"), change("0")]).len(), 0);
    }

    /// spec 004 FR13: a reason rests on what it names, by the names that Lean would find from where the change is.
    #[test]
    fn a_reason_rests_on_what_it_names() {
        let all = with("def f := 1\n", "def g := 2\n");
        let on = |why: &str| -> Vec<String> {
            let line = Line { why: why.into(), ..Line::of(&change("2")) };
            rests_on("A.f", &line, &all).into_iter().map(|(name, _)| name.to_string()).collect()
        };
        assert_eq!(on("nobody asks"), ["A.f"]);
        assert_eq!(on("`g` and `f` and `n + 1`, as `A.g` says"), ["A.f", "A.g"]);
    }
}
