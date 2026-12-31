//! What browsers say of the objects that Web IDL makes for them: `tests/idl/window.txt` and `worker.txt`, written from the answers of the page beside them. A name stands in brackets, with those who have it
//! unless all do, and under it a line for each path below it:
//!
//! ```text
//! [URL]
//! = URL wc
//! 's prototype = Function.prototype
//! .length = 1 c
//! .prototype.host = get "get host"/0, set "set host"/1 ec
//! .prototype.somethingElse = "somethingElse"/0 wec  (chromium)
//! ```
//!
//! A line without browsers is what all of them say that have the name. `expressions.txt` has expressions about which all say the same, each with that under it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::Value;

/// The browsers, in the order in which they are named.
pub const BROWSERS: [&str; 3] = ["chromium", "firefox", "webkit"];

/// The realms that are asked, each with a file of its name.
pub const SCOPES: [&str; 2] = ["window", "worker"];

pub const EXPRESSIONS: &str = "expressions.txt";

/// Some of the browsers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Who([bool; 3]);

impl Who {
    pub const ALL: Who = Who([true; 3]);

    fn one(i: usize) -> Who {
        let mut who = Who::default();
        who.0[i] = true;
        who
    }

    fn add(&mut self, other: Who) {
        self.0.iter_mut().zip(other.0).for_each(|(own, other)| *own |= other);
    }

    fn read(names: &str) -> Option<Who> {
        let mut who = Who::default();
        for name in names.split(", ") {
            who.add(Who::one(BROWSERS.iter().position(|known| *known == name)?));
        }
        Some(who)
    }
}

impl fmt::Display for Who {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names: Vec<&str> =
            BROWSERS.iter().zip(self.0).filter(|(_, is)| *is).map(|(name, _)| *name).collect();
        f.write_str(&names.join(", "))
    }
}

/// What stands under one name of the global object.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Named {
    /// Who has the name.
    pub who: Who,
    /// What is at each path, without the name in front of it, and who says so.
    pub facts: BTreeMap<String, BTreeMap<String, Who>>,
}

impl Named {
    /// Who has something at a path.
    pub fn who_has(&self, path: &str) -> Who {
        let mut who = Who::default();
        self.facts.get(path).into_iter().flat_map(BTreeMap::values).for_each(|own| who.add(*own));
        who
    }
}

pub type Names = BTreeMap<String, Named>;

/// The pairs of a path and what is there, as `asked` of `objects.js` gives them.
pub fn pairs(facts: &Value) -> Result<Vec<(&str, &str)>> {
    fn pair(fact: &Value) -> Option<(&str, &str)> {
        Some((fact.get(0)?.as_str()?, fact.get(1)?.as_str()?))
    }
    let facts = facts.as_array().context("no list of facts")?;
    facts.iter().map(|fact| pair(fact).with_context(|| format!("`{fact}` is no fact"))).collect()
}

/// A path without the name in front of it: nothing for the name itself.
pub fn below<'a>(name: &str, path: &'a str) -> Result<&'a str> {
    path.strip_prefix(name).with_context(|| format!("`{path}` is not below `{name}`"))
}

/// Takes what a browser says of a scope.
fn add(names: &mut Names, browser: usize, said: &Value) -> Result<()> {
    for (name, facts) in said.as_object().with_context(|| format!("no names, but `{said}`"))? {
        let own = names.entry(name.clone()).or_default();
        own.who.add(Who::one(browser));
        for (path, value) in pairs(facts)? {
            ensure!(!value.contains('\n') && !value.contains("  ("), "`{value}` has no place on a line");
            let values = own.facts.entry(below(name, path)?.to_string()).or_default();
            values.entry(value.to_string()).or_default().add(Who::one(browser));
        }
    }
    Ok(())
}

/// The file of a scope, without its head.
fn print(names: &Names) -> String {
    let by = |who: Who, all: Who, before: &str, behind: &str| {
        if who == all { String::new() } else { format!("{before}{who}{behind}") }
    };
    let mut text = String::new();
    for (name, own) in names {
        text += &format!("\n[{name}]{}\n", by(own.who, Who::ALL, " ", ""));
        for (path, values) in &own.facts {
            for (value, who) in values {
                let space = if path.is_empty() { "" } else { " " };
                text += &format!("{path}{space}= {value}{}\n", by(*who, own.who, "  (", ")"));
            }
        }
    }
    text
}

/// What the file of a scope says.
pub fn read(text: &str) -> Result<Names> {
    let mut names = Names::new();
    let mut last: Option<&mut Named> = None;
    for line in text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let wrong = || format!("reading `{line}`");
        if let Some((name, who)) = line
            .strip_prefix('[')
            .and_then(|line| line.split_once(']'))
            .filter(|(name, _)| !name.starts_with('@'))
        {
            let who =
                if who.is_empty() { Who::ALL } else { Who::read(who.trim_start()).with_context(wrong)? };
            ensure!(!names.contains_key(name), "`{name}` is there twice");
            last = Some(names.entry(name.to_string()).or_insert(Named { who, facts: BTreeMap::new() }));
            continue;
        }
        let own = last.as_mut().with_context(wrong)?;
        let (line, who) = match line.strip_suffix(')').and_then(|line| line.rsplit_once("  (")) {
            Some((line, who)) => (line, Who::read(who).with_context(wrong)?),
            None => (line, own.who),
        };
        let (path, value) = match line.strip_prefix("= ") {
            Some(value) => ("", value),
            None => line.split_once(" = ").with_context(wrong)?,
        };
        let is_new = own.facts.entry(path.to_string()).or_default().insert(value.to_string(), who).is_none();
        ensure!(is_new, "{} twice", wrong());
    }
    Ok(names)
}

/// An expression with the comment that it stands under, its number there, and what it gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expression {
    pub topic: String,
    pub number: usize,
    pub text: String,
    pub gives: Option<String>,
}

/// The expressions of `expressions.txt`: a topic is a comment of one word, `# calls`.
pub fn expressions(text: &str) -> Result<Vec<Expression>> {
    let mut all: Vec<Expression> = Vec::new();
    let mut topic = None;
    for line in text.lines().filter(|line| !line.is_empty()) {
        if let Some(comment) = line.strip_prefix("# ") {
            topic = Some(comment).filter(|comment| !comment.contains(' ')).or(topic);
        } else if let Some(gives) = line.strip_prefix("  ") {
            let last = all.last_mut().filter(|last| last.gives.is_none());
            last.with_context(|| format!("nothing gives `{gives}`"))?.gives = Some(gives.to_string());
        } else {
            let topic = topic.with_context(|| format!("`{line}` stands under no topic"))?.to_string();
            let number = 1 + all.iter().filter(|own| own.topic == topic).count();
            all.push(Expression { topic, number, text: line.to_string(), gives: None });
        }
    }
    Ok(all)
}

/// The same file with what the browsers say. Those about which they don't say the same are told: each is a case of its own, in `tests/profiles/webidl/`.
fn with_answers(text: &str, said: &[&Value]) -> Result<String> {
    let mut out = String::new();
    let mut wrong = Vec::new();
    for line in text.lines().filter(|line| !line.starts_with("  ")) {
        out += &format!("{line}\n");
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let answers: Vec<&str> = said.iter().map(|said| said[line].as_str().unwrap_or("nothing")).collect();
        match answers.iter().collect::<BTreeSet<_>>().len() {
            1 => out += &format!("  {}\n", answers[0]),
            _ => wrong.push(format!("{line}\n  {}", answers.join("\n  "))),
        }
    }
    ensure!(wrong.is_empty(), "the browsers do not say the same of\n{}", wrong.join("\n"));
    Ok(out)
}

/// Writes the files of `tests/idl/` from the answers of the browsers, each a file of JSON in a folder.
pub fn write(answers: &Path, folder: &Path) -> Result<()> {
    let read =
        |path: &Path| std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()));
    let said = BROWSERS.map(|browser| -> Result<Value> {
        Ok(serde_json::from_str(&read(&answers.join(format!("{browser}.json")))?)?)
    });
    let said = said.into_iter().collect::<Result<Vec<_>>>()?;
    for scope in SCOPES {
        let mut names = Names::new();
        for (i, said) in said.iter().enumerate() {
            add(&mut names, i, &said[scope]).with_context(|| format!("in the {scope} of {}", BROWSERS[i]))?;
        }
        let path = folder.join(format!("{scope}.txt"));
        let old = read(&path)?;
        let head: String =
            old.lines().take_while(|line| line.starts_with('#')).map(|line| format!("{line}\n")).collect();
        std::fs::write(&path, head + &print(&names))?;
        println!("{}: {} names", path.display(), names.len());
    }
    let path = folder.join(EXPRESSIONS);
    let all: Vec<&Value> = said.iter().map(|said| &said["expressions"]).collect();
    std::fs::write(&path, with_answers(&read(&path)?, &all)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    /// spec 020 FR2: what three browsers say of a name is written once where they say the same, and is read as it was written.
    #[test]
    fn answers_are_written_once() {
        let mut names = Names::new();
        let url = |length: &str| {
            json!([
                ["URL", "URL wc"],
                ["URL's prototype", "Function.prototype"],
                ["URL.length", length],
                ["URL.prototype[@@toStringTag]", "\"URL\" c"]
            ])
        };
        add(&mut names, 0, &json!({ "URL": url("1 c"), "Own": [["Own", "Own wc"], ["Own.a", "1"]] }))
            .unwrap();
        add(&mut names, 1, &json!({ "URL": url("1 c") })).unwrap();
        add(&mut names, 2, &json!({ "URL": url("0 c"), "Own": [["Own", "Own wc"]] })).unwrap();
        let text = "\n[Own] chromium, webkit\n= Own wc\n.a = 1  (chromium)\n\n[URL]\n= URL wc\n's prototype = Function.prototype\n.length = 0 c  (webkit)\n.length = 1 c  (chromium, firefox)\n\
                    .prototype[@@toStringTag] = \"URL\" c\n";
        assert_eq!(print(&names), text);
        assert_eq!(read(&format!("# A head.\n{text}")).unwrap(), names);
        assert_eq!(names["URL"].who_has(".length"), Who::ALL);
        assert_eq!(
            (names["Own"].who_has(".a").to_string(), names["Own"].who_has(".b")),
            ("chromium".into(), Who::default())
        );
        for wrong in
            [".a = 1", "[A] opera", "[A]\n.a", "[A]\n.a = 1  (opera)", "[A]\n[A]", "[A]\n.a = 1\n.a = 1"]
        {
            assert!(read(wrong).is_err(), "{wrong}");
        }
        assert!(
            add(&mut names, 0, &json!("error: a script")).is_err()
                && add(&mut names, 0, &json!({ "A": [["B", "1"]] })).is_err()
        );
    }

    /// spec 020 FR2, spec 002 FR12: each file says of whom its answers are, and these are the browsers that `external.toml` pins. The first ones that it named so were another Firefox's, for nobody had looked.
    #[test]
    fn answers_are_of_the_pinned_browsers() {
        let external = include_str!("../../../external.toml");
        let pinned = |browser: &str| {
            let head = format!("[{browser}.versions.");
            let line = external.lines().find_map(|line| line.strip_prefix(&head)).unwrap();
            line.trim_end_matches(']').trim_matches('"').to_string()
        };
        // Playwright numbers its builds; the comment on top of them has the version of WebKit that one is.
        let build = format!("# {} is WebKit ", pinned("webkit"));
        let webkit = external.lines().find_map(|line| line.strip_prefix(&build)).unwrap();
        let webkit = webkit.split(',').next().unwrap();
        for (file, text) in [
            ("window.txt", include_str!("../../../tests/idl/window.txt")),
            ("worker.txt", include_str!("../../../tests/idl/worker.txt")),
            (EXPRESSIONS, include_str!("../../../tests/idl/expressions.txt")),
            ("README.md", include_str!("../../../tests/idl/README.md")),
        ] {
            let said =
                format!("Chromium {}, Firefox {} and WebKit {webkit}", pinned("chromium"), pinned("firefox"));
            assert!(text.contains(&said), "{file} does not say: {said}");
        }
        for (scope, text) in [
            ("window", include_str!("../../../tests/idl/window.txt")),
            ("worker", include_str!("../../../tests/idl/worker.txt")),
        ] {
            assert!(read(text).unwrap()["Request"].who_has(".prototype.body") != Who::ALL, "{scope}");
        }
    }

    /// spec 020 FR2: an expression has the one thing that all browsers say of it, and one about which they differ is refused.
    #[test]
    fn expressions_have_one_answer() {
        let text = "# Some words.\n\n# calls\nURL()\n  throws TypeError\n1 + 1\n\n# others\n2\n";
        let all = expressions(text).unwrap();
        let shown: Vec<String> = all
            .iter()
            .map(|own| format!("{}/{} {}: {:?}", own.topic, own.number, own.text, own.gives))
            .collect();
        assert_eq!(
            shown,
            ["calls/1 URL(): Some(\"throws TypeError\")", "calls/2 1 + 1: None", "others/1 2: None"]
        );
        let said = json!({ "URL()": "throws Error", "1 + 1": "2", "2": "2" });
        let other = json!({ "URL()": "throws Error", "1 + 1": "3", "2": "2" });
        let written = "# Some words.\n\n# calls\nURL()\n  throws Error\n1 + 1\n  2\n\n# others\n2\n  2\n";
        assert_eq!(with_answers(text, &[&said, &said]).unwrap(), written);
        assert!(with_answers(text, &[&said, &other]).unwrap_err().to_string().ends_with("1 + 1\n  2\n  3"));
        assert!(
            expressions("a\n").is_err()
                && expressions("# a\n  b\n").is_err()
                && expressions("# a\nb\n  c\n  d\n").is_err()
        );
    }
}
