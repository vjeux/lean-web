//! Examples of what a text says, written before the Lean (spec 006 FR17): for a sentence an input on either side of the place where the answer changes, with the answer. That is the text's own or
//! that of a program that does the same, asked for all of a file at once, and never that of whoever writes the Lean.
//!
//! They are in `examples.txt` beside the other files of a text, `spec-data/<text>/<version>/`:
//!
//! ```text
//! asked openssl 3.5.10
//!
//! 5.2.1.2/6
//!   {"op":"aes-gcm","key":"00*16","iv":"00*12","aad":"","text":"","tag size":4}
//!     openssl {"text":"","tag":"58e2fcce"}
//!   {"op":"aes-gcm","key":"00*16","iv":"00*12","aad":"","text":"","tag size":3}
//!     openssl {"error":"tag length"}
//! 7.1/3
//!   {"op":"aes-gcm", …}
//!     text {"text":"0388dace…","tag":"ab6e47d4…"}
//! 5.1/11 none: who makes the key does it
//! ```
//!
//! A sentence stands at the start of a line, by its name in `cargo xtask coverage --sentences`, with `_` for a space. Under it are its inputs, each as the sub-project's program reads it, and under an input the answers
//! with who gave each: `text`, whose words have it, or a program. Whoever writes the file writes the sentences and the inputs; `cargo xtask examples <text> --ask` has the programs asked and
//! writes what they say, and nothing else is an answer. A sentence for which there can be no input says why, `none: …`, and a second agent reads that.
//!
//! Where a program says something else than the text, both stand there, `text` first: what is right is the text's. The program's has a page in `docs/disagreements.md`, whose case names it.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::Value;

use crate::cases::{self, Case, Suite};

/// Whose answer is the text's own.
pub const TEXT: &str = "text";

/// The name of the file.
pub const FILE: &str = "examples.txt";

/// An input with what is answered.
#[derive(Clone, Debug, PartialEq)]
pub struct Example {
    /// The request as it is written, with `00*16` for sixteen bytes that are 0, and with its fields in the order in which somebody wrote them.
    pub written: String,
    pub input: Value,
    /// Who says what, in the order of the file.
    pub answers: Vec<(String, Value)>,
}

impl Example {
    /// What is right: the text's answer, or else that of the first program.
    pub fn right(&self) -> Option<&(String, Value)> {
        self.answers.iter().find(|(who, _)| who == TEXT).or_else(|| self.answers.first())
    }

    /// The request that a program gets.
    pub fn request(&self) -> Result<Value> {
        whole(&self.input)
    }
}

/// What a sentence has.
#[derive(Clone, Debug, PartialEq)]
pub enum Of {
    Examples(Vec<Example>),
    /// There can be none, with why.
    None(String),
}

/// The examples of a text.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Examples {
    /// Which programs were asked, each with its version.
    pub asked: BTreeMap<String, String>,
    /// The sentences in the order of the file, each with the comments that stand in front of it.
    pub sentences: Vec<(Vec<String>, String, Of)>,
}

impl Examples {
    pub fn read(text: &str) -> Result<Examples> {
        let mut found = Examples::default();
        let mut comments = Vec::new();
        for (i, line) in text.lines().enumerate() {
            let at = || format!("line {}: `{line}`", i + 1);
            if line.starts_with('#') || line.is_empty() {
                comments.push(line.to_string());
                continue;
            }
            let depth = line.len() - line.trim_start_matches(' ').len();
            let own = line.trim_start();
            match depth {
                0 if own.starts_with("asked ") => {
                    let words: Vec<&str> = own.split(' ').collect();
                    let ["asked", who, version] = words[..] else {
                        bail!("{}: `asked <program> <version>`", at())
                    };
                    ensure!(
                        who != TEXT && found.sentences.is_empty(),
                        "{}: a program, before the sentences",
                        at()
                    );
                    ensure!(
                        found.asked.insert(who.into(), version.into()).is_none(),
                        "{}: it is there twice",
                        at()
                    );
                }
                0 => {
                    let (name, of) = match own.split_once(' ') {
                        None => (own, Of::Examples(Vec::new())),
                        Some((name, why)) => {
                            let why = why.strip_prefix("none: ").filter(|why| !why.trim().is_empty());
                            let why = why.with_context(|| {
                                format!("{}: a sentence by its name, or `none: <why>` behind it", at())
                            })?;
                            (name, Of::None(why.to_string()))
                        }
                    };
                    let is_new = found.sentences.iter().all(|(_, other, _)| other != name);
                    ensure!(is_new, "{}: it is there twice", at());
                    found.sentences.push((std::mem::take(&mut comments), name.to_string(), of));
                }
                2 => {
                    let input = serde_json::from_str(own)
                        .with_context(|| format!("{}: an input is an object of JSON", at()))?;
                    whole(&input).with_context(at)?;
                    let Some((_, _, Of::Examples(all))) = found.sentences.last_mut() else {
                        bail!("{}: an input stands under its sentence", at())
                    };
                    all.push(Example { written: own.to_string(), input, answers: Vec::new() });
                }
                4 => {
                    let (who, answer) =
                        own.split_once(' ').with_context(|| format!("{}: who, and what they say", at()))?;
                    let answer = serde_json::from_str(answer)
                        .with_context(|| format!("{}: an answer is an object of JSON", at()))?;
                    let last = found.sentences.last_mut();
                    let Some(example) = last.and_then(|(_, _, of)| match of {
                        Of::Examples(all) => all.last_mut(),
                        Of::None(_) => None,
                    }) else {
                        bail!("{}: an answer stands under its input", at())
                    };
                    ensure!(
                        who == TEXT || found.asked.contains_key(who),
                        "{}: nothing says which version of {who} was asked",
                        at()
                    );
                    ensure!(
                        example.answers.iter().all(|(other, _)| other != who),
                        "{}: {who} answers twice",
                        at()
                    );
                    example.answers.push((who.to_string(), answer));
                }
                _ => bail!(
                    "{}: a sentence stands at the start of a line, an input 2 spaces behind it, and an answer 4",
                    at()
                ),
            }
            ensure!(comments.is_empty() || depth == 0, "{}: a comment stands in front of a sentence", at());
        }
        Ok(found)
    }

    pub fn write(&self) -> String {
        let mut out = String::new();
        for (who, version) in &self.asked {
            let _ = writeln!(out, "asked {who} {version}");
        }
        for (comments, name, of) in &self.sentences {
            comments.iter().for_each(|line| out += &format!("{line}\n"));
            match of {
                Of::None(why) => out += &format!("{name} none: {why}\n"),
                Of::Examples(all) => {
                    let _ = writeln!(out, "{name}");
                    for Example { written, answers, .. } in all {
                        let _ = writeln!(out, "  {written}");
                        answers.iter().for_each(|(who, answer)| out += &format!("    {who} {answer}\n"));
                    }
                }
            }
        }
        out
    }

    /// Every example with the name that its case has, `<sentence>/<number>`.
    pub fn all(&self) -> impl Iterator<Item = (String, &Example)> {
        self.sentences.iter().flat_map(|(_, name, of)| {
            let all = match of {
                Of::Examples(all) => &all[..],
                Of::None(_) => &[],
            };
            all.iter().enumerate().map(move |(i, example)| (format!("{name}/{}", i + 1), example))
        })
    }

    /// Where a program says something else than the text, each `<sentence>/<number>` with who that is. `is_same` says whether two answers are, for each program refuses in its own words.
    pub fn others(&self, is_same: &dyn Fn(&Value, &Value) -> bool) -> Vec<(String, String)> {
        let mut found = Vec::new();
        for (name, example) in self.all() {
            let Some((_, right)) = example.right().filter(|(who, _)| who == TEXT) else { continue };
            let others =
                example.answers.iter().filter(|(who, answer)| who != TEXT && !is_same(right, answer));
            found.extend(others.map(|(who, _)| (name.clone(), who.clone())));
        }
        found
    }

    /// What is wrong with the file by itself: a sentence with fewer than two examples, or whose examples all have one answer, for the place where the answer changes is then not among them; and an
    /// input to which nobody has given an answer.
    pub fn wrong(&self) -> Vec<String> {
        let mut wrong = Vec::new();
        for (_, name, of) in &self.sentences {
            let Of::Examples(all) = of else { continue };
            if all.len() < 2 {
                wrong.push(format!(
                    "{name} has {} examples: one that keeps it and one that does not are the least",
                    all.len()
                ));
            }
            for (i, _) in all.iter().enumerate().filter(|(_, example)| example.answers.is_empty()) {
                wrong.push(format!(
                    "{name}/{} has no answer: `cargo xtask examples <text> --ask` gets it",
                    i + 1
                ));
            }
            let right: Vec<&Value> = all.iter().filter_map(|example| Some(&example.right()?.1)).collect();
            if right.len() > 1 && right.len() == all.len() && right.windows(2).all(|two| two[0] == two[1]) {
                wrong.push(format!("the examples of {name} all have the same answer: no two of them stand on either side of what it says"));
            }
        }
        wrong
    }
}

/// Whether two answers say the same: where one gives no result, the other gives none either, whatever each calls that. Where a text leaves numbers of `out` open, the first answer has their places in `open`, and a program that has one result for them says it without that.
pub fn is_same(one: &Value, other: &Value) -> bool {
    match (one.get("error"), other.get("error")) {
        (None, None) => one == other || is_one_of(one, other) || is_as_open(one, other),
        (one, other) => one.is_some() && other.is_some(),
    }
}

/// Whether two answers leave the same numbers open and have all others alike: which one somebody takes of those that the text leaves open, it does not say.
fn is_as_open(one: &Value, other: &Value) -> bool {
    let mut taken = other.clone();
    if let Some(fields) = taken.as_object_mut() {
        fields.remove("open");
    }
    one.get("open") == other.get("open") && is_one_of(one, &taken)
}

/// Whether an answer without `open` is one of those that another one leaves open.
fn is_one_of(open: &Value, one: &Value) -> bool {
    let (Some(places), Some(out), Some(own)) =
        (open["open"].as_array(), open["out"].as_array(), one["out"].as_array())
    else {
        return false;
    };
    let others = |answer: &Value| {
        let mut fields = answer.as_object().cloned().unwrap_or_default();
        fields.retain(|name, _| name != "open" && name != "out");
        fields
    };
    let is_open = |place: usize| places.iter().any(|own| own.as_u64() == Some(place as u64));
    one.get("open").is_none()
        && others(open) == others(one)
        && out.len() == own.len()
        && out.iter().zip(own).enumerate().all(|(place, (right, own))| right == own || is_open(place))
}

/// Every file of examples of a part of the project, in its `spec-data/`: the text, the file and what is in it.
pub fn of_part(spec_data: &Path) -> Result<Vec<(String, PathBuf, Examples)>> {
    of_each(below(spec_data)?)
}

fn of_each(texts: Vec<PathBuf>) -> Result<Vec<(String, PathBuf, Examples)>> {
    let mut found = Vec::new();
    for text in texts {
        for version in below(&text)? {
            let file = version.join(FILE);
            if file.is_file() {
                let words =
                    std::fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
                let name = text.file_name().and_then(|name| name.to_str()).context("a name in UTF-8")?;
                found.push((
                    name.to_string(),
                    file.clone(),
                    Examples::read(&words).with_context(|| file.display().to_string())?,
                ));
            }
        }
    }
    Ok(found)
}

/// The directories in a directory, by name.
fn below(directory: &Path) -> Result<Vec<PathBuf>> {
    let read = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut all = read.map(|entry| Ok(entry?.path())).collect::<Result<Vec<_>>>()?;
    all.retain(|path| path.is_dir());
    all.sort();
    Ok(all)
}

/// The examples of a part of the project as cases of a suite, `<text>/<sentence>/<number>`, each with what is right.
pub fn cases(spec_data: &Path) -> Result<Vec<Case>> {
    cases_of(of_part(spec_data)?)
}

/// The same of these texts alone, for a suite of the main project, where the texts belong to many.
pub fn of_texts(spec_data: &Path, texts: &[String]) -> Result<Vec<Case>> {
    ensure!(
        !texts.is_empty(),
        "nothing says whose examples these are: `examples = [\"<text>\"]` in Cargo.toml"
    );
    cases_of(of_each(texts.iter().map(|text| spec_data.join(text)).collect())?)
}

fn cases_of(all: Vec<(String, PathBuf, Examples)>) -> Result<Vec<Case>> {
    let mut found = Vec::new();
    for (text, file, examples) in all {
        let wrong = examples.wrong();
        ensure!(wrong.is_empty(), "{}: {}", file.display(), wrong.join("; "));
        for (name, example) in examples.all() {
            let (_, expected) = example.right().context("each has an answer")?;
            let id = format!("{text}/{}", name.replace(' ', "_"));
            found.push(Case { id, request: example.request()?, expected: expected.clone() });
        }
    }
    Ok(found)
}

/// A program that does the same as the Lean of a part, and is asked for the answers of examples.
pub trait Asks {
    /// Its name in the files, `openssl`.
    fn name(&self) -> &str;

    /// Its version, by itself.
    fn version(&mut self) -> Result<String>;

    /// All requests, before it is asked for the first of them: a program that is faster with many of them at once does them here.
    fn all(&mut self, _requests: &[Value]) -> Result<()> {
        Ok(())
    }

    /// What it says to a request, in the terms of the part's own program; none for what it cannot be asked.
    fn ask(&mut self, request: &Value) -> Result<Option<Value>>;
}

/// Ask a program for all examples of a file, and give the file with what it says in the place of what it said before; and how many inputs it could not be asked.
pub fn asked(examples: &Examples, program: &mut dyn Asks) -> Result<(Examples, Vec<String>)> {
    let mut new = examples.clone();
    let who = program.name().to_string();
    let requests = examples.all().map(|(_, example)| example.request()).collect::<Result<Vec<_>>>()?;
    program.all(&requests).with_context(|| format!("asking {who} for all of them"))?;
    let mut without = Vec::new();
    let mut is_asked = false;
    for (_, name, of) in &mut new.sentences {
        let Of::Examples(all) = of else { continue };
        for (i, example) in all.iter_mut().enumerate() {
            example.answers.retain(|(other, _)| *other != who);
            match program
                .ask(&example.request()?)
                .with_context(|| format!("asking {who} for {name}/{}", i + 1))?
            {
                Some(answer) => {
                    is_asked = true;
                    example.answers.push((who.clone(), answer));
                }
                None => without.push(format!("{name}/{}", i + 1)),
            }
        }
    }
    new.asked.remove(&who);
    if is_asked {
        new.asked.insert(who, program.version()?);
    }
    Ok((new, without))
}

/// Where the program is that a part asks: it gets the directory of an input that its `Cargo.toml` names under `[package.metadata.examples]`. A part with several programs has an input for each.
pub type Starts<'a> = &'a dyn Fn(&Path) -> Result<Box<dyn Asks>>;

/// The program of a crate with suites whose part of the project has examples: `examples ask <directory of the input> <file>…` asks for the answers and writes them into the files, as `cargo xtask
/// examples` calls it; anything else is a suite.
pub fn main(suites: &[&dyn Suite], start: Starts<'_>) -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let ["examples", "ask", input, files @ ..] =
        &arguments.iter().map(String::as_str).collect::<Vec<_>>()[..]
    else {
        return cases::main(suites);
    };
    match ask(start, Path::new(input), files) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

fn ask(start: Starts<'_>, input: &Path, files: &[&str]) -> Result<()> {
    let mut program = start(input)?;
    for file in files {
        let before = std::fs::read_to_string(file).with_context(|| format!("reading {file}"))?;
        let (now, without) =
            asked(&Examples::read(&before).with_context(|| file.to_string())?, program.as_mut())?;
        let now = now.write();
        if now != before {
            std::fs::write(file, &now).with_context(|| format!("writing {file}"))?;
        }
        let is_new = if now == before { "nothing new" } else { "written" };
        println!("{file}: {} was asked, {is_new}", program.name());
        if !without.is_empty() {
            println!(
                "  it cannot be asked for {}: somebody else has to say what is right there",
                without.join(", ")
            );
        }
    }
    Ok(())
}

/// A request with every `00*16` in a string written out, so that a long input is short in the file.
fn whole(input: &Value) -> Result<Value> {
    Ok(match input {
        Value::String(text) => Value::String(repeated(text)?),
        Value::Array(all) => Value::Array(all.iter().map(whole).collect::<Result<_>>()?),
        Value::Object(fields) => {
            let fields = fields.iter().map(|(name, own)| Ok((name.clone(), whole(own)?)));
            Value::Object(fields.collect::<Result<_>>()?)
        }
        other => other.clone(),
    })
}

/// `00*16 01` is sixteen bytes that are 0 and one that is 1. Anything else is as it stands.
fn repeated(text: &str) -> Result<String> {
    let is_hex = |own: &str| own.len() % 2 == 0 && own.bytes().all(|byte| byte.is_ascii_hexdigit());
    let parts: Vec<(&str, Option<&str>)> = text
        .split(' ')
        .map(|part| part.split_once('*').map_or((part, None), |(own, times)| (own, Some(times))))
        .collect();
    if parts.iter().all(|(_, times)| times.is_none()) || !parts.iter().all(|(own, _)| is_hex(own)) {
        return Ok(text.to_string());
    }
    let mut out = String::new();
    for (own, times) in parts {
        let times = times
            .map_or(Ok(1), str::parse::<usize>)
            .with_context(|| format!("`{text}` repeats bytes `00*16`"))?;
        ensure!(own.len() * times <= 1 << 24, "`{text}` is more than 8 MiB");
        out += &own.repeat(times);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    const GCM: &str = "\
# The tag (5.2.1.2).
asked openssl 3.5.10

5.2.1.2/6
  {\"op\":\"aes-gcm\",\"key\":\"00*16\",\"tag size\":4}
    openssl {\"tag\":\"58e2fcce\"}
  {\"op\":\"aes-gcm\",\"key\":\"00*16\",\"tag size\":3}
    text {\"error\":true}
    openssl {\"tag\":\"58e2fc\"}
# Who makes the key.
5.1/11 none: who makes the key does it
";

    /// spec 006 FR17: a file of examples has every sentence once, each input under its sentence and each answer under its input with who gave it, and it is written as it was read.
    #[test]
    fn examples_come_from_the_text_or_a_program() {
        // A comment in front of the programs goes with the first sentence.
        let written = GCM.replacen("# The tag (5.2.1.2).\n", "", 1);
        let read = Examples::read(&written).unwrap();
        assert_eq!(read.write(), written);
        let all: Vec<(String, &Example)> = read.all().collect();
        assert_eq!(
            all.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>(),
            ["5.2.1.2/6/1", "5.2.1.2/6/2"]
        );
        assert_eq!(all[0].1.right().unwrap().0, "openssl");
        // The text is right, whatever a program says, and who says something else is told.
        assert_eq!(all[1].1.right().unwrap(), &(TEXT.to_string(), json!({"error": true})));
        assert_eq!(read.others(&is_same), [("5.2.1.2/6/2".to_string(), "openssl".to_string())]);
        assert!(is_same(&json!({"error": true}), &json!({"error": "a tag of 3 bytes"})));
        assert!(!is_same(&json!({"error": true}), &json!({"tag": "00"})));
        // A number that the text leaves open is right whatever it is, and no other one; and who leaves something open leaves the same numbers open.
        let open = json!({"out": [1, 2], "open": [1]});
        for other in [json!({"out": [1, 7]}), json!({"out": [1, 7], "open": [1]})] {
            assert!(is_same(&open, &other), "{other}");
        }
        for other in [
            json!({"out": [0, 2]}),
            json!({"out": [1]}),
            json!({"out": [0, 7], "open": [1]}),
            json!({"out": [1, 2], "open": [0]}),
            json!({"out": [1, 2], "open": [0, 1]}),
        ] {
            assert!(!is_same(&open, &other), "{other}");
        }
        assert_eq!(all[0].1.request().unwrap()["key"], "00".repeat(16));
        assert!(read.wrong().is_empty(), "{:?}", read.wrong());
        for wrong in [
            "    openssl {}",
            "  {\"op\":1}",
            "1/1\n  {\"op\":1}\n    openssl {}",
            "1/1 it cannot be\n",
            "1/1 none: \n",
            "1/1\n1/1\n",
            "1/1\n  no JSON\n",
            "1/1\n   {\"op\":1}\n",
            "asked a 1\n1/1\n  {}\n    a {}\n    a {}\n",
            "asked text 1\n",
            "1/1 none: so\n  {\"op\":1}\n",
        ] {
            assert!(Examples::read(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 006 FR17: two examples stand on either side of the place where the answer changes, and each has an answer that somebody else gave.
    #[test]
    fn two_examples_stand_on_either_side() {
        let wrong = |text: &str| Examples::read(&format!("asked a 1\n{text}")).unwrap().wrong();
        assert!(wrong("1/1\n  {\"n\":1}\n    a {\"is\":1}\n  {\"n\":2}\n    a {\"is\":2}\n").is_empty());
        assert_eq!(wrong("1/1\n  {\"n\":1}\n    a {\"is\":1}\n  {\"n\":2}\n    a {\"is\":1}\n").len(), 1);
        assert_eq!(wrong("1/1\n  {\"n\":1}\n    a {\"is\":1}\n").len(), 1);
        assert_eq!(
            wrong("1/1\n  {\"n\":1}\n    a {\"is\":1}\n  {\"n\":2}\n"),
            ["1/1/2 has no answer: `cargo xtask examples <text> --ask` gets it"]
        );
        assert_eq!(wrong("1/1\n").len(), 1);
        assert!(wrong("1/1 none: people do it\n").is_empty());
    }

    /// A program that adds one, and cannot be asked for words.
    struct Next;

    impl Asks for Next {
        fn name(&self) -> &str {
            "next"
        }

        fn version(&mut self) -> Result<String> {
            Ok("2".to_string())
        }

        fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
            Ok(request["n"].as_u64().map(|n| json!({ "is": n + 1 })))
        }
    }

    /// spec 006 FR17: a program is asked for all inputs of a file at once, and what it says takes the place of what it said before; what others say, and the text, stays.
    #[test]
    fn a_program_answers_all_of_a_file() {
        let before = "asked next 1\nasked other 7\n1/1\n  {\"n\":1}\n    text {\"is\":2}\n    next {\"is\":9}\n  {\"n\":\"a\"}\n    other {\"is\":1}\n    next {\"is\":0}\n1/2 none: so\n";
        let (after, without) = asked(&Examples::read(before).unwrap(), &mut Next).unwrap();
        let expected = "asked next 2\nasked other 7\n1/1\n  {\"n\":1}\n    text {\"is\":2}\n    next {\"is\":2}\n  {\"n\":\"a\"}\n    other {\"is\":1}\n1/2 none: so\n";
        assert_eq!(after.write(), expected);
        assert_eq!(without, ["1/1/2"]);
        assert_eq!(asked(&after, &mut Next).unwrap().0, after);
    }

    /// spec 006 FR17: every example of a part is a case, and one that is wrong by itself is refused before anything runs.
    #[test]
    fn every_example_is_a_case() {
        let place = std::env::temp_dir().join(format!("lean-web-examples-{}", std::process::id()));
        let file = place.join("one/1").join(FILE);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::create_dir_all(place.join("two/1")).unwrap();
        std::fs::write(place.join("scope.txt"), "").unwrap();
        let write = |text: &str| std::fs::write(&file, text).unwrap();
        write("asked a 1\n1 a/2\n");
        assert!(cases(&place).is_err());
        write(
            "asked a 1\n1/2\n  {\"n\":\"00*2\"}\n    a {\"is\":1}\n  {\"n\":2}\n    text {\"is\":3}\n    a {\"is\":2}\n",
        );
        let all = cases(&place).unwrap();
        assert_eq!(all.iter().map(|case| case.id.as_str()).collect::<Vec<_>>(), ["one/1/2/1", "one/1/2/2"]);
        assert_eq!((&all[0].request, &all[1].expected), (&json!({"n": "0000"}), &json!({"is": 3})));
        write("asked a 1\n1/2\n  {\"n\":1}\n    a {\"is\":1}\n");
        assert!(cases(&place).is_err());
        std::fs::remove_dir_all(&place).unwrap();
    }

    #[test]
    fn bytes_can_be_repeated() {
        assert_eq!(repeated("00*3 01 ff*2").unwrap(), "00000001ffff");
        assert_eq!(repeated("aes gcm 2*3 words").unwrap(), "aes gcm 2*3 words");
        assert_eq!(repeated("00 01").unwrap(), "00 01");
        assert!(repeated("00*999999999").is_err());
        assert_eq!(whole(&json!({"a": ["00*2"], "n": 1})).unwrap(), json!({"a": ["0000"], "n": 1}));
    }
}
