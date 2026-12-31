//! `codecs-tests carried h264`, from the root of the repository: which steps of a text its examples carry out (spec 006 FR16, FR17), written to `src/h264/carried.txt` of `codecs-notation`.
//! `codecs-notation h264 carried` has the sentences that these are.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::path::Path;
use std::process::{Command, Stdio};

use anyhow::{Context as _, Result, ensure};
use codecs_notation::carried::{Carried, Steps};
use codecs_notation::{laid, pdfs, spec};
use conformance::examples;
use serde_json::{Value, json};
use versions::{DEFAULT_SET, Versions};

/// The program that answers.
const PROGRAM: &str = ".lake/build/bin/lean-web-codecs";

/// Ask for all examples of a text and write the file, from the root of the repository. Gives how many steps there are, and how many were carried out.
pub fn write(root: &Path, name: &str) -> Result<(usize, usize)> {
    ensure!(name == "h264", "`{name}` has no program that notes its steps yet");
    let versions = Versions::load(root)?;
    let set = versions.set(DEFAULT_SET)?;
    let text = laid::read(&set.directory(spec::H264.input)?, &pdfs::names(&set)?)?;
    let steps = Steps::of(&text)?;
    // Many sentences have the same stream, and what it carries out it does each time: each is asked once, and the long ones go to different programs.
    let mut requests: BTreeMap<String, Value> = BTreeMap::new();
    for case in examples::cases(&root.join("subprojects/codecs/spec-data"))? {
        if case.id.starts_with(&format!("{name}/")) {
            requests.insert(case.request.to_string(), case.request);
        }
    }
    let mut requests: Vec<(usize, Value)> =
        requests.into_iter().map(|(words, request)| (words.len(), request)).collect();
    requests.sort_by_key(|(size, _)| std::cmp::Reverse(*size));
    let count = std::thread::available_parallelism().map_or(4, |own| own.get()).min(64);
    let mut parts: Vec<Vec<Value>> = vec![vec![]; count.min(requests.len()).max(1)];
    let many = parts.len();
    requests.into_iter().enumerate().for_each(|(at, (_, request))| parts[at % many].push(request));
    let program = root.join(PROGRAM);
    let all: Vec<Result<Carried>> = std::thread::scope(|scope| {
        let own = parts.iter().map(|part| scope.spawn(|| ask(&program, name, &steps, part)));
        let own: Vec<_> = own.collect();
        own.into_iter().map(|one| one.join().expect("a thread that asks")).collect()
    });
    let mut carried = Carried::default();
    for own in all {
        carried.join(own?);
    }
    let to = root.join("subprojects/codecs/crates/codecs-notation/src").join(name).join("carried.txt");
    std::fs::write(&to, carried.write()).with_context(|| format!("writing {}", to.display()))?;
    Ok((steps.places.len(), carried.0.values().map(|(_, own)| own.len()).sum()))
}

/// Ask the program for some of the requests: what they carried out together, by functions.
fn ask(program: &Path, name: &str, steps: &Steps, requests: &[Value]) -> Result<Carried> {
    let mut child = Command::new(program)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("starting {}", program.display()))?;
    let mut input = child.stdin.take().context("its input")?;
    let mut output = BufReader::new(child.stdout.take().context("its output")?);
    let mut errors = child.stderr.take().context("its errors")?;
    let mut answer = |request: Value| -> Result<Value> {
        writeln!(input, "{request}")?;
        let mut line = String::new();
        output.read_line(&mut line)?;
        // Behind the request it says why it has no answer.
        let mut why = Vec::new();
        if line.is_empty() {
            errors.read_to_end(&mut why)?;
        }
        let why = String::from_utf8_lossy(&why);
        let why: String = why.chars().skip(why.chars().count().saturating_sub(200)).collect();
        let own: Value = serde_json::from_str(&line).with_context(|| format!("it says …{why}"))?;
        ensure!(own.get("noted").is_some() || own.get("functions").is_some(), "it says {own}");
        Ok(own)
    };
    // Both have to number the same steps, or the numbers say nothing.
    let functions = answer(json!({ "noted": name, "functions": true }))?;
    let own: Vec<Value> = steps.firsts.iter().map(|(name, first)| json!([name, first])).collect();
    let theirs = functions["functions"].as_array().context("a list")?;
    let other = own.iter().zip(theirs).find(|(own, theirs)| own != theirs);
    ensure!(other.is_none() && own.len() == theirs.len(), "Lean numbers other steps than this: {other:?}");
    let noted = answer(json!({ "noted": name, "requests": requests, "together": true }))?;
    let mut all: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for (name, own) in noted["noted"].as_object().context("functions")? {
        let own = own.as_array().context("numbers")?;
        let own = own.iter().map(|one| Ok(one.as_u64().context("a number")? as usize));
        all.insert(name.clone(), own.collect::<Result<_>>()?);
    }
    drop(input);
    ensure!(child.wait()?.success(), "it did not end well");
    Carried::of(steps, &all)
}
