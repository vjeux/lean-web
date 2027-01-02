//! `cargo xtask differential shaders/chromium`, `shaders/firefox` and `shaders/blocks`: what the pinned browsers make of modules of WGSL that nobody wrote (`programs.rs`), and what a shader reads there of
//! blocks of compressed textures, against the Lean (spec 067 FR8, FR11, FR15). They compute with WebGPU on SwiftShader, on the processor.
//!
//! Whether something is a module has to be the same as in the browser's own profile. Of what a module writes no number may be outside of what the text allows (FR13), and the same for each number of a texel.
//! Where a browser does something else, and `docs/disagreements.md` or a page of `docs/spec-issues/` says so, the case is counted apart, as `known`. The others are kept, each as a file that `--case` takes.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use browsers::{Browser, Kind, Site};
use conformance::examples::Asks as _;
use conformance::{Compared, Limits, Outcome, Program, Worker, excerpt};
use numbers::Random;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::blocks::Blocks;
use crate::profiles::{self, Input, OF_A_FRAME, dispatch, given, numbers_of, preparations, rows_of, zeros};
use crate::programs::{self, BUFFERS, Module};
use crate::reduce::reduce;
use crate::webgl::WebGl;

/// The three buffers that a module writes.
const WRITTEN: [&str; 3] = ["rf", "ri", "ru"];

/// How a module ends that one side takes and the other one refuses, for a number of which the text allows several.
const CHOICE: &str = "a number of which the text allows others decides";

/// The names of the comparisons.
pub const NAMES: [&str; 3] = ["chromium", "firefox", "blocks"];

const PAGE: &str = include_str!("browser.js");

/// The most differences that are kept.
const FINDS: usize = 40;

/// How often a module that is different is asked again with less in it.
const TRIES: usize = 600;

/// How many modules a browser gets at once. If one of them ends it, each is asked alone.
const AT_ONCE: usize = 24;

const FOR_A_BROWSER: Limits = Limits { steps: 0, time: Duration::from_secs(120), memory: 12_288 };
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 };

/// A browser keeps several processors busy: its own processes, SwiftShader's threads, and the Lean beside it.
const PROCESSORS: usize = 4;

/// Something to ask both, as it is kept.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Case {
    Module {
        browser: String,
        code: String,
        /// The three buffers that it reads, if it is run.
        buffers: Option<[String; 3]>,
    },
    Texels {
        browser: String,
        #[serde(flatten)]
        of: Blocks,
    },
}

impl Case {
    fn browser(&self) -> &str {
        match self {
            Case::Module { browser, .. } | Case::Texels { browser, .. } => browser,
        }
    }

    /// The question for the page.
    fn question(&self) -> Value {
        match self {
            Case::Module { code, buffers, .. } => {
                json!({ "code": format!("{BUFFERS}{code}"), "buffers": buffers })
            }
            Case::Texels { of, .. } => of.question(),
        }
    }
}

/// Why something is no module, and where in its text.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Refused {
    why: String,
    place: usize,
}

/// What the Lean says of a module: why it is none, or where another implementation can refuse it, for the text allows other numbers there.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ours {
    Refused { is: Refused, is_choice: bool },
    Taken { choices: Vec<usize> },
}

impl Ours {
    fn of(answer: &Value) -> Result<Ours> {
        let place = |value: &Value| -> Result<usize> {
            Ok(usize::try_from(value.as_u64().context("a place that is no number")?)?)
        };
        if let Some(why) = answer.get("refused").and_then(Value::as_str) {
            let is_choice = answer.get("isChoice") == Some(&Value::Bool(true));
            return Ok(Ours::Refused {
                is: Refused { why: why.into(), place: place(&answer["place"])? },
                is_choice,
            });
        }
        let choices = answer["choices"].as_array().context("an answer without its choices")?;
        Ok(Ours::Taken { choices: choices.iter().map(place).collect::<Result<_>>()? })
    }
}

/// What the page says of a case.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Seen {
    /// It is no module.
    refused: Option<Refused>,
    /// It makes no pipeline, or does not run.
    pub stopped: Option<String>,
    /// The buffers that it writes.
    out: Option<Vec<String>>,
    /// The texels of blocks.
    pub texels: Option<String>,
}

/// How a case ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ended {
    Alike(&'static str),
    /// Something of ours is not there yet, or a side has no answer: that says nothing.
    Left(String),
    /// A difference that a page has: its name.
    Known(&'static str),
    Different(String),
}

/// The Lean's answer, or why there is none.
pub fn ask(program: &mut Worker, question: &Value) -> Result<Result<Value, String>> {
    Ok(match program.ask::<Value>(question)? {
        Outcome::Answer(answer) => match answer.get("unsupported").and_then(Value::as_str) {
            Some(what) => Err(format!("not here yet: {what}")),
            None => Ok(answer),
        },
        Outcome::Broken(why) => Err(why),
        Outcome::OutOfTime => Err("the Lean has no answer in time".into()),
        Outcome::OutOfMemory(size) => Err(format!("the Lean has no answer with {size} MB")),
    })
}

/// The line of a text that a place is in.
fn line_of(text: &str, place: usize) -> usize {
    text.bytes().take(place).filter(|byte| *byte == b'\n').count()
}

/// The operators with two sides, as they stand in the words of an error.
const OPERATORS: [&str; 18] = [
    "\"+\"", "\"-\"", "\"*\"", "\"/\"", "\"%\"", "\"<<\"", "\">>\"", "\"<\"", "\">\"", "\"<=\"", "\">=\"",
    "\"==\"", "\"!=\"", "\"&\"", "\"|\"", "\"^\"", "\"&&\"", "\"||\"",
];

/// Whether a difference is one that somebody has written down, by what the two say of a module, and by what stands in the line that one of them refuses.
fn known(browser: &str, text: &str, ours: &Ours, theirs: Option<&Refused>) -> Option<&'static str> {
    let (is_chromium, is_firefox) = (browser == "chromium", browser == "firefox");
    let has = |is: &Refused, what: &str| {
        text.lines().nth(line_of(text, is.place)).is_some_and(|line| line.contains(what))
    };
    match (ours, theirs) {
        // docs/disagreements.md, `wgsl/power-of-zero`.
        (Ours::Taken { .. }, Some(theirs))
            if has(theirs, "pow(") && (theirs.why.contains('^') || theirs.why.contains("pow")) =>
        {
            Some("wgsl/power-of-zero")
        }
        // docs/disagreements.md, `wgsl/ldexp-of-an-abstract-number`.
        (Ours::Refused { is, .. }, None) if is_chromium && has(is, "ldexp(") => {
            Some("wgsl/ldexp-of-an-abstract-number")
        }
        // docs/disagreements.md, `wgsl/root-of-nothing`.
        (Ours::Refused { is, .. }, None)
            if is_firefox && is.why.contains("floatOverflow") && has(is, "inverseSqrt(") =>
        {
            Some("wgsl/root-of-nothing")
        }
        // docs/disagreements.md, `wgsl/zero-of-a-vector`.
        (Ours::Refused { is, .. }, None)
            if is_firefox && is.why.contains("divisionByZero") && has(is, ">()") =>
        {
            Some("wgsl/zero-of-a-vector")
        }
        // docs/disagreements.md, `wgsl/vectors-inside-of-a-matrix`.
        (Ours::Taken { .. }, Some(theirs)) if is_firefox && theirs.why.contains("Constructor expects") => {
            Some("wgsl/vectors-inside-of-a-matrix")
        }
        // docs/disagreements.md, `wgsl/underscore-behind-a-decided-operator`.
        (Ours::Refused { is, .. }, None)
            if is_firefox && is.why.starts_with("SyntaxError.unexpected") && is.why.ends_with("\"_\"") =>
        {
            Some("wgsl/underscore-behind-a-decided-operator")
        }
        // docs/disagreements.md, `wgsl/operators-without-parentheses`.
        (Ours::Refused { is, .. }, None)
            if is_firefox
                && is.why.starts_with("SyntaxError.unexpected")
                && OPERATORS.iter().any(|operator| is.why.ends_with(operator)) =>
        {
            Some("wgsl/operators-without-parentheses")
        }
        // docs/disagreements.md, `wgsl/unused-aliases`.
        (Ours::Refused { is, .. }, None) if is.why.contains("aliased") => Some("wgsl/unused-aliases"),
        _ => None,
    }
}

/// Compare whether something is a module here and in a browser: how that ended, or nothing if it is one for both. Where a number for which the text allows others decides that, both are right, and then the line that is refused has to
/// have such a number.
fn judge_module(browser: &str, text: &str, ours: &Ours, theirs: Option<&Refused>) -> Option<Ended> {
    let line = |place: usize| line_of(text, place);
    let shown = |why: Option<&Refused>| {
        why.map_or("a module".to_string(), |is| format!("{} (line {})", excerpt(&is.why), line(is.place) + 1))
    };
    let here = match (ours, theirs) {
        (Ours::Taken { .. }, None) => return None,
        (Ours::Refused { is, .. }, Some(theirs)) if line(is.place) == line(theirs.place) => {
            return Some(Ended::Alike("no module"));
        }
        // A module can have several mistakes, and each side says only one of them.
        (Ours::Refused { .. }, Some(_)) => return Some(Ended::Alike("no module, for another line")),
        (Ours::Refused { is_choice: true, .. }, None) => return Some(Ended::Alike(CHOICE)),
        (Ours::Taken { choices }, Some(theirs))
            if choices.iter().any(|own| line(*own) == line(theirs.place)) =>
        {
            return Some(Ended::Alike(CHOICE));
        }
        (Ours::Refused { is, .. }, None) => Some(is),
        (Ours::Taken { .. }, Some(_)) => None,
    };
    let page = known(browser, text, ours, theirs);
    Some(page.map_or_else(
        || Ended::Different(format!("here {}, there {}", shown(here), shown(theirs))),
        Ended::Known,
    ))
}

/// What the Lean says of the buffers that a browser has behind a run: the first number that none of the results that the text allows has, or how close they are.
fn judge_run(answer: &Value, out: &[String]) -> Result<Ended> {
    let verdicts = answer["verdicts"].as_array().context("an answer without verdicts")?;
    ensure!(verdicts.len() == out.len(), "{} verdicts for {} buffers", verdicts.len(), out.len());
    for (i, verdict) in verdicts.iter().enumerate() {
        if let Some(byte) = verdict.get("outside").and_then(Value::as_u64) {
            let number = usize::try_from(byte)? / 4;
            let digits = out[i].get(8 * number..8 * number + 8).context("a number that is not there")?;
            return Ok(Ended::Different(format!(
                "{}[{number}] is {} there, which is not allowed",
                WRITTEN[i],
                shown(i, u32::from_str_radix(digits, 16)?.swap_bytes())
            )));
        }
        // A buffer that the module doesn't name stays as it was made.
        if verdict.is_null() {
            if let Some(at) = out[i].bytes().position(|digit| digit != b'0') {
                let what =
                    format!("{}[{}] was written there, and the module does not name it", WRITTEN[i], at / 8);
                return Ok(Ended::Different(what));
            }
            continue;
        }
        ensure!(verdict == "exact" || verdict == "bounds", "`{verdict}` is no verdict");
    }
    let is_exact = verdicts.iter().all(|verdict| verdict != "bounds");
    Ok(Ended::Alike(match (answer["errors"].as_array().is_some_and(Vec::is_empty), is_exact) {
        // Nothing is said of what such a run writes (§2.2).
        (false, _) => "a dynamic error",
        (true, _) if answer["isUnsure"] == true => "more than one way to go",
        (true, true) => "the same numbers",
        (true, false) => "numbers between the bounds",
    }))
}

/// Compare what a browser says of a module with what is allowed.
fn compare_module(
    (browser, code, buffers): (&str, &str, Option<&[String; 3]>),
    seen: &Seen,
    program: &mut Worker,
) -> Result<Ended> {
    let text = format!("{BUFFERS}{code}");
    ask(program, &json!({ "ask": "reset" }))?.ok();
    let module = json!({ "ask": "module", "id": 1, "code": text, "profile": browser });
    let answer = match ask(program, &module)? {
        Ok(answer) => answer,
        Err(why) => return Ok(Ended::Left(why)),
    };
    if let Some(ended) = judge_module(browser, &text, &Ours::of(&answer)?, seen.refused.as_ref()) {
        return Ok(ended);
    }
    let Some(buffers) = buffers else { return Ok(Ended::Alike("a module")) };
    let mut stopped = None;
    for question in preparations(buffers) {
        match ask(program, &question)? {
            Ok(answer) => {
                stopped = stopped.or(answer.get("refused").and_then(Value::as_str).map(str::to_string));
            }
            Err(why) => return Ok(Ended::Left(why)),
        }
    }
    if stopped.is_some() != seen.stopped.is_some() {
        let shown = |why: Option<&str>| why.map_or("it runs".to_string(), excerpt);
        let (ours, theirs) = (shown(stopped.as_deref()), shown(seen.stopped.as_deref()));
        return Ok(Ended::Different(format!("here {ours}, there {theirs}")));
    }
    let Some(out) = seen.out.as_ref().filter(|out| out.len() == 3) else {
        return Ok(Ended::Alike("no pipeline"));
    };
    let given: Vec<Value> = (0..3).map(|i| json!({ "group": 0, "binding": 3 + i, "data": out[i] })).collect();
    let mut question = dispatch(buffers);
    question["given"] = json!(given);
    match ask(program, &question)? {
        Ok(answer) => judge_run(&answer, out),
        Err(why) => Ok(Ended::Left(why)),
    }
}

/// Compare what a browser says of a case with what is allowed: how it ended, with how many cases that is, for each block of an image counts.
fn compare(case: &Case, seen: &Seen, program: &mut Worker) -> Result<Vec<(Ended, usize)>> {
    match case {
        Case::Module { browser, code, buffers } => {
            Ok(vec![(compare_module((browser, code, buffers.as_ref()), seen, program)?, 1)])
        }
        Case::Texels { of, .. } => of.compare(seen, program),
    }
}

/// The page with its answers. A question that ends the browser, or that has no answer in time, is found by asking each alone.
fn asked(browser: &mut Browser, questions: &[Value]) -> Result<Vec<Result<Seen, String>>> {
    let mut why = match browser.ask::<Vec<Seen>>(&questions)? {
        Outcome::Answer(all) if all.len() == questions.len() => {
            return Ok(all.into_iter().map(Ok).collect());
        }
        Outcome::Answer(_) => "not as many answers".to_string(),
        Outcome::Broken(why) => why,
        Outcome::OutOfTime => "no answer in time".to_string(),
        Outcome::OutOfMemory(size) => format!("{size} MB of memory"),
    };
    if questions.len() == 1 {
        why.insert_str(0, "the browser: ");
        return Ok(vec![Err(why)]);
    }
    let alone: Result<Vec<_>> =
        questions.iter().map(|question| asked(browser, std::slice::from_ref(question))).collect();
    Ok(alone?.into_iter().flatten().collect())
}

/// The first component of each texel, by the bytes of the page.
fn first_components(digits: &str) -> Result<Vec<u32>> {
    let own = |texel: &[u8]| -> Result<u32> {
        let digits = std::str::from_utf8(texel.get(..8).context("a texel has 16 bytes")?)?;
        Ok(u32::from_str_radix(digits, 16)?.swap_bytes())
    };
    digits.as_bytes().chunks(32).map(own).collect()
}

/// What a browser says of a case of `tests/profiles/`, as the files have it. Shaders of GLSL ES are for the page with WebGL, which a comparison has of Chromium.
fn said(browser: &mut Browser, webgl: Option<&mut WebGl>, input: &Input) -> Result<Option<Vec<String>>> {
    let question = match input {
        Input::Glsl(request) => {
            let Some(webgl) = webgl else { return Ok(None) };
            return webgl.ask(request)?.map(|answer| given(&answer, 1)).transpose();
        }
        Input::Module(code) => json!({ "code": code, "buffers": null }),
        Input::Run(code) => json!({ "code": format!("{BUFFERS}{code}"), "buffers": zeros() }),
        Input::Texels(of) => of.question(),
        Input::Frame(pixel) => json!({ "code": OF_A_FRAME, "frame": pixel }),
    };
    let width = usize::try_from(question["width"].as_u64().unwrap_or(1))?;
    let seen = asked(browser, &[question])?.pop().context("one question has one answer")?;
    let seen = seen.map_err(anyhow::Error::msg)?;
    // Of a shader that is run, a pipeline that is none counts as well.
    if seen.refused.is_some() || matches!(input, Input::Run(_)) && seen.stopped.is_some() {
        return Ok(Some(vec!["an error".into()]));
    }
    ensure!(seen.stopped.is_none(), "it stops: {}", seen.stopped.unwrap_or_default());
    match (input, &seen.texels, seen.out.as_deref()) {
        (Input::Texels(_), Some(texels), _) => Ok(Some(rows_of(&first_components(texels)?, width))),
        (Input::Run(_) | Input::Frame(_), _, Some([.., last])) => Ok(Some(vec![numbers_of(last)?])),
        (Input::Module(_), None, Some([])) => Ok(Some(vec!["a module".into()])),
        _ => bail!("the page has no answer for this"),
    }
}

struct Options {
    name: String,
    program: Program,
    inputs: BTreeMap<String, PathBuf>,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
}

fn options(mut arguments: impl Iterator<Item = String>) -> Result<Options> {
    let name = arguments.next().context("which comparison?")?;
    ensure!(NAMES.contains(&name.as_str()), "no comparison `{name}`: there are {}", NAMES.join(", "));
    let (mut runner, mut found, mut inputs) = (None, None, BTreeMap::new());
    let (mut seed, mut seconds, mut cases) = (0, 30, Vec::new());
    while let Some(argument) = arguments.next() {
        let value = arguments.next().with_context(|| format!("{argument} has no value"))?;
        let number = || value.parse().with_context(|| format!("`{value}` is no number"));
        match argument.as_str() {
            "--runner" => runner = Some(PathBuf::from(value)),
            "--found" => found = Some(PathBuf::from(value)),
            "--input" => {
                let (input, directory) = value.split_once('=').context("--input is <name>=<directory>")?;
                inputs.insert(input.to_string(), PathBuf::from(directory));
            }
            "--seed" => seed = number()?,
            "--seconds" => seconds = number()?,
            "--case" => cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    let program = Program { path: runner.context("no --runner <executable>")?, args: Vec::new() };
    let found = found.context("no --found <directory>")?;
    Ok(Options { name, program, inputs, found, seed, seconds, cases })
}

impl Options {
    /// A browser by its name, with WebGPU.
    fn browser(&self, name: &str) -> Result<Browser> {
        let input =
            |name: &str| self.inputs.get(name).with_context(|| format!("no --input {name}=<directory>"));
        let own = Browser::new(Kind::named(name)?, input(name)?, Site::new(PAGE), FOR_A_BROWSER);
        // SwiftShader comes with Chromium.
        Ok(own.with_webgpu(input("chromium")?))
    }

    /// The browsers of the comparison.
    fn browsers(&self) -> Vec<&str> {
        if self.name == "blocks" { vec!["chromium", "firefox"] } else { vec![&self.name] }
    }

    /// The cases of one question, and what each is for the counts.
    fn cases(&self, random: &mut Random) -> Vec<(String, Case)> {
        if self.name == "blocks" {
            let of = Blocks::new(random);
            let one =
                |browser: &str| (of.family(), Case::Texels { browser: browser.to_string(), of: of.clone() });
            return self.browsers().into_iter().map(one).collect();
        }
        let one = |_| {
            let Module { family, code, runs } = Module::new(random, &self.name);
            let hex = |all: Vec<u32>| {
                all.iter().fold(String::new(), |mut out, n| {
                    let _ = write!(out, "{:08x}", n.swap_bytes());
                    out
                })
            };
            let buffers = programs::numbers(random).map(hex);
            let case = Case::Module { browser: self.name.clone(), code, buffers: runs.then_some(buffers) };
            (family.to_string(), case)
        };
        (0..AT_ONCE).map(one).collect()
    }
}

/// What a difference is about, without the numbers in it.
fn kind(what: &str) -> String {
    what.chars().filter(|c| !c.is_ascii_digit() && !"-.+".contains(*c)).collect()
}

/// A module with less in it that has the same difference, with what that says of it.
fn reduced(case: &Case, what: &str, browser: &mut Browser, program: &mut Worker) -> (Case, String) {
    let Case::Module { browser: name, code, buffers } = case else { return (case.clone(), what.into()) };
    let mut last = what.to_string();
    let of = |code: &str| Case::Module { browser: name.clone(), code: code.into(), buffers: buffers.clone() };
    let mut has = |code: &str| {
        let case = of(code);
        let Ok(seen) = asked(browser, &[case.question()]) else { return false };
        let [Ok(seen)] = &seen[..] else { return false };
        let Ok(ended) = compare(&case, seen, program) else { return false };
        let [(Ended::Different(own), _)] = &ended[..] else { return false };
        let is_same = kind(own) == kind(what);
        if is_same {
            last.clone_from(own);
        }
        is_same
    };
    let small = of(&reduce(code, TRIES, &mut has));
    (small, last)
}

/// The numbers of the buffers that a module reads: `gf[3] = 0.5`. One that is only checked reads none.
fn read(code: &str, buffers: Option<&[String; 3]>) -> Result<String> {
    let Some(buffers) = buffers else { return Ok(String::new()) };
    let mut out = String::new();
    for (i, name) in ["gf[", "gi[", "gu["].iter().enumerate() {
        let places =
            code.split(name).skip(1).filter_map(|rest| rest.split(']').next()?.parse::<usize>().ok());
        for place in places.collect::<BTreeSet<_>>() {
            // A module that was made smaller can have a place behind the end, which is none of the buffer.
            let Some(digits) = buffers[i].get(8 * place..8 * place + 8) else { continue };
            let bits = u32::from_str_radix(digits, 16)?.swap_bytes();
            writeln!(out, "  {name}{place}] = {}", shown(i, bits))?;
        }
    }
    Ok(out)
}

/// The number that stands in a buffer: of `f32`, of `i32`, or of `u32`.
fn shown(buffer: usize, bits: u32) -> String {
    match buffer {
        0 => format!("{:e}", f32::from_bits(bits)),
        1 => (bits as i32).to_string(),
        _ => bits.to_string(),
    }
}

/// Run the cases that are given.
fn again(options: &Options) -> Result<bool> {
    let mut program = Worker::new(options.program.clone(), LIMITS);
    let mut is_good = true;
    for path in &options.cases {
        let file = path.display();
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {file}"))?;
        let case: Case = serde_json::from_str(&text).with_context(|| format!("reading {file}"))?;
        let mut browser = options.browser(case.browser())?;
        let ended = match asked(&mut browser, &[case.question()])?.pop() {
            Some(Ok(seen)) => {
                for (i, digits) in seen.out.iter().flatten().enumerate() {
                    let of = |i: usize| {
                        u32::from_str_radix(&digits[8 * i..8 * i + 8], 16).unwrap_or(0).swap_bytes()
                    };
                    let all: Vec<String> = (0..8).map(|place| shown(i, of(place))).collect();
                    println!("  {}: {}", WRITTEN[i], all.join(" "));
                }
                compare(&case, &seen, &mut program)?
            }
            Some(Err(why)) => vec![(Ended::Left(why), 1)],
            None => bail!("{file} has no answer"),
        };
        is_good &= !ended.iter().any(|(ended, _)| matches!(ended, Ended::Different(_)));
        println!("{file}: {ended:?}");
    }
    Ok(is_good)
}

fn run(options: &Options) -> Result<bool> {
    if !options.cases.is_empty() {
        return again(options);
    }
    // What is known of a browser counts for nothing if it doesn't do so any more.
    for name in options.browsers() {
        let mut browser = options.browser(name)?;
        let chromium = (name == "chromium").then(|| options.inputs.get(name)).flatten();
        let mut webgl = chromium.map(|directory| WebGl::of(directory)).transpose()?;
        let count = profiles::held(Path::new("."), name, |input| said(&mut browser, webgl.as_mut(), input))?;
        println!("{name}: {count} cases of `tests/profiles/` are as their files say");
    }
    std::fs::create_dir_all(&options.found)?;
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    let (next, finds) = (AtomicU64::new(options.seed.wrapping_mul(1 << 32)), AtomicUsize::new(0));
    // What came of the cases: a comparison is worth what it reaches.
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    let known: Mutex<BTreeMap<&str, usize>> = Mutex::default();
    let (compared, left) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let work = || -> Result<()> {
        let mut program = Worker::new(options.program.clone(), LIMITS);
        let mut browsers: BTreeMap<&str, Browser> = BTreeMap::new();
        for name in options.browsers() {
            browsers.insert(name, options.browser(name)?);
        }
        while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
            let seed = next.fetch_add(1, Ordering::Relaxed);
            let cases = options.cases(&mut Random(seed));
            for (name, browser) in &mut browsers {
                let own: Vec<(&String, &Case)> =
                    cases.iter().filter(|(_, case)| case.browser() == *name).map(|(a, b)| (a, b)).collect();
                let all: Vec<Value> = own.iter().map(|(_, case)| case.question()).collect();
                for (i, seen) in asked(browser, &all)?.into_iter().enumerate() {
                    let (family, case) = own[i];
                    let ended = match seen {
                        Ok(seen) => compare(case, &seen, &mut program)?,
                        Err(why) => vec![(Ended::Left(why), case_count(case))],
                    };
                    for (ended, count) in ended {
                        let what = match &ended {
                            Ended::Alike(what) => what.to_string(),
                            Ended::Known(row) => {
                                let mut known = known.lock().unwrap_or_else(PoisonError::into_inner);
                                *known.entry(*row).or_default() += count;
                                format!("known, {row}")
                            }
                            Ended::Left(why) => format!("left out, {}", excerpt(why)),
                            Ended::Different(what) => {
                                let path = options.found.join(format!("{name}-{seed}-{i}.json"));
                                let (small, what) = reduced(case, what, browser, &mut program);
                                std::fs::write(&path, serde_json::to_string(&small)?)?;
                                println!("{}: {what}", path.display());
                                if let Case::Module { code, buffers, .. } = &small {
                                    println!("{code}{}", read(code, buffers.as_ref())?);
                                }
                                finds.fetch_add(1, Ordering::Relaxed);
                                "DIFFERENT".to_string()
                            }
                        };
                        let counter = if matches!(ended, Ended::Left(_)) { &left } else { &compared };
                        counter.fetch_add(count, Ordering::Relaxed);
                        let mut counts = counts.lock().unwrap_or_else(PoisonError::into_inner);
                        *counts.entry(format!("{name}, {family}: {what}")).or_default() += count;
                    }
                }
            }
        }
        Ok(())
    };
    std::thread::scope(|scope| {
        let threads = (processors::share() / (PROCESSORS * options.browsers().len())).max(1);
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        workers.into_iter().try_for_each(|worker| {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the comparison ended"))?
        })
    })?;
    let counts = counts.into_inner().unwrap_or_else(PoisonError::into_inner);
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let (cases, left, differ) = (compared.into_inner(), left.into_inner(), finds.into_inner());
    ensure!(cases > 0, "nothing was compared");
    // Where both refuse everything they agree, and nothing was compared: a program is written so that it is a module.
    let of_programs = |what: &str| -> usize {
        counts
            .iter()
            .filter(|(own, _)| own.contains(", programs: ") && own.ends_with(what))
            .map(|(_, count)| count)
            .sum()
    };
    let (all, refused) = (of_programs(""), of_programs(": no module"));
    ensure!(refused * 4 <= all, "{refused} of {all} programs are no modules on both sides");
    // Too many without an answer would hide what is wrong with them.
    ensure!(left * 20 <= cases, "{left} cases have no answer on one side, beside {cases} that have");
    let known = known.into_inner().unwrap_or_else(PoisonError::into_inner);
    // It runs at the root of the checkout, where the page is that has them.
    Compared::of(Path::new("."), (cases, differ), known)?.say()?;
    Ok(differ == 0)
}

/// How many cases one is: each block of an image counts.
fn case_count(case: &Case) -> usize {
    match case {
        Case::Module { .. } => 1,
        Case::Texels { of, .. } => of.count(),
    }
}

/// The comparison, as `cargo xtask differential` calls it: 0 when all are alike, 1 when something is not, 2 when it could not run.
pub fn main(arguments: impl Iterator<Item = String>) -> ExitCode {
    match options(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR15: a case is read again as it was kept, and the page has a question for each.
    #[test]
    fn cases_are_kept() {
        let mut random = Random(7);
        let module = Case::Module {
            browser: "firefox".into(),
            code: "const a = 1;".into(),
            buffers: Some(["00".into(), "01".into(), "02".into()]),
        };
        let texels = Case::Texels { browser: "chromium".into(), of: Blocks::new(&mut random) };
        for case in [module, texels] {
            let kept: Case = serde_json::from_str(&serde_json::to_string(&case).unwrap()).unwrap();
            assert_eq!(kept, case);
            assert!(case.question().is_object() && case_count(&case) > 0);
        }
    }

    /// spec 067 FR11, spec 004 FR6: whether something is a module has to be the same in both. Where one side alone refuses it, that is a difference, but where a number decides it for which the text allows others, in the line that is
    /// refused, and where a page has it.
    #[test]
    fn one_module_is_none_for_both() {
        let text = "const a = 1;\nconst b = 5i / i32(sin(1.5707963f));\nconst c = pow(0.0, 0.0);\nconst d = ldexp(1.0, 9i);";
        let place = |line: usize| text.lines().take(line).map(|own| own.len() + 1).sum::<usize>() + 3;
        let of = |line: usize, why: &str| Refused { why: why.into(), place: place(line) };
        let refused =
            |line: usize, is_choice: bool| Ours::Refused { is: of(line, "Rejection.noRule"), is_choice };
        let taken =
            |lines: &[usize]| Ours::Taken { choices: lines.iter().map(|line| place(*line) + 9).collect() };
        let judge =
            |browser: &str, ours: &Ours, theirs: Option<&Refused>| judge_module(browser, text, ours, theirs);
        let is_different = |ended: Option<Ended>| matches!(ended, Some(Ended::Different(_)));

        assert_eq!(judge("firefox", &taken(&[]), None), None);
        assert_eq!(judge("firefox", &refused(0, false), Some(&of(0, "no"))), Some(Ended::Alike("no module")));
        let elsewhere = judge("firefox", &refused(0, false), Some(&of(2, "no")));
        assert_eq!(elsewhere, Some(Ended::Alike("no module, for another line")));

        assert!(is_different(judge("firefox", &refused(1, false), None)));
        assert!(is_different(judge(
            "firefox",
            &taken(&[]),
            Some(&of(1, "integer division by zero is invalid"))
        )));
        // The number that others can stand for is in another line than the one that is refused.
        assert!(is_different(judge("firefox", &taken(&[1]), Some(&of(0, "no")))));
        assert_eq!(judge("firefox", &taken(&[1]), Some(&of(1, "no"))), Some(Ended::Alike(CHOICE)));
        assert_eq!(judge("firefox", &refused(1, true), None), Some(Ended::Alike(CHOICE)));

        // Only what a page has is known, and only in the line that is refused.
        let power = of(2, "'0.0 ^ 0.0' cannot be represented as 'abstract-float'");
        assert_eq!(judge("chromium", &taken(&[]), Some(&power)), Some(Ended::Known("wgsl/power-of-zero")));
        assert!(is_different(judge("chromium", &taken(&[]), Some(&Refused { place: place(0), ..power }))));
        assert!(is_different(judge("chromium", &taken(&[]), Some(&of(2, "no")))));
        let scaled = Some(Ended::Known("wgsl/ldexp-of-an-abstract-number"));
        assert_eq!(judge("chromium", &refused(3, false), None), scaled);
        assert!(is_different(judge("firefox", &refused(3, false), None)));
    }

    /// spec 067 FR11, spec 004 FR6: a number that none of the results has which the text allows is a difference, with its place and what it is; and an answer without a verdict for each buffer is none.
    #[test]
    fn numbers_outside_are_different() {
        let out =
            ["0000803f0000003f".to_string(), "05000000ffffffff".to_string(), "0100000002000000".to_string()];
        let judge = |verdicts: Value, errors: Value| {
            judge_run(&json!({ "verdicts": verdicts, "errors": errors }), &out)
        };
        let all = json!(["exact", "exact", "exact"]);
        assert_eq!(judge(all.clone(), json!([])).unwrap(), Ended::Alike("the same numbers"));
        assert_eq!(judge(all, json!(["a race"])).unwrap(), Ended::Alike("a dynamic error"));
        let near = judge(json!(["exact", "bounds", "exact"]), json!([])).unwrap();
        assert_eq!(near, Ended::Alike("numbers between the bounds"));
        // The verdict has the first byte that is wrong.
        let wrong = |buffer: usize, byte: usize, what: &str| {
            let mut verdicts = [json!("exact"), json!("bounds"), json!("exact")];
            verdicts[buffer] = json!({ "outside": byte });
            let said = format!("{what} there, which is not allowed");
            assert_eq!(judge(json!(verdicts), json!([])).unwrap(), Ended::Different(said));
        };
        wrong(0, 4, "rf[1] is 5e-1");
        wrong(1, 6, "ri[1] is -1");
        wrong(2, 0, "ru[0] is 1");
        // A buffer without a verdict is one that the module does not name, which nobody writes.
        let unnamed =
            judge_run(&json!({ "verdicts": [null, "exact", "exact"], "errors": [] }), &out).unwrap();
        assert_eq!(
            unnamed,
            Ended::Different("rf[0] was written there, and the module does not name it".into())
        );
        let empty = ["0000000000000000".to_string(), out[1].clone(), out[2].clone()];
        let unnamed =
            judge_run(&json!({ "verdicts": [null, "exact", "exact"], "errors": [] }), &empty).unwrap();
        assert_eq!(unnamed, Ended::Alike("the same numbers"));
        assert!(judge(json!(["exact", "exact"]), json!([])).is_err());
        assert!(judge(json!(["exact", "exact", "fine"]), json!([])).is_err());
        assert!(judge(json!([{ "outside": 400 }, "exact", "exact"]), json!([])).is_err());
    }
}
