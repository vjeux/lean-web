//! `cargo xtask differential webgpu`: what Chromium and Firefox say of programs that nobody wrote (`calls.rs`), against our own page (spec 026 FR17). Both compute with SwiftShader, on the processor.
//!
//! Each call has to give the same in all three: the same exception, the same errors of the device, the same attributes of what comes of it, and the same bytes where something is read back. A difference that
//! `docs/disagreements.md` has is counted apart, as `known`, and ends the comparison of its program, since later calls hang on it. The others are made smaller and kept, each as a file that `--case` takes.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use browsers::{Browser, Kind, Site};
use conformance::{Compared, Given, Limits, Outcome, Program as Runner, Worker, excerpt};
use notation::idl::Idl;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::calls::{self, Call, Program};
use crate::known::{self, Before};
use crate::profiles;

/// What both have: how calls are made, and what is said of each.
const CALLS: &str = include_str!("calls.js");

const IDL: &str = "spec-data/webgpu/20261116/idl.txt";

const BROWSERS: [&str; 2] = ["chromium", "firefox"];

/// The most differences that are kept, and how often a program that is different is asked again with less in it.
const FINDS: usize = 40;
const TRIES: usize = 200;

/// How many programs a browser gets at once. If one of them ends it, each is asked alone.
const AT_ONCE: usize = 8;

const FOR_A_BROWSER: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 12_288 };
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(120), memory: 8_192 };

/// The browsers keep several processors busy: their own processes, SwiftShader's threads, and the Lean beside them.
const PROCESSORS: usize = 5;

/// A difference as it is kept.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    browser: String,
    #[serde(flatten)]
    program: Program,
}

/// How a program ended against one browser.
#[derive(Clone, Debug, PartialEq)]
enum Ended {
    Alike(&'static str),
    /// One side has no answer: that says nothing.
    Left(String),
    /// A line of `docs/disagreements.md` says why.
    Known(&'static str),
    /// The place of the call, and what the two say.
    Different(usize, String),
}

/// The first call of which the two do not say the same, where no row says why. What comes behind a known one is compared too, as long as it is the same.
fn judge(browser: &str, program: &Program, ours: &[Value], theirs: &[Value]) -> Result<Ended> {
    ensure!(
        ours.len() == program.calls.len(),
        "{} answers of ours to {} calls",
        ours.len(),
        program.calls.len()
    );
    if has_ended(theirs) {
        let what = format!("here it goes on, there {}", theirs[0]);
        let different = Ended::Different(program.calls.len() - 1, what);
        return Ok(known::ending(browser, program).map_or(different, Ended::Known));
    }
    if theirs.len() != ours.len() {
        return Ok(Ended::Left(format!("{} answers of a browser to {} calls", theirs.len(), ours.len())));
    }
    let mut first = None;
    for at in (0..ours.len()).filter(|at| ours[*at] != theirs[*at]) {
        let before = Before { program, theirs, at };
        let [one, other] = [&ours[at], &theirs[at]].map(|one| known::without_signs_of_zeros(&before, one));
        if one.is_some() && one == other {
            continue;
        }
        match (known::row(browser, &before, &ours[at], &theirs[at]), first) {
            (Some(row), None) => first = Some(row),
            (Some(_), Some(_)) => {}
            // What hangs on a call that the two see differently is another thing in each of them.
            (None, Some(row)) => return Ok(Ended::Known(row)),
            (None, None) if program.calls[at].2.starts_with('#') && known::is_open(program) => {
                return Ok(Ended::Alike("vertices beyond their buffer, which each may draw otherwise"));
            }
            (None, None) => {
                let what = format!(
                    "here {}, there {}",
                    excerpt(&ours[at].to_string()),
                    excerpt(&theirs[at].to_string())
                );
                return Ok(Ended::Different(at, what));
            }
        }
    }
    if let Some(row) = first {
        return Ok(Ended::Known(row));
    }
    let has = |name: &str| ours.iter().any(|one| one.get(name).is_some());
    Ok(Ended::Alike(match (has("throws"), has("error")) {
        (true, _) => "the same, with an exception",
        (false, true) => "the same, with an error of the device",
        (false, false) => "the same, and all calls are right",
    }))
}

/// What our page is asked for a program.
pub fn question(program: &Program) -> Result<Value> {
    let calls = serde_json::to_string(&program.calls)?;
    let script = format!(
        "prepare({}).then(() => run({calls})).then((all) => print(JSON.stringify(all)));",
        json!(program.features)
    );
    Ok(json!({ "folder": ".", "before": [CALLS], "script": script }))
}

/// What is in its answer: that of each call, or why there is none.
pub fn said(answer: &Value) -> Result<Result<Vec<Value>, String>> {
    let said = answer["printed"].as_array().and_then(|all| all.last()).and_then(Value::as_str);
    let why = ["unsupported", "error", "limit"].into_iter().find_map(|name| answer[name].as_str());
    Ok(match (said, why) {
        (_, Some(why)) => Err(why.to_string()),
        (Some(said), None) => Ok(serde_json::from_str(said).context("the page's answer is no list")?),
        (None, None) => Err("it says nothing".into()),
    })
}

/// What our page says of a program, or why it has no answer.
fn ask(page: &mut Worker, program: &Program) -> Result<Result<Vec<Value>, String>> {
    Ok(match page.ask::<Value>(&question(program)?)? {
        Outcome::Answer(answer) => said(&answer)?.map_err(|why| format!("our page: {why}")),
        Outcome::Broken(why) => Err(format!("our page: {why}")),
        Outcome::OutOfTime => Err("our page has no answer in time".into()),
        Outcome::OutOfMemory(size) => Err(format!("our page has no answer with {size} MB")),
    })
}

/// What begins the word for a browser whose process ended, with how it did.
const ENDED: &str = "the browser ended (";

/// The answer of a browser that ended, as a file of `tests/profiles/webgpu-calls/` has it. It is the answer to all of a program, for the page had no time to say how far it came.
fn is_over(why: &str) -> Option<Value> {
    Some(json!({ "ends": why.strip_prefix(ENDED)?.strip_suffix(')')? }))
}

/// Whether these are the answers of a browser that ended.
fn has_ended(answers: &[Value]) -> bool {
    matches!(answers, [one] if one.get("ends").is_some())
}

/// The browser's answers. A program that ends the browser, or that has no answer in time, is found by asking each alone.
fn asked(browser: &mut Browser, programs: &[&Program]) -> Result<Vec<Result<Vec<Value>, String>>> {
    let why = match browser.ask::<Vec<Vec<Value>>>(&programs)? {
        Outcome::Answer(all) if all.len() == programs.len() => return Ok(all.into_iter().map(Ok).collect()),
        Outcome::Answer(_) => "not as many answers".to_string(),
        Outcome::Broken(why) => why,
        Outcome::OutOfTime => "no answer in time".to_string(),
        Outcome::OutOfMemory(size) => format!("{size} MB of memory"),
    };
    if programs.len() == 1 {
        return Ok(vec![is_over(&why).map(|ends| vec![ends]).ok_or_else(|| format!("the browser: {why}"))]);
    }
    let alone: Result<Vec<_>> =
        programs.iter().map(|one| asked(browser, std::slice::from_ref(one))).collect();
    Ok(alone?.into_iter().flatten().collect())
}

/// The IDL of WebGPU, in the checkout that this runs in.
fn idl() -> Result<Idl> {
    calls::idl(&std::fs::read_to_string(IDL).with_context(|| format!("reading {IDL}"))?)
}

/// A case of `tests/profiles/webgpu-calls/` with what each browser gives for it now. What the text gives is there before, and no program writes it (`Given::with_answers`).
fn with_answers(options: &Options, path: &Path) -> Result<String> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let given = Given::read(&text)?;
    let program = profiles::program(&given)?;
    let mut page = Worker::new(options.runner.clone(), LIMITS);
    let ours = profiles::last(&ask(&mut page, &program)?.map_err(anyhow::Error::msg)?)?;
    let ours = ["standard"].into_iter().chain(BROWSERS).map(|name| (name.to_string(), ours.clone()));
    let mut all = BTreeMap::new();
    for name in BROWSERS {
        let theirs =
            asked(&mut options.browser(name)?, &[&program])?.pop().context("one question has one answer")?;
        all.insert(name.to_string(), profiles::last(&theirs.map_err(anyhow::Error::msg)?)?);
    }
    Ok(given.with_answers(all, &ours.collect())?.write())
}

struct Options {
    runner: Runner,
    inputs: BTreeMap<String, PathBuf>,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
    asks: Vec<PathBuf>,
}

fn options(mut arguments: impl Iterator<Item = String>) -> Result<Options> {
    let name = arguments.next().context("which comparison?")?;
    ensure!(name == "webgpu", "no comparison `{name}`: there is webgpu");
    let (mut runner, mut found, mut inputs) = (None, None, BTreeMap::new());
    let (mut seed, mut seconds, mut cases, mut programs, mut asks) = (0, 30, vec![], vec![], vec![]);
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
            "--ask" => asks.push(value.into()),
            // A program by its seed, for whoever changes what writes them: it stays in the directory of what is found.
            "--program" => programs.push(number()?),
            _ => bail!("no option {argument}"),
        }
    }
    let runner = Runner { path: runner.context("no --runner <executable>")?, args: Vec::new() };
    let found = found.context("no --found <directory>")?;
    for seed in programs {
        let (family, program) = calls::program(&idl()?, seed);
        let path = found.join(format!("{family}-{seed}.json"));
        std::fs::create_dir_all(&found)?;
        std::fs::write(&path, serde_json::to_string(&Case { browser: BROWSERS[0].into(), program })?)?;
        cases.push(path);
    }
    Ok(Options { runner, inputs, found, seed, seconds, cases, asks })
}

impl Options {
    fn browser(&self, name: &str) -> Result<Browser> {
        let input =
            |name: &str| self.inputs.get(name).with_context(|| format!("no --input {name}=<directory>"));
        // SwiftShader comes with Chromium.
        Ok(Browser::new(Kind::named(name)?, input(name)?, Site::new(CALLS), FOR_A_BROWSER)
            .with_webgpu(input("chromium")?))
    }
}

/// How one program ends against one browser.
fn compare(
    name: &str,
    program: &Program,
    browser: &mut Browser,
    page: &mut Worker,
) -> Result<(Ended, [Vec<Value>; 2])> {
    let theirs = asked(browser, &[program])?.pop().context("one question has one answer")?;
    let ours = ask(page, program)?;
    Ok(match (ours, theirs) {
        (Ok(ours), Ok(theirs)) => (judge(name, program, &ours, &theirs)?, [ours, theirs]),
        (Err(why), _) | (_, Err(why)) => (Ended::Left(why), [vec![], vec![]]),
    })
}

/// What a difference is about: the method, and whether each side throws, has an error or gives something else.
fn kind(program: &Program, ended: &Ended) -> Option<String> {
    let Ended::Different(i, what) = ended else { return None };
    let shape: String = what.chars().filter(|c| !c.is_ascii_digit()).collect();
    Some(format!("{}: {shape}", program.calls[*i].2))
}

/// A program with fewer calls that has the same difference.
fn reduced(
    name: &str,
    program: &Program,
    ended: &Ended,
    browser: &mut Browser,
    page: &mut Worker,
) -> Result<(Program, Ended)> {
    let Ended::Different(last, _) = ended else { return Ok((program.clone(), ended.clone())) };
    let wanted = kind(program, ended);
    // What comes after it has nothing to do with it.
    let mut small = Program { features: program.features.clone(), calls: program.calls[..=*last].to_vec() };
    let mut best = ended.clone();
    let (mut tries, mut size) = (0, small.calls.len() / 2);
    while size > 0 && tries < TRIES {
        let mut from = 0;
        while from + size < small.calls.len() && tries < TRIES {
            let mut next = small.clone();
            next.calls.drain(from..from + size);
            tries += 1;
            let (ended, _) = compare(name, &next, browser, page)?;
            if kind(&next, &ended) == wanted {
                (small, best) = (next, ended);
            } else {
                from += size;
            }
        }
        size /= 2;
    }
    if !small.features.is_empty() {
        let next = Program { features: vec![], calls: small.calls.clone() };
        let (ended, _) = compare(name, &next, browser, page)?;
        if kind(&next, &ended) == wanted {
            (small, best) = (next, ended);
        }
    }
    Ok((small, best))
}

/// The calls of a program as somebody would write them.
fn shown(program: &Program) -> String {
    let line = |Call(name, on, method, arguments): &Call| {
        let all: Vec<String> = arguments.iter().map(|one| excerpt(&one.to_string())).collect();
        let first = if name == "_" { String::new() } else { format!("{name} = ") };
        format!("  {first}{on}.{method}({})", all.join(", "))
    };
    let features = if program.features.is_empty() {
        String::new()
    } else {
        format!("  with {}\n", program.features.join(", "))
    };
    features + &program.calls.iter().map(line).collect::<Vec<_>>().join("\n")
}

/// Run the cases that are given.
fn again(options: &Options) -> Result<bool> {
    let mut page = Worker::new(options.runner.clone(), LIMITS);
    let mut is_good = true;
    for path in &options.cases {
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        let case: Case =
            serde_json::from_str(&text).with_context(|| format!("reading {}", path.display()))?;
        let mut browser = options.browser(&case.browser)?;
        let (ended, [ours, theirs]) = compare(&case.browser, &case.program, &mut browser, &mut page)?;
        println!("{}: {ended:?}", path.display());
        let calls = shown(&case.program);
        let after = calls.lines().skip(usize::from(!case.program.features.is_empty()));
        for (call, (ours, theirs)) in after.zip(ours.iter().zip(&theirs)) {
            let theirs = if ours == theirs { String::new() } else { format!("\n      there {theirs}") };
            println!("{call}\n      {ours}{theirs}");
        }
        is_good &= !matches!(ended, Ended::Different(..));
    }
    Ok(is_good)
}

fn run(options: &Options) -> Result<bool> {
    if !options.cases.is_empty() {
        return again(options);
    }
    if !options.asks.is_empty() {
        for path in &options.asks {
            std::fs::write(
                path,
                with_answers(options, path).with_context(|| format!("asking {}", path.display()))?,
            )?;
        }
        return Ok(true);
    }
    // What is known of a browser counts for nothing if it doesn't do so any more.
    for name in BROWSERS {
        let mut browser = options.browser(name)?;
        let count = profiles::held(Path::new("."), name, |program| {
            asked(&mut browser, &[program])?
                .pop()
                .context("one question has one answer")?
                .map_err(anyhow::Error::msg)
        })?;
        println!("{name}: {count} cases of `tests/profiles/webgpu-calls/` are as their files say");
    }
    let idl = idl()?;
    std::fs::create_dir_all(&options.found)?;
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    let (next, finds) = (AtomicU64::new(options.seed.wrapping_mul(1 << 32)), AtomicUsize::new(0));
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    let known: Mutex<BTreeMap<&str, usize>> = Mutex::default();
    let kinds: Mutex<BTreeMap<String, usize>> = Mutex::default();
    let (compared, left, calls) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    let work = || -> Result<()> {
        let mut page = Worker::new(options.runner.clone(), LIMITS);
        let mut browsers = BTreeMap::new();
        for name in BROWSERS {
            browsers.insert(name, options.browser(name)?);
        }
        while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
            let all: Vec<(u64, &str, Program)> = (0..AT_ONCE)
                .map(|_| {
                    let seed = next.fetch_add(1, Ordering::Relaxed);
                    let (family, program) = calls::program(&idl, seed);
                    (seed, family, program)
                })
                .collect();
            let ours = all.iter().map(|(.., program)| ask(&mut page, program)).collect::<Result<Vec<_>>>()?;
            for (name, browser) in &mut browsers {
                let programs: Vec<&Program> = all.iter().map(|(.., program)| program).collect();
                let theirs = asked(browser, &programs)?;
                for ((seed, family, program), (ours, theirs)) in all.iter().zip(ours.iter().zip(theirs)) {
                    let ended = match (ours, theirs) {
                        (Ok(ours), Ok(theirs)) => judge(name, program, ours, &theirs)?,
                        (Err(why), _) => Ended::Left(why.clone()),
                        (_, Err(why)) => Ended::Left(why),
                    };
                    let what = match &ended {
                        Ended::Alike(what) => what.to_string(),
                        Ended::Known(row) => {
                            *known.lock().unwrap_or_else(PoisonError::into_inner).entry(*row).or_default() +=
                                1;
                            format!("known, {row}")
                        }
                        Ended::Left(why) => {
                            println!("{name}, {family}, --program {seed}: {}", excerpt(why));
                            format!("left out, {}", excerpt(why))
                        }
                        Ended::Different(..) => {
                            // Many programs have the same difference, and it is made small and kept three times.
                            let kind = format!("{name}, {}", kind(program, &ended).unwrap_or_default());
                            let count = {
                                let mut kinds = kinds.lock().unwrap_or_else(PoisonError::into_inner);
                                let count = kinds.entry(kind).or_default();
                                *count += 1;
                                *count
                            };
                            finds.fetch_add(usize::from(count <= 3), Ordering::Relaxed);
                            if count <= 3 {
                                let (small, ended) = reduced(name, program, &ended, browser, &mut page)?;
                                let path = options.found.join(format!("{name}-{seed}.json"));
                                let case = Case { browser: name.to_string(), program: small.clone() };
                                std::fs::write(&path, serde_json::to_string(&case)?)?;
                                let what = if let Ended::Different(_, what) = &ended { what } else { "" };
                                println!("{}: {what}\n{}", path.display(), shown(&small));
                            }
                            "DIFFERENT".to_string()
                        }
                    };
                    let counter = if matches!(ended, Ended::Left(_)) { &left } else { &compared };
                    counter.fetch_add(1, Ordering::Relaxed);
                    calls.fetch_add(program.calls.len(), Ordering::Relaxed);
                    let mut counts = counts.lock().unwrap_or_else(PoisonError::into_inner);
                    *counts.entry(format!("{name}, {family}: {what}")).or_default() += 1;
                }
            }
        }
        Ok(())
    };
    std::thread::scope(|scope| {
        let threads = (processors::share() / PROCESSORS).max(1);
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        workers.into_iter().try_for_each(|worker| {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the comparison ended"))?
        })
    })?;
    let counts = counts.into_inner().unwrap_or_else(PoisonError::into_inner);
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let kinds = kinds.into_inner().unwrap_or_else(PoisonError::into_inner);
    kinds.iter().for_each(|(what, count)| println!("{count:>9}  different: {what}"));
    let (cases, left) = (compared.into_inner(), left.into_inner());
    let differ: usize = kinds.values().sum();
    println!("{} calls", calls.into_inner());
    ensure!(cases > 0, "nothing was compared");
    // Where nearly every program is wrong somewhere, little of it is compared.
    let right: usize =
        counts.iter().filter(|(what, _)| what.ends_with("all calls are right")).map(|(_, count)| count).sum();
    ensure!(right * 5 >= cases, "only {right} of {cases} programs are right in all calls");
    // Too many without an answer would hide what is wrong with them.
    ensure!(left * 20 <= cases, "{left} programs have no answer on one side, beside {cases} that have");
    let known = known.into_inner().unwrap_or_else(PoisonError::into_inner);
    let rows: Vec<(String, usize)> = known.iter().map(|(row, count)| (profiles::row(row), *count)).collect();
    Compared::of(Path::new("."), (cases, differ), rows.iter().map(|(row, count)| (row.as_str(), *count)))?
        .say()?;
    Ok(differ == 0)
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

    fn all() -> Idl {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        calls::idl(&std::fs::read_to_string(root.join(IDL)).unwrap()).unwrap()
    }

    /// spec 026 FR17, spec 004 FR6: one answer that is another one is a difference, with the call that has it, whether it is a byte, an error, or an exception; and an answer too few is none.
    #[test]
    fn other_answers_are_refused() {
        let call = |method: &str| Call("_".into(), "device".into(), method.into(), vec![]);
        let program = Program { features: vec![], calls: vec![call("createSampler"), call("#bytes")] };
        let ours = vec![json!({ "gives": { "is": "GPUSampler", "label": "" } }), json!({ "gives": "00ff" })];
        let judge = |theirs: &[Value]| judge("chromium", &program, &ours, theirs).unwrap();
        assert_eq!(judge(&ours), Ended::Alike("the same, and all calls are right"));
        let place = |ended: Ended| if let Ended::Different(i, _) = ended { Some(i) } else { None };
        assert_eq!(place(judge(&[ours[0].clone(), json!({ "gives": "00fe" })])), Some(1));
        assert_eq!(place(judge(&[json!({ "throws": "TypeError" }), ours[1].clone()])), Some(0));
        let with_an_error =
            json!({ "gives": { "is": "GPUSampler", "label": "" }, "error": "GPUValidationError" });
        assert_eq!(place(judge(&[with_an_error, ours[1].clone()])), Some(0));
        assert!(matches!(judge(&ours[..1]), Ended::Left(_)));
        // A browser whose process ends does something else than our page, and one that takes too long says nothing.
        let over = is_over("the browser ended (exit status: 11)").unwrap();
        assert_eq!(over, json!({ "ends": "exit status: 11" }));
        assert_eq!(place(judge(&[over])), Some(1));
        assert_eq!(is_over("no answer in time"), None);
    }

    /// spec 026 FR17: every family writes programs, the same one for a seed, in which each name that a call uses is one that an earlier call gave.
    #[test]
    fn programs_name_what_there_is() {
        let idl = all();
        let mut families = BTreeMap::new();
        for seed in 0..600 {
            let (family, program) = calls::program(&idl, seed);
            assert_eq!(calls::program(&idl, seed), (family, program.clone()));
            *families.entry(family).or_insert(0) += 1;
            let mut names: Vec<String> = ["device", "queue", "adapter", "gpu"].map(String::from).to_vec();
            for Call(name, on, method, arguments) in &program.calls {
                assert!(names.contains(on), "{seed}: {method} on {on}");
                let mut used = Vec::new();
                arguments.iter().for_each(|one| names_in(one, &mut used));
                used.iter().for_each(|one| assert!(names.contains(one), "{seed}: {method} with {one}"));
                names.push(name.clone());
            }
            let case = Case { browser: "firefox".into(), program };
            let kept: Case = serde_json::from_str(&serde_json::to_string(&case).unwrap()).unwrap();
            assert_eq!(kept.program, case.program);
        }
        assert_eq!(families.len(), calls::FAMILIES.len());
    }

    fn names_in(value: &Value, out: &mut Vec<String>) {
        match value {
            Value::Object(own) => match own.get("$") {
                Some(name) => out.push(name.as_str().unwrap().to_string()),
                None => own.values().for_each(|one| names_in(one, out)),
            },
            Value::Array(all) => all.iter().for_each(|one| names_in(one, out)),
            _ => {}
        }
    }
}
