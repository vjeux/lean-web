//! The suite `wpt` (spec 004 FR2): pages of web-platform-tests in the Lean program `lean-web-wpt`, each with a verdict for every subtest.
//!
//! A case is a test by its address from the root of the suite: a file in one scope and one variant. Its parts are its subtests, by their names. The program opens the page and asks for what the page wants of the network;
//! `server` answers from the files. What a subtest gives is what `testharness.js` says of it. One whose work came to a step that nobody has written yet is skipped, by the name of that step, and the others go on
//! (`lean/Run/Harness.lean`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Asked, Case, Cause, Inputs, NO_TEST, Over, Status, Suite, Verdict, excerpt};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::files::{self, Kind, Tests};

use crate::pipes::{Body, Response};
use crate::server::{Answer, Server, address, reason, walk};

/// The inputs that have parts of the suite.
pub const INPUTS: [&str; 2] = ["wpt", "wpt-css"];

/// What is of our own here, from the project's `tests/`: the files that the suite leaves to whoever runs it, and in `own/` pages about the harness itself.
pub const OWN: &str = "wpt";

/// Each of these files, by the path that the suite has for it.
pub const FILES: [(&str, &str); 2] = [
    ("resources/testharnessreport.js", "report.js"),
    ("resources/testdriver-vendor.js", "testdriver-vendor.js"),
];

/// The pages about the harness, `own/<name>.html`, each with what comes of it in `own/<name>.txt`: a line for the page itself, `<status>: <why>`, and one for each subtest, `<status> <its name>: <why>`.
const PAGES: &str = "own";

/// What is not run, and why, from the project's `tests/`.
const SKIPS: &str = "expectations/wpt/skip.toml";

/// The steps that a page may take: what two minutes of the semantics are, about, of which the harness itself takes 34 million. One with a longer time, which the suite gives a minute in the place of ten seconds, has three times as many.
const STEPS: u64 = 150_000_000;

/// Where the cases come from, which each of them has in its request.
#[derive(Debug, Default)]
pub struct Wpt;

/// The server of the suite, with the files of these directories and of our own.
pub fn server(mut roots: Vec<PathBuf>, own: &Path) -> Server {
    let files = FILES.iter().map(|(path, file)| (*path, own.join(file))).collect();
    roots.push(own.to_path_buf());
    Server { roots, own: files }
}

/// The skip list (spec 004, Annex A).
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Skips {
    /// What is left out, whoever names it.
    directories: BTreeMap<String, String>,
    /// What nobody has run yet. It runs as soon as a slice has it.
    later: BTreeMap<String, String>,
}

impl Skips {
    pub fn read(text: &str) -> Result<Skips> {
        let read: Skips = toml::from_str(text).context("reading the skip list")?;
        let without = read.directories.iter().chain(&read.later).find(|(_, why)| why.trim().is_empty());
        ensure!(without.is_none(), "{}: no reason", without.map_or("", |(own, _)| own));
        Ok(read)
    }

    /// The reason that a list has for a test, by the innermost directory that it names.
    fn of<'a>(list: &'a BTreeMap<String, String>, path: &str) -> Option<&'a str> {
        let own = list.iter().filter(|(directory, _)| conformance::is_in(path, directory));
        own.max_by_key(|(directory, _)| directory.len()).map(|(_, why)| why.as_str())
    }

    /// What is on it and has no test.
    fn without_a_test(&self, tests: &[(String, Tests)]) -> Vec<&str> {
        let has_one = |own: &&String| tests.iter().any(|(path, _)| conformance::is_in(path, own));
        let all = self.directories.keys().chain(self.later.keys());
        all.filter(|own| !has_one(own)).map(String::as_str).collect()
    }
}

/// Every file of the inputs that is a test, with its tests.
pub fn all(roots: &[&Path]) -> Result<Vec<(String, Tests)>> {
    let mut paths: BTreeMap<String, &Path> = BTreeMap::new();
    for root in roots {
        let files = walk(root).with_context(|| format!("reading {}", root.display()))?;
        paths.extend(files.into_iter().map(|path| (path, *root)));
    }
    let paths: Vec<(String, &Path)> = paths.into_iter().collect();
    let read = |(path, root): &(String, &Path)| -> Result<Option<(String, Tests)>> {
        // Most files are none, and their names say so.
        let content = match files::may_be_one(path) {
            true => std::fs::read(root.join(path)).with_context(|| format!("reading {path}"))?,
            false => Vec::new(),
        };
        let tests = files::tests(path, &content).with_context(|| format!("in {path}"))?;
        Ok(tests.map(|tests| (path.clone(), tests)))
    };
    processors::in_parallel(&paths, read).into_iter().filter_map(Result::transpose).collect()
}

/// Why no page of this kind runs here, when none does.
fn why_not(kind: Kind) -> Option<Cause> {
    let later = |why: &str| Some(Cause::left_out(why, None));
    let never = |why: &str| Some(Cause::left_out(why, Some(NO_TEST)));
    match kind {
        Kind::Harness | Kind::Crash => None,
        Kind::Reference => later("a reference test, which compares the drawings of two pages"),
        Kind::Print => later("a reference test for what is printed"),
        Kind::Manual => never("a person does it"),
        Kind::Visual => never("a person looks at it"),
        Kind::WebDriver => later("a test of WebDriver"),
        Kind::Accessibility => later("a test of what assistive technology is told"),
        Kind::Conformance => never("a document for programs that check documents"),
        Kind::Test262 => never("a copy of a test that the suite test262 has"),
    }
}

/// Why a page with a harness doesn't run that needs a scope which nobody has written yet.
fn why_not_in(address: &str) -> Option<Cause> {
    let path = address.split(['?', '#']).next().unwrap_or_default();
    let why = match path.rsplit('/').next().unwrap_or_default() {
        file if file.contains(".shadowrealm-in-") => "in a ShadowRealm",
        file if file.contains(".serviceworker") => "in a service worker",
        file if file.contains(".sharedworker") => "in a shared worker",
        file if file.ends_with(".worker.html") || file.ends_with(".worker-module.html") => "in a worker",
        file if file.ends_with(".any.js") => "in the shell of an engine",
        file if file.ends_with(".extension.html") => "with an extension of a browser",
        _ => return None,
    };
    Some(Cause::left_out(format!("a test that runs {why}"), None))
}

/// The name of a test as the expectations can have it.
fn id(address: &str) -> String {
    address.replace(' ', "%20")
}

/// The pages about the harness, each with what comes of it.
fn own_pages(own: &Path) -> Result<Vec<Case>> {
    let pages = walk(&own.join(PAGES)).with_context(|| format!("reading {}", own.display()))?;
    let pages = pages.iter().filter_map(|file| file.strip_suffix(".html"));
    let case = |name: &str| -> Result<Case> {
        let file = own.join(PAGES).join(format!("{name}.txt"));
        let text = std::fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
        let request = json!({ "is_long": false, "is_crash": false });
        Ok(Case { id: format!("{PAGES}/{name}.html"), request, expected: json!(text) })
    };
    pages.map(case).collect()
}

/// The tests that run, and those that don't with the reasons.
type Sorted = (Vec<Case>, Vec<(String, Cause)>);

impl Wpt {
    fn sorted(&self, inputs: &Inputs) -> Result<Sorted> {
        let roots: Vec<&Path> = INPUTS.iter().map(|input| inputs.directory(input)).collect::<Result<_>>()?;
        let file = inputs.own().join(SKIPS);
        let text = std::fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
        let skips = Skips::read(&text).with_context(|| format!("in {}", file.display()))?;
        let tests = all(&roots)?;
        let gone = skips.without_a_test(&tests);
        ensure!(gone.is_empty(), "the skip list names what has no test: {}", gone.join(", "));
        let (mut cases, mut left) = (own_pages(&inputs.own().join(OWN))?, Vec::new());
        for (path, Tests { kind, addresses, is_long }) in tests {
            let skipped = Skips::of(&skips.directories, &path).map(|why| Cause::left_out(why, None));
            let cause = skipped.or_else(|| why_not(kind));
            let later = Skips::of(&skips.later, &path);
            let request = json!({ "is_long": is_long, "is_crash": kind == Kind::Crash, "later": later });
            for address in addresses {
                match cause.clone().or_else(|| why_not_in(&address)) {
                    Some(cause) => left.push((id(&address), cause)),
                    None => {
                        cases.push(Case { id: id(&address), request: request.clone(), expected: Value::Null })
                    }
                }
            }
        }
        Ok((cases, left))
    }
}

/// What the page says, line by line (`tests/wpt/report.js`).
#[derive(Debug, Deserialize)]
#[serde(rename_all = "lowercase", deny_unknown_fields)]
enum Said {
    /// A subtest begins, by its name.
    Began(Option<String>),
    /// What came of it, and why it stopped if it did.
    Ended {
        name: Option<String>,
        status: u64,
        message: Option<String>,
        stopped: Option<String>,
    },
    Harness {
        status: u64,
        message: Option<String>,
    },
}

/// The last answer of the program for a page.
#[derive(Debug, Deserialize)]
struct Told {
    said: Vec<String>,
    /// What stopped, and the numbers of the subtests whose work it was.
    stops: Vec<(String, String)>,
    /// What would have gone on, and nobody has written yet.
    waits: Vec<String>,
    errors: Vec<String>,
    over: Option<String>,
}

/// What a page comes to.
#[derive(Debug, PartialEq, Eq)]
struct Judged {
    itself: Verdict,
    subtests: Vec<(String, Verdict)>,
}

fn verdict(status: Status, why: impl Into<String>) -> Verdict {
    Verdict { status, why: why.into() }
}

/// What it means that work came to its end for this reason.
fn stopped(why: &str) -> Verdict {
    let status = match why {
        _ if why.starts_with("unsupported: ") => Status::Skip,
        _ if why.starts_with("limit: ") => Status::Timeout,
        _ => Status::Crash,
    };
    verdict(status, excerpt(why))
}

/// What nobody brings to a page that waits.
const WAITS: &str = "it waits for something that does not come";

/// The results of the suite's harness.
fn of_a_harness(told: &Told) -> Result<Judged> {
    // Of the page itself, and not of a subtest.
    let outside = told.stops.iter().find(|(_, tests)| tests.is_empty()).map(|(why, _)| stopped(why));
    let on_the_page = told.over.as_deref().map(stopped).or(outside);
    let waits = told.waits.first().map(|what| stopped(&format!("unsupported: {what}")));
    let without_end = || on_the_page.clone().or(waits.clone());
    let mut harness = None;
    let mut subtests: Vec<(String, Option<Verdict>)> = Vec::new();
    let named = |name: Option<String>| one_line(&name.unwrap_or_default());
    for line in &told.said {
        let said = serde_json::from_str(line).with_context(|| format!("reading `{}`", excerpt(line)))?;
        match said {
            Said::Began(name) => subtests.push((named(name), None)),
            Said::Ended { name, status, message, stopped: why } => {
                let name = named(name);
                let message = message.filter(|message| !message.trim().is_empty());
                let message = message.map_or("no reason".to_string(), |message| one_line(&message));
                let result = match (why, status) {
                    (Some(why), _) => stopped(&why),
                    (None, 0) => Verdict::pass(),
                    // What the page would be without the step that stopped, nobody knows.
                    (None, 1) => on_the_page.clone().unwrap_or_else(|| Verdict::fail(excerpt(&message))),
                    (None, 2) => without_end().unwrap_or_else(|| Verdict::fail(WAITS)),
                    (None, 3) => without_end().unwrap_or_else(|| Verdict::fail("it is not run")),
                    (None, 4) => verdict(Status::Skip, format!("optional: {}", excerpt(&message))),
                    (None, other) => anyhow::bail!("no status {other}"),
                };
                let own = subtests.iter_mut().find(|(own, known)| *own == name && known.is_none());
                match own {
                    Some((_, known)) => *known = Some(result),
                    // One of a worker begins there.
                    None => subtests.push((name, Some(result))),
                }
            }
            Said::Harness { status, message } => harness = Some((status, message.unwrap_or_default())),
        }
    }
    let of_the_harness = |said: &str| Verdict::fail(format!("the harness: {said}"));
    let itself = match (on_the_page.clone(), &harness) {
        (Some(stopped), _) => stopped,
        (None, Some((0, _))) => Verdict::pass(),
        (None, Some((1, message))) => of_the_harness(&excerpt(&one_line(message))),
        (None, Some((2, _))) => without_end().unwrap_or_else(|| of_the_harness(WAITS)),
        (None, Some((3, message))) => verdict(Status::Skip, format!("optional: {}", excerpt(message))),
        (None, Some((other, _))) => anyhow::bail!("no status {other} of a harness"),
        (None, None) => without_end().unwrap_or_else(|| match told.errors.first() {
            Some(error) => Verdict::fail(format!("no results, after {}", excerpt(&one_line(error)))),
            None => Verdict::fail("no results"),
        }),
    };
    let left = without_end().unwrap_or_else(|| Verdict::fail("no result"));
    // Names should be alone in a file, and some are not.
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let subtests = subtests.into_iter().map(|(name, result)| {
        let times = seen.entry(name.clone()).or_default();
        *times += 1;
        let name = if *times > 1 { format!("{name} ({times})") } else { name };
        (name, result.unwrap_or_else(|| left.clone()))
    });
    Ok(Judged { subtests: subtests.collect(), itself })
}

/// A text on one line, with `\n` for a line feed.
fn one_line(text: &str) -> String {
    let text: String = text.chars().map(|c| if c.is_control() && c != '\n' { ' ' } else { c }).collect();
    let text = text.replace('\n', "\\n");
    if text.trim().is_empty() { "(no name)".to_string() } else { text }
}

/// The result of a crash test, which passes “when the run ends, with whatever result”.
fn of_a_crash_test(told: &Told) -> Verdict {
    let why = told.over.as_deref().or_else(|| told.stops.first().map(|(why, _)| why.as_str()));
    why.map_or_else(Verdict::pass, stopped)
}

/// Where the program finds the bytes of a response.
fn put_body(body: Body, into: &mut Value) {
    match body {
        Body::File(path) => into["file"] = json!(path),
        Body::Bytes(bytes) => {
            into["body"] = json!(bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>());
        }
    }
}

/// An answer of the server, as the program takes it.
fn as_json(answer: Answer) -> Value {
    match answer {
        Answer::NetworkError => json!({ "error": true }),
        Answer::Stops(why) => json!({ "stops": format!("unsupported: {why}") }),
        Answer::Response(Response { status, headers, body }) => {
            let headers: Vec<(&str, &str)> = headers.all().collect();
            let mut answer = json!({ "status": status, "reason": reason(status), "headers": headers });
            put_body(body, &mut answer);
            answer
        }
    }
}

/// The first question about a page: that the program opens it. Or what comes of it when it can't.
pub fn first(server: &Server, test: &str, is_long: bool) -> Result<Result<Value, Verdict>> {
    let address = address(test);
    let page = match server.answer("GET", &address, &mut 0) {
        Answer::Response(response) => response,
        other => anyhow::bail!("no page for {address}: {other:?}"),
    };
    let kind = page.headers.first("content-type").unwrap_or_default().to_string();
    let essence = kind.split(';').next().unwrap_or_default().trim();
    if essence != "text/html" {
        return Ok(Err(stopped(&format!("unsupported: a page of the type {essence}"))));
    }
    let steps = if is_long { 3 * STEPS } else { STEPS };
    let mut open = json!({ "open": address, "type": kind, "steps": steps });
    put_body(page.body, &mut open);
    Ok(Ok(open))
}

/// The answers of the server to what a page asks for.
pub fn bring(server: &Server, wants: &[Value], made: &mut u32) -> Value {
    let text = |want: &Value, at: usize| want[at].as_str().unwrap_or_default().to_string();
    let brings: Vec<Value> =
        wants.iter().map(|want| as_json(server.answer(&text(want, 0), &text(want, 1), made))).collect();
    json!({ "brings": brings })
}

/// What a page came to, as the files of our own pages have it.
fn shown(Judged { itself, subtests }: &Judged) -> String {
    let line = |name: &str, Verdict { status, why }: &Verdict| {
        let why = if why.is_empty() { String::new() } else { format!(": {why}") };
        format!("{}{name}{why}\n", status.name())
    };
    let subtests = subtests.iter().map(|(name, verdict)| line(&format!(" {name}"), verdict));
    line("", itself) + &subtests.collect::<String>()
}

/// Whether a page of our own came to what its file says, and if not, the first line that is another one.
fn is_as_said(judged: &Judged, said: &str) -> Verdict {
    let now = shown(judged);
    let most = now.lines().count().max(said.lines().count());
    let line = |text: &str, at: usize| text.lines().nth(at).unwrap_or("nothing").to_string();
    match (0..most).find(|at| line(&now, *at) != line(said, *at)) {
        None => Verdict::pass(),
        Some(at) => Verdict::fail(format!("`{}`, and not `{}`", excerpt(&line(&now, at)), line(said, at))),
    }
}

impl Suite for Wpt {
    fn name(&self) -> &str {
        "wpt"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let roots = INPUTS.iter().map(|input| Ok(inputs.directory(input)?.to_path_buf()));
        let _ = crate::SERVER.set(server(roots.collect::<Result<_>>()?, &inputs.own().join(OWN)));
        Ok(self.sorted(inputs)?.0)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        Ok(self.sorted(inputs)?.1)
    }

    fn later(&self, case: &Case) -> Option<Cause> {
        case.request["later"].as_str().map(|why| Cause::left_out(why, None))
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        verdict(Status::Crash, "a page is more than one question")
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let server = crate::SERVER.get().context("no server")?;
        let mut made = 0;
        let open = match first(server, &case.id, case.request["is_long"] == true)? {
            Ok(open) => open,
            Err(verdict) => return Ok(verdict),
        };
        let mut answer = program.ask(&open)?;
        while let Some(wants) = answer.get("wants").and_then(Value::as_array) {
            answer = program.ask(&bring(server, wants, &mut made))?;
        }
        let told: Told = serde_json::from_value(answer).context("reading the answer")?;
        if case.request["is_crash"] == true {
            return Ok(of_a_crash_test(&told));
        }
        let judged = of_a_harness(&told)?;
        if let Some(said) = case.expected.as_str() {
            return Ok(is_as_said(&judged, said));
        }
        let Judged { itself, subtests } = judged;
        for (name, verdict) in subtests {
            program.part(name, verdict);
        }
        Ok(itself)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn told(said: &[&str], stops: &[(&str, &str)], waits: &[&str], over: Option<&str>) -> Told {
        let all = |texts: &[&str]| texts.iter().map(|text| text.to_string()).collect();
        Told {
            said: all(said),
            stops: stops.iter().map(|(why, tests)| (why.to_string(), tests.to_string())).collect(),
            waits: all(waits),
            errors: Vec::new(),
            over: over.map(str::to_string),
        }
    }

    fn of(told: &Told) -> String {
        shown(&of_a_harness(told).unwrap())
    }

    const BEGUN: [&str; 4] = [
        r#"{"began":"a"}"#,
        r#"{"began":"b"}"#,
        r#"{"ended":{"name":"a","status":0,"message":null}}"#,
        r#"{"ended":{"name":"b","status":1,"message":"1 is\nnot 2"}}"#,
    ];
    const DONE: &str = r#"{"harness":{"status":0,"message":null}}"#;

    /// spec 004 FR2: each subtest has the status that the harness gives it, and the page one of its own: one whose harness has an error or comes to no end says so apart from its subtests.
    #[test]
    fn a_page_and_its_subtests_are_judged() {
        let with = |more: &[&str]| -> String { of(&told(&[&BEGUN[..], more].concat(), &[], &[], None)) };
        assert_eq!(with(&[DONE]), "pass\npass a\nfail b: 1 is\\nnot 2\n");
        assert_eq!(
            with(&[r#"{"harness":{"status":1,"message":"Error"}}"#]),
            "fail: the harness: Error\npass a\nfail b: 1 is\\nnot 2\n"
        );
        let waits = [
            r#"{"began":"c"}"#,
            r#"{"began":"d"}"#,
            r#"{"ended":{"name":"c","status":2,"message":"Test timed out"}}"#,
            r#"{"ended":{"name":"d","status":3,"message":null}}"#,
            r#"{"harness":{"status":2,"message":null}}"#,
        ];
        let end = format!("fail c: {WAITS}\nfail d: it is not run\n");
        assert_eq!(with(&waits), format!("fail: the harness: {WAITS}\npass a\nfail b: 1 is\\nnot 2\n{end}"));
        // No end of the harness, two of one name, and one of a worker, which begins there.
        assert_eq!(
            with(&[r#"{"began":"a"}"#]),
            "fail: no results\npass a\nfail b: 1 is\\nnot 2\nfail a (2): no result\n"
        );
        assert!(
            with(&[r#"{"ended":{"name":null,"status":4,"message":"x"}}"#, DONE])
                .ends_with("skip (no name): optional: x\n")
        );
        assert!(of_a_harness(&told(&["{}"], &[], &[], None)).is_err());
        assert!(
            of_a_harness(&told(&[r#"{"ended":{"name":"a","status":9,"message":null}}"#], &[], &[], None))
                .is_err()
        );
    }

    /// spec 004 FR2, FR4, FR17: what stops says so for the subtests whose work it was, and where it was the page's own, a wrong answer behind it says nothing. What a page waits for by name is no wrong answer either.
    #[test]
    fn what_stops_is_no_answer() {
        let stopped =
            r#"{"ended":{"name":"b","status":1,"message":"stops","stopped":"unsupported: get X.y"}}"#;
        let of_b =
            told(&[BEGUN[0], BEGUN[1], BEGUN[2], stopped, DONE], &[("unsupported: get X.y", "1")], &[], None);
        assert_eq!(of(&of_b), "pass\npass a\nskip b: unsupported: get X.y\n");
        let outside = told(
            &[&BEGUN[..], &[DONE]].concat(),
            &[("unsupported: Z", ""), ("unsupported: get X.y", "1")],
            &[],
            None,
        );
        assert_eq!(of(&outside), "skip: unsupported: Z\npass a\nskip b: unsupported: Z\n");
        for (why, status) in
            [("limit: steps", "timeout"), ("stuck: F, step 1: x", "crash"), ("unsupported: F", "skip")]
        {
            let over = told(&BEGUN[..3], &[], &[], Some(why));
            assert_eq!(of(&over), format!("{status}: {why}\npass a\n{status} b: {why}\n"));
            assert_eq!(of_a_crash_test(&over), stopped_(why));
        }
        let waits = [
            r#"{"ended":{"name":"b","status":2,"message":null}}"#,
            r#"{"harness":{"status":2,"message":null}}"#,
        ];
        let frames = told(&[&BEGUN[..3], &waits].concat(), &[], &["UpdateTheRendering"], None);
        assert_eq!(
            of(&frames),
            "skip: unsupported: UpdateTheRendering\npass a\nskip b: unsupported: UpdateTheRendering\n"
        );
        // What goes wrong by itself does so, whatever else the page waits for.
        let wrong = told(&[&BEGUN[..], &[DONE]].concat(), &[], &["UpdateTheRendering"], None);
        assert_eq!(of(&wrong), "pass\npass a\nfail b: 1 is\\nnot 2\n");
        assert_eq!(of_a_crash_test(&told(&[], &[], &[], None)), Verdict::pass());
    }

    use super::stopped as stopped_;

    /// spec 004 FR2: a page about the harness is held to every line of its file.
    #[test]
    fn our_own_pages_are_held_to_their_files() {
        let judged = of_a_harness(&told(&[&BEGUN[..], &[DONE]].concat(), &[], &[], None)).unwrap();
        let all = "pass\npass a\nfail b: 1 is\\nnot 2\n";
        assert_eq!(is_as_said(&judged, all), Verdict::pass());
        for wrong in [
            "pass\npass a\n",
            "pass\npass b\nfail b: 1 is\\nnot 2\n",
            "pass\npass a\nfail b: 1 is\\nnot 2\npass c\n",
            "",
        ] {
            assert_eq!(is_as_said(&judged, wrong).status, Status::Fail, "{wrong}");
        }
    }

    /// spec 004 FR2, FR1: a directory on the skip list (Annex A) has a reason and tests, and the innermost one that is named says why.
    #[test]
    fn the_skip_list_names_what_there_is() {
        let skips = Skips::read("[directories]\n\"a/b.html\" = \"x\"\n[later]\na = \"y\"\n\"a/c\" = \"z\"\n")
            .unwrap();
        let why = |list, path| Skips::of(list, path);
        assert_eq!(why(&skips.directories, "a/b.html"), Some("x"));
        assert_eq!(
            [why(&skips.later, "a/d.html"), why(&skips.later, "a/c/d.html"), why(&skips.later, "ab/c")],
            [Some("y"), Some("z"), None]
        );
        let tests = |paths: &[&str]| -> Vec<(String, Tests)> {
            let of = |path: &&str| {
                (path.to_string(), Tests { kind: Kind::Harness, addresses: vec![], is_long: false })
            };
            paths.iter().map(of).collect()
        };
        assert!(skips.without_a_test(&tests(&["a/b.html", "a/c/d.html"])).is_empty());
        assert_eq!(skips.without_a_test(&tests(&["a/b.html"])), ["a/c"]);
        for wrong in
            ["[directories]\na = \" \"\n[later]\n", "[directories]\n", "[directories]\n[later]\n[never]\n"]
        {
            assert!(Skips::read(wrong).is_err(), "{wrong}");
        }
    }
}
