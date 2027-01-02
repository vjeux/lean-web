//! The suite `pages` (`tests/pages/README.md`): whole pages with the files beside them, opened by the Lean program `lean-web-page` and by three browsers. A case is `writing/7`, the seventh page of
//! `tests/pages/writing.txt`, and says its name when it is wrong.
//!
//! **What a page shows** is what its scripts print with `print(…)`, the class of each error that nobody caught, and its tree when nothing waits any more. A case is right when it shows what one of the browsers does.
//! What the others do is a line of `docs/disagreements.md`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use browsers::{Browser, Kind, Request, Response, Site};
use conformance::{Case, Inputs, Limits, Outcome, Status, Suite, Verdict, excerpt};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::answers::{self, BROWSERS, Script};
use crate::same::first_difference;

/// Where the pages are, and what the browsers show for them, from the project's `tests/`.
const PAGES: &str = "pages";
const ANSWERS: &str = "pages/answers";

/// The topic whose pages run a second time without the values that are kept by their text (`OnceForEachText`), and the name of those runs.
const WITHOUT_WHAT_IS_KEPT: &str = "boxes";
const EACH_TIME: &str = "each-time";

/// The topic with pages that a program has made, and how many of them a landing runs; the cycle runs them all.
const MADE: &str = "blocks/";
const OF_A_LANDING: usize = 60;

/// A file of a page: where it is beside the page, its type, and what is in it.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct File(String, String, String);

impl File {
    /// A page alone.
    pub fn html(text: String) -> File {
        File("index.html".into(), "text/html; charset=utf-8".into(), text)
    }
}

/// A page by its name. Its first file is the page itself.
#[derive(Debug, PartialEq)]
pub struct Page {
    pub name: String,
    pub files: Vec<File>,
}

/// The type that a server gives a file of this name.
fn type_of(path: &str) -> Result<&'static str> {
    Ok(match path.rsplit_once('.').map(|(_, ending)| ending) {
        Some("html") => "text/html; charset=utf-8",
        Some("js" | "mjs") => "text/javascript; charset=utf-8",
        Some("css") => "text/css; charset=utf-8",
        Some("json") => "application/json",
        Some("txt") => "text/plain; charset=utf-8",
        _ => bail!("no type is known for `{path}`: say one behind it, `-- {path} as <type>`"),
    })
}

/// The pages of a file. `== <name>` begins one, and its text follows. `-- <path>` begins a file beside it, `-- <path> as <type>` one with another type than its name says. Lines before the first page are about all of them.
fn read(text: &str) -> Result<Vec<Page>> {
    let mut all: Vec<Page> = Vec::new();
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("== ") {
            ensure!(all.iter().all(|page| page.name != name), "two pages are called `{name}`");
            let first = File("index.html".into(), type_of("index.html")?.into(), String::new());
            all.push(Page { name: name.into(), files: vec![first] });
            continue;
        }
        let Some(page) = all.last_mut() else { continue };
        if let Some(said) = line.strip_prefix("-- ") {
            let (path, kind) = match said.split_once(" as ") {
                Some((path, kind)) => (path, kind),
                None => (said, type_of(said)?),
            };
            page.files.push(File(path.into(), kind.into(), String::new()));
            continue;
        }
        let File(_, _, body) = page.files.last_mut().context("a page has a file")?;
        body.push_str(line);
        body.push('\n');
    }
    // The end of the last line is none of a file's text, so that a page can end without one.
    for File(_, _, body) in all.iter_mut().flat_map(|page| &mut page.files) {
        body.pop();
    }
    ensure!(!all.is_empty(), "it has no page");
    Ok(all)
}

/// What a page shows, as a browser says it and our program.
#[derive(Debug, Deserialize)]
pub struct Shown {
    pub printed: Vec<String>,
    /// The classes of the errors that nobody caught, or what is no error as text.
    errors: Vec<String>,
    tree: String,
}

impl Shown {
    /// All of it on one line: a file of answers has one for each.
    fn line(&self) -> String {
        let one = |text: &str| text.replace('\n', "↵");
        let mut parts: Vec<String> = self.printed.iter().map(|line| format!("{} ⏎", one(line))).collect();
        parts.extend(self.errors.iter().map(|error| format!("{} uncaught ⏎", one(error))));
        parts.push(one(&self.tree));
        parts.join(" ")
    }
}

/// The files of pages, in their order, each with its name.
fn files(folder: &Path) -> Result<Vec<(String, PathBuf)>> {
    let mut all = Vec::new();
    for entry in std::fs::read_dir(folder).with_context(|| format!("reading {}", folder.display()))? {
        let path = entry?.path();
        if path.extension().is_some_and(|ending| ending == "txt") {
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
            all.push((name.to_string(), path.clone()));
        }
    }
    ensure!(!all.is_empty(), "there is no page in {}", folder.display());
    all.sort();
    Ok(all)
}

fn pages_of(path: &Path) -> Result<Vec<Page>> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    read(&text).with_context(|| format!("in {}", path.display()))
}

pub struct Pages;

impl Suite for Pages {
    fn name(&self) -> &str {
        "pages"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = Vec::new();
        for (topic, path) in files(&inputs.own().join(PAGES))? {
            let answers = inputs.own().join(ANSWERS).join(format!("{topic}.txt"));
            let text = std::fs::read_to_string(&answers).with_context(|| {
                format!("no browser was asked for {topic}: reading {}", answers.display())
            })?;
            let answers: Script =
                answers::read(&text).with_context(|| format!("in {}", answers.display()))?;
            let pages = pages_of(&path)?;
            ensure!(pages.len() == answers.len(), "the browsers were asked for other pages of {topic}");
            for (i, (page, (name, shown))) in pages.into_iter().zip(answers).enumerate() {
                ensure!(
                    page.name == name,
                    "{topic}/{} is `{}`, and the browsers have `{name}`",
                    i + 1,
                    page.name
                );
                let expected = json!({ "name": name, "shown": shown });
                if topic == WITHOUT_WHAT_IS_KEPT {
                    all.push(Case {
                        id: format!("{EACH_TIME}/{}", i + 1),
                        request: json!({ "files": page.files, "keeps": false }),
                        expected: expected.clone(),
                    });
                }
                all.push(Case {
                    id: format!("{topic}/{}", i + 1),
                    request: json!({ "files": page.files }),
                    expected,
                });
            }
        }
        Ok(all)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judged(&case.expected, answer, Shown::line)
    }

    /// spec 022 FR5: what is worked out once for each text changes no answer. The cycle sees to that, and to most of the pages that a program has made (FR8), for each page takes seconds.
    fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
        let is_made = |id: &str| {
            id.strip_prefix(MADE).and_then(|n| n.parse::<usize>().ok()).is_some_and(|n| n > OF_A_LANDING)
        };
        cases.into_iter().filter(|case| !case.id.starts_with(EACH_TIME) && !is_made(&case.id)).collect()
    }
}

/// What is said of an answer, beside what three browsers show. `line` is what counts of it.
pub fn judged(expected: &Value, answer: &Value, line: impl Fn(&Shown) -> String) -> Verdict {
    let name = expected["name"].as_str().unwrap_or_default();
    let said = |status, why: String| Verdict { status, why: excerpt(&format!("“{name}” {why}")) };
    let Ok(ours) = Shown::deserialize(answer) else {
        let why = answer["stopped"].as_str().unwrap_or("no answer that can be read");
        return said(Status::Crash, format!("stops: {why}"));
    };
    let ours = line(&ours);
    let shown: Vec<&str> =
        expected["shown"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
    if shown.contains(&&*ours) {
        return Verdict::pass();
    }
    let differences = BROWSERS.iter().zip(&shown).filter_map(|(browser, theirs)| {
        let (at, own, other) = first_difference(&ours, theirs)?;
        Some(format!("{own} and not {other} at {at} ({browser})"))
    });
    said(Status::Fail, format!("shows {}", differences.collect::<Vec<_>>().join(", ")))
}

/// How a browser opens a page: in a frame of 800 to 600 pixels with its address, whose window has `print` before the page comes and keeps it (HTML §7.5.1, the window of an initial `about:blank`). The page is there when nothing has happened in it for
/// a while after its `load` event.
const OPENED: &str = r#"
async function answer() {
  const frame = document.createElement("iframe");
  frame.src = "/index.html";
  frame.style.cssText = "position: absolute; left: 0; top: 0; width: 800px; height: 600px; border: 0";
  document.body.append(frame);
  const own = frame.contentWindow, printed = [], errors = [];
  let last = performance.now();
  own.print = (...all) => { last = performance.now(); printed.push(all.map((one) => `${one}`).join(" ")); };
  const note = (event, thrown) => setTimeout(() => {
    last = performance.now();
    if (!event.defaultPrevented) errors.push(Object(thrown) === thrown && thrown.constructor ? thrown.constructor.name : String(thrown));
  });
  own.addEventListener("error", (event) => note(event, event.error));
  own.addEventListener("unhandledrejection", (event) => note(event, event.reason));
  await new Promise((done) => { frame.addEventListener("load", done); setTimeout(done, 3000); });
  if (frame.contentWindow !== own) throw new Error("the window of the frame is another one");
  do await new Promise((done) => setTimeout(done, 50)); while (performance.now() - last < 150);
  const shown = (node) => node.nodeType === 1 ? node.outerHTML : node.nodeType === 10 ? `<!DOCTYPE ${node.name}>` : `<!--${node.data}-->`;
  const tree = [...frame.contentDocument.childNodes].map(shown).join("");
  frame.remove();
  return { printed, errors, tree };
}
"#;

/// The files that a browser finds beside the page that it is asked for.
type There = Arc<Mutex<BTreeMap<String, (String, String)>>>;

/// Ask three browsers for every page, and write the files of answers anew. Each is given as `chromium=<the directory of the input>`. With `only=<topic>` the others keep their answers.
pub fn ask(folder: &Path, directories: &[&str]) -> Result<()> {
    let only: Vec<&str> = directories.iter().filter_map(|one| one.strip_prefix("only=")).collect();
    let topics: Vec<(String, Vec<Page>)> = files(&folder.join(PAGES))?
        .into_iter()
        .filter(|(topic, _)| only.is_empty() || only.contains(&topic.as_str()))
        .map(|(topic, path)| Ok((topic, pages_of(&path)?)))
        .collect::<Result<_>>()?;
    let asked = asked(&topics, directories, Shown::line)?;
    for ((topic, _), script) in topics.iter().zip(&asked) {
        write(&folder.join(ANSWERS).join(format!("{topic}.txt")), script)?;
    }
    Ok(())
}

/// The file of answers to some pages.
pub fn write(path: &Path, script: &Script) -> Result<()> {
    let text = answers::print(script);
    ensure!(answers::read(&text)? == *script, "{} would not say what the browsers show", path.display());
    std::fs::write(path, text).with_context(|| format!("writing {}", path.display()))
}

/// How many browsers of one kind open pages beside each other.
const BESIDE: usize = 12;

/// What three browsers show for the pages of each topic. `line` is what is kept of it.
pub fn asked(
    topics: &[(String, Vec<Page>)],
    directories: &[&str],
    line: impl Fn(&Shown) -> String + Sync,
) -> Result<Vec<Script>> {
    let all: Vec<(&str, &Page)> =
        topics.iter().flat_map(|(topic, pages)| pages.iter().map(move |page| (&**topic, page))).collect();
    let mut shown: Vec<[String; BROWSERS.len()]> = vec![Default::default(); all.len()];
    for (at, name) in BROWSERS.iter().enumerate() {
        let directory = directories.iter().find_map(|one| one.strip_prefix(&format!("{name}=")));
        let directory = directory.with_context(|| format!("where is {name}? `{name}=<directory>`"))?;
        // Each has every twelfth page, so that the slow ones of a topic are not all with one of them.
        let some = |first: usize| -> Result<Vec<(usize, String)>> {
            let there = There::default();
            let mut browser = browser_of(name, Path::new(directory), &there)?;
            let own = all.iter().enumerate().skip(first).step_by(BESIDE);
            let show = |(i, (topic, page)): (usize, &(&str, &Page))| {
                let files = page
                    .files
                    .iter()
                    .map(|File(path, kind, body)| (path.clone(), (kind.clone(), body.clone())));
                *there.lock().unwrap_or_else(PoisonError::into_inner) = files.collect();
                let said: Outcome<Shown> = browser.ask(&json!({}))?;
                let Outcome::Answer(said) = said else {
                    bail!("{name} on “{}” of {topic}: {said:?}", page.name)
                };
                Ok((i, line(&said)))
            };
            own.map(show).collect()
        };
        let parts: Vec<Result<Vec<(usize, String)>>> = std::thread::scope(|scope| {
            let going: Vec<_> =
                (0..BESIDE.min(all.len())).map(|first| scope.spawn(move || some(first))).collect();
            going.into_iter().map(|one| one.join().expect("no thread panicked")).collect()
        });
        for part in parts {
            for (i, said) in part? {
                shown[i][at] = said;
            }
        }
        println!("{name}: {} pages", all.len());
    }
    let mut shown = shown.into_iter();
    let with_what_they_show = |(_, pages): &(String, Vec<Page>)| {
        pages.iter().map(|page| (page.name.clone(), shown.next())).collect()
    };
    Ok(topics.iter().map(with_what_they_show).collect())
}

/// A browser that opens a page by its address, whose files are `there` then.
fn browser_of(name: &str, directory: &Path, there: &There) -> Result<Browser> {
    let there = Arc::clone(there);
    let site = Site::new(OPENED).with(move |request: &Request| {
        let files = there.lock().unwrap_or_else(PoisonError::into_inner);
        match files.get(request.path.trim_start_matches('/')) {
            Some((kind, body)) => Response::new(kind, body.as_bytes()),
            None => Response::status(404),
        }
    });
    let limits = Limits { steps: 0, time: Duration::from_secs(30), memory: 8_192 };
    Ok(Browser::new(Kind::named(name)?, directory, site, limits))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 020 FR24: a file of pages is read as it is written: a page by its name, the files beside it with their types, and nothing else of them is changed.
    #[test]
    fn pages_are_read_with_their_files() {
        let text = "About all.\n== one\n<p>a\n\n-- a.js\nprint(1)\n-- b as text/plain\n\n== two\n<b>\n";
        let pages = read(text).unwrap();
        let file = |path: &str, kind: &str, body: &str| File(path.into(), kind.into(), body.into());
        assert_eq!(
            pages[0].files,
            [
                file("index.html", "text/html; charset=utf-8", "<p>a\n"),
                file("a.js", "text/javascript; charset=utf-8", "print(1)"),
                file("b", "text/plain", ""),
            ]
        );
        assert_eq!((&*pages[1].name, pages.len(), pages[1].files.len()), ("two", 2, 1));
        for wrong in ["", "== one\n== one\n", "== one\n-- a.b\n"] {
            assert!(read(wrong).is_err(), "{wrong:?}");
        }
    }

    /// spec 020 FR24, spec 004 FR4: it is enough to show what one browser does, the order of what is printed counts, and a page that stops is no pass.
    #[test]
    fn a_page_is_held_to_the_browsers() {
        let page =
            |printed: &[&str]| json!({ "printed": printed, "errors": ["Error"], "tree": "<html>\n</html>" });
        let expected = json!({ "name": "one", "shown": ["a ⏎ b ⏎ Error uncaught ⏎ <html>↵</html>", "b ⏎ <p>", "b ⏎ <p>"] });
        let status = |answer: &Value| judged(&expected, answer, Shown::line).status;
        assert_eq!(status(&page(&["a", "b"])), Status::Pass);
        assert_eq!(status(&page(&["b", "a"])), Status::Fail);
        assert_eq!(status(&json!({ "stopped": "stuck" })), Status::Crash);
        assert_eq!(status(&json!({})), Status::Crash);
    }
}
