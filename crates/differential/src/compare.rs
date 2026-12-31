//! One program on both sides, and what their answers say about each other (spec 004 FR6, FR7).

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};
use conformance::{Answer, Completion, Limits, Outcome, Program, Request, Worker};

/// What came of a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Found {
    /// Both did the same.
    Same,
    /// Both say that it is no program.
    Refused,
    /// The semantics does not have something it needs. Up to there, both did the same.
    Unsupported(String),
    /// One of them did not end in time.
    TooLong,
    Different(Difference),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Difference {
    /// The engine that does something else than the semantics with its profile.
    pub engine: String,
    /// What differs.
    pub what: &'static str,
    /// The first line of the output that differs, counted from one, if that is what differs.
    pub line: Option<usize>,
    pub ours: String,
    pub theirs: String,
    /// What the other engines do there, each by its name.
    pub others: Vec<(String, String)>,
    /// Those of the others that do something else than the semantics with their own profile, too, and what that does. Only a text that is parsed is asked of all.
    pub differ_too: Vec<(String, String)>,
}

impl Difference {
    /// Whether another one is of the same kind, while a program is made smaller: the engine and the semantics with its profile still say the same about a
    /// text that is only parsed, whatever the other engines say. What a program prints may change.
    pub fn is_like(&self, other: &Difference) -> bool {
        self.what == other.what
            && (self.what != IS_A_PROGRAM
                || (&self.engine, &self.ours, &self.theirs) == (&other.engine, &other.ours, &other.theirs))
    }

    /// The same text for each engine that does something else than the semantics with its profile: each has a reason of its own, and one of them can be
    /// known while the other is new.
    pub fn each(&self) -> Vec<Difference> {
        let of = |(name, ours): &(String, String)| {
            let (own, others): (Vec<_>, Vec<_>) = std::iter::once((self.engine.clone(), self.theirs.clone()))
                .chain(self.others.iter().cloned())
                .partition(|(engine, _)| engine == name);
            let too = std::iter::once((self.engine.clone(), self.ours.clone()))
                .chain(self.differ_too.iter().cloned());
            let theirs = own.into_iter().next().map(|(_, said)| said).unwrap_or_default();
            let differ_too = too.filter(|(engine, _)| engine != name).collect();
            Difference {
                engine: name.clone(),
                ours: ours.clone(),
                theirs,
                others,
                differ_too,
                ..self.clone()
            }
        };
        std::iter::once(self.clone()).chain(self.differ_too.iter().map(of)).collect()
    }

    /// What each engine says about a text that is only parsed.
    pub fn answers(&self) -> impl Iterator<Item = (&str, &str)> {
        let others = self.others.iter().map(|(name, said)| (name.as_str(), said.as_str()));
        std::iter::once((self.engine.as_str(), self.theirs.as_str())).chain(others)
    }

    /// Who is alone with what it does.
    pub fn verdict(&self) -> String {
        let all = |said: &String| self.others.iter().all(|(_, other)| other == said);
        match self.others.is_empty() {
            true => "no other engine was asked".to_string(),
            false if all(&self.theirs) => "all engines agree against the semantics".to_string(),
            false if all(&self.ours) => format!("{} is alone", self.engine),
            false => "the engines do not agree".to_string(),
        }
    }
}

/// An engine, and the profile that has to do as it does (spec 002 FR1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Engine {
    pub name: &'static str,
    pub profile: &'static str,
}

/// How a program is run: in which mode, or whether it is only parsed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Way {
    /// `strict`, `non-strict` or `module`.
    pub mode: &'static str,
    pub parse: bool,
}

/// A line of a program after which another script begins. It runs when the jobs of the one before it are done, and the callbacks
/// that garbage collection left (§9.9.4.1).
pub const LATER: &str = "// later";

/// Whether a line is that, also with blanks at its end.
pub fn begins_a_script(line: &str) -> bool {
    line.trim_end() == LATER
}

/// Write the scripts of a program: the one that ends it at `file`, and those before it beside that. The paths of all of them.
pub fn write_scripts(program: &str, file: &Path) -> Result<(Vec<String>, String)> {
    let mut scripts = vec![String::new()];
    for line in program.split_inclusive('\n') {
        match begins_a_script(line) {
            true => scripts.push(String::new()),
            false => scripts.last_mut().context("there is one")?.push_str(line),
        }
    }
    let last = scripts.pop().context("there is one")?;
    let write = |path: &Path, text: &str| -> Result<String> {
        std::fs::write(path, text).with_context(|| format!("writing {}", path.display()))?;
        Ok(path.to_str().context("a path is not UTF-8")?.to_string())
    };
    let before =
        scripts.iter().enumerate().map(|(i, text)| write(&file.with_extension(format!("{i}.js")), text));
    Ok((before.collect::<Result<_>>()?, write(file, &last)?))
}

/// The semantics' runner, and Unicode's locale data for the profile of each engine: an engine answers by those that it brings.
#[derive(Clone, Debug)]
pub struct Ours {
    pub runner: Program,
    /// By the profile. One that no engine has, such as test262's, has the first.
    pub locales: Vec<(&'static str, String)>,
}

impl Ours {
    /// The runner with a profile (FR7).
    pub fn with_profile(&self, profile: &str) -> Program {
        let own = self.locales.iter().find(|(name, _)| *name == profile).or(self.locales.first());
        let mut runner = self.runner.clone();
        if let Some((_, locales)) = own {
            runner.args.extend(["--locales".to_string(), locales.clone()]);
        }
        runner.args.extend(["--profile", profile, "--batch"].map(str::to_string));
        runner
    }
}

/// The runners of spec 004 FR18 for one engine: one around it, and the semantics' with its profile.
struct Side {
    engine: Engine,
    program: Program,
    theirs: Worker,
    ours: Worker,
}

/// The engines. The first is the one that new programs are compared with; the others are asked where that one
/// differs.
pub struct Sides {
    engines: Vec<Side>,
    limits: Limits,
    prelude: String,
    /// Where the program is written for them.
    file: PathBuf,
}

impl Sides {
    pub fn new(
        ours: &Ours,
        engines: &[(Engine, Program)],
        limits: Limits,
        prelude: String,
        file: PathBuf,
    ) -> Sides {
        let engines = engines.iter().map(|(engine, program)| {
            let worker = |program| Worker::new(program, limits);
            Side {
                engine: *engine,
                program: program.clone(),
                theirs: worker(program.clone()),
                ours: worker(ours.with_profile(engine.profile)),
            }
        });
        Sides { engines: engines.collect(), limits, prelude, file }
    }

    fn request(&self, program: &str, way: Way) -> Result<Request> {
        let (before, test) = write_scripts(program, &self.file)?;
        Ok(Request {
            test,
            mode: way.mode,
            preludes: [self.prelude.clone()].into_iter().chain(before).collect(),
            steps: self.limits.steps,
            can_block: None,
            parse: way.parse,
        })
    }

    /// Compare the semantics with the first engine. One process of the engine runs many programs, and V8 remembers for all of them that
    /// some program has changed the constructor of a RegExp, or `RegExp[Symbol.species]`: it takes another way through `split`
    /// from then on. So a difference counts only when the program shows it in a process of its own.
    pub fn compare(&mut self, program: &str, way: Way) -> Result<Found> {
        let request = self.request(program, way)?;
        if way.parse {
            return self.parse(&request);
        }
        match self.run(&request)? {
            Found::Different(_) => {
                let side = &mut self.engines[0];
                side.theirs = Worker::new(side.program.clone(), self.limits);
                self.run(&request)
            }
            found => Ok(found),
        }
    }

    fn run(&mut self, request: &Request) -> Result<Found> {
        // The engine is faster, and says first whether it is a program at all.
        let side = &mut self.engines[0];
        let theirs = match side.theirs.ask::<Answer>(request)? {
            Outcome::Answer(answer) if answer.completion != Completion::OutOfSteps => answer,
            Outcome::Answer(_) | Outcome::OutOfTime | Outcome::OutOfMemory(_) => return Ok(Found::TooLong),
            Outcome::Broken(why) if is_out_of_memory(&why) => return Ok(Found::TooLong),
            Outcome::Broken(why) => return Ok(broken(side.engine.name, &side.ours.ask(request)?, why)),
        };
        Ok(judge(side.engine.name, &side.ours.ask(request)?, &theirs))
    }

    /// Whether each engine and the semantics with its profile agree that it is a program, or that it is none.
    fn parse(&mut self, request: &Request) -> Result<Found> {
        let mut said = Vec::new();
        for side in &mut self.engines {
            let ours: Answer = match side.ours.ask(request)? {
                Outcome::Answer(answer) => answer,
                Outcome::OutOfTime | Outcome::OutOfMemory(_) => return Ok(Found::TooLong),
                Outcome::Broken(why) => anyhow::bail!("the semantics' runner ended: {why}"),
            };
            let ours = match ours.completion {
                Completion::Unsupported => {
                    return Ok(Found::Unsupported(ours.error.map_or(String::new(), |error| error.message)));
                }
                Completion::OutOfSteps | Completion::Limit => return Ok(Found::TooLong),
                _ => takes(&ours),
            };
            let theirs = match side.theirs.ask(request)? {
                Outcome::Answer(answer) => takes(&answer),
                other => anyhow::bail!("{} gives no answer: {other:?}", side.engine.name),
            };
            said.push((side.engine.name.to_string(), ours, theirs));
        }
        let Some(at) = said.iter().position(|(_, ours, theirs)| ours != theirs) else {
            let is_refused = said.iter().all(|(_, ours, _)| ours == REFUSES);
            return Ok(if is_refused { Found::Refused } else { Found::Same });
        };
        let (engine, ours, theirs) = said.remove(at);
        let differ_too = said
            .iter()
            .filter(|(_, ours, theirs)| ours != theirs)
            .map(|(name, ours, _)| (name.clone(), ours.clone()))
            .collect();
        let others = said.into_iter().map(|(name, _, theirs)| (name, theirs)).collect();
        Ok(Found::Different(Difference {
            engine,
            what: IS_A_PROGRAM,
            line: None,
            ours,
            theirs,
            others,
            differ_too,
        }))
    }

    /// Ask the other engines what they do where a program differs.
    pub fn ask_others(&mut self, program: &str, way: Way, difference: &mut Difference) -> Result<()> {
        // Where a program is only parsed, all have been asked.
        if way.parse {
            return Ok(());
        }
        let request = self.request(program, way)?;
        for side in self.engines.iter_mut().skip(1) {
            let said = match side.theirs.ask(&request)? {
                Outcome::Answer(answer) => at(&answer, difference.line),
                other => format!("{other:?}"),
            };
            difference.others.push((side.engine.name.to_string(), said));
        }
        Ok(())
    }
}

/// Whether an engine ended because its own memory for objects is full, as V8 says it: with more of it, it might have gone on.
fn is_out_of_memory(why: &str) -> bool {
    why.contains("heap out of memory")
}

/// What it means that an engine ended by itself, or wrote no answer: it is alone with that, whatever the semantics says. Of a program that takes too long here nobody can say what
/// is right: it may have no end.
fn broken(engine: &str, ours: &Outcome, why: String) -> Found {
    let ours = match ours {
        Outcome::Answer(answer) if answer.completion == Completion::OutOfSteps => return Found::TooLong,
        Outcome::Answer(answer) => ended(answer),
        Outcome::OutOfTime | Outcome::OutOfMemory(_) => return Found::TooLong,
        Outcome::Broken(why) => why.clone(),
    };
    let (engine, what) = (engine.to_string(), "the engine breaks");
    Found::Different(Difference {
        engine,
        what,
        line: None,
        ours,
        theirs: why,
        others: Vec::new(),
        differ_too: Vec::new(),
    })
}

/// What differs when a text is only parsed.
const IS_A_PROGRAM: &str = "whether it is a program";
pub const TAKES: &str = "takes it";
pub const REFUSES: &str = "refuses it";

/// Whether an answer takes the text for a program, or what kind of error it is (§16: a SyntaxError each time). An answer
/// that ends in another way says how: it is none to that.
fn takes(answer: &Answer) -> String {
    match (answer.completion, &answer.error) {
        (Completion::Normal, _) => TAKES.to_string(),
        (Completion::ParseError | Completion::EarlyError, Some(error)) if error.name != "SyntaxError" => {
            format!("{REFUSES} with a {}", error.name)
        }
        (Completion::ParseError | Completion::EarlyError, _) => REFUSES.to_string(),
        _ => {
            let why = answer.error.as_ref().map_or(String::new(), |error| format!(": {}", error.message));
            format!("stops with {}{why}", ended(answer))
        }
    }
}

/// The errors of the standard. The name of any other thing that is thrown is the program's own affair.
const ERRORS: [&str; 8] = [
    "Error",
    "TypeError",
    "RangeError",
    "ReferenceError",
    "SyntaxError",
    "EvalError",
    "URIError",
    "AggregateError",
];

/// What an answer has in a line of its output, or how it ended when it has no such line.
fn at(answer: &Answer, line: Option<usize>) -> String {
    let printed = line.and_then(|line| answer.printed.get(line - 1));
    printed.map_or_else(|| ended(answer), |text| format!("prints {text}"))
}

/// How an answer ended, as far as the two can agree on it: not with which message (FR7).
pub fn ended(answer: &Answer) -> String {
    match (answer.completion, &answer.error) {
        (Completion::Throw, Some(error)) if ERRORS.contains(&error.name.as_str()) => {
            format!("throws {}", error.name)
        }
        (Completion::Throw, _) => "throws something else".to_string(),
        (completion, _) => format!("{completion:?}").to_lowercase(),
    }
}

pub fn judge(engine: &str, ours: &Outcome, theirs: &Answer) -> Found {
    let different_at = |what, line, ours: String, theirs: String| {
        Found::Different(Difference {
            engine: engine.to_string(),
            what,
            line,
            ours,
            theirs,
            others: Vec::new(),
            differ_too: Vec::new(),
        })
    };
    let different = |what, ours: String, theirs: String| different_at(what, None, ours, theirs);
    let ours = match ours {
        Outcome::Answer(answer) => answer,
        Outcome::OutOfTime | Outcome::OutOfMemory(_) => return Found::TooLong,
        Outcome::Broken(why) => return different("the runner breaks", why.clone(), ended(theirs)),
    };
    let why = ours.error.as_ref().map_or(String::new(), |error| format!("{}: {}", error.name, error.message));
    let is_refused =
        |answer: &Answer| matches!(answer.completion, Completion::ParseError | Completion::EarlyError);
    match (is_refused(ours), is_refused(theirs)) {
        (true, true) => return Found::Refused,
        (true, false) => return different("only the semantics refuses it", why, ended(theirs)),
        (false, true) if ours.completion != Completion::Unsupported => {
            let said = theirs.error.as_ref().map_or(String::new(), |error| error.message.clone());
            return different("only the engine refuses it", ended(ours), said);
        }
        _ => {}
    }
    let is_stuck = ours.error.as_ref().is_some_and(|error| error.name == "stuck");
    // One that did not get to its end has said the beginning of what it had to say.
    let is_cut_short =
        matches!(ours.completion, Completion::Unsupported | Completion::OutOfSteps | Completion::Limit);
    match ours.completion {
        Completion::AssertFailed => {
            return different("an assertion of the standard fails", why, ended(theirs));
        }
        Completion::Unsupported if is_stuck => {
            return different("the semantics is stuck", why, ended(theirs));
        }
        _ => {}
    }
    let lines = ours.printed.len().max(if is_cut_short { 0 } else { theirs.printed.len() });
    for i in 0..lines {
        if ours.printed.get(i) != theirs.printed.get(i) {
            let line = Some(i + 1);
            return different_at("they print other things", line, at(ours, line), at(theirs, line));
        }
    }
    match ours.completion {
        Completion::Unsupported => {
            Found::Unsupported(ours.error.as_ref().map_or(why, |error| error.message.clone()))
        }
        Completion::Limit => Found::Unsupported(why),
        Completion::OutOfSteps => Found::TooLong,
        _ if ended(ours) != ended(theirs) => different("they end in other ways", ended(ours), ended(theirs)),
        _ => Found::Same,
    }
}

#[cfg(test)]
mod tests {
    use conformance::Thrown;

    use super::*;

    fn answer(completion: Completion, error: Option<(&str, &str)>, printed: &[&str]) -> Answer {
        let error = error.map(|(name, message)| Thrown { name: name.into(), message: message.into() });
        let printed = printed.iter().map(|line| line.to_string()).collect();
        Answer { completion, in_: None, error, printed, async_: None, steps: 1, recomputed: 0 }
    }

    /// spec 004 FR6, spec 013 FR5: a program can be several scripts, of which each runs when the one before it is done.
    #[test]
    fn scripts_of_a_program_are_taken_apart() {
        let directory = std::env::temp_dir().join(format!("lean-web-scripts-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let file = directory.join("a.js");
        let scripts = |program: &str| {
            let (before, last) = write_scripts(program, &file).unwrap();
            assert_eq!(Path::new(&last), file);
            let read = |path: &String| std::fs::read_to_string(path).unwrap();
            before.iter().chain([&last]).map(read).collect::<Vec<_>>()
        };
        assert_eq!(scripts("a;\nb;"), ["a;\nb;"]);
        assert_eq!(
            scripts("a;\n// later \nb;\n  // later\n// later\nc;\n"),
            ["a;\n", "b;\n  // later\n", "c;\n"]
        );
        std::fs::remove_dir_all(&directory).unwrap();
    }

    /// spec 004 FR7, spec 012 FR8: an engine is compared with its own profile, which has the locale data that the engine brings.
    #[test]
    fn differential_uses_profile() {
        let runner = Program { path: "lean-web-run".into(), args: vec!["--host".into(), "test262".into()] };
        let locales = [("v8", "a"), ("spidermonkey", "b")].map(|(profile, file)| (profile, file.to_string()));
        let ours = Ours { runner, locales: locales.to_vec() };
        for (profile, file) in [("spidermonkey", "b"), ("v8", "a"), ("test262", "a")] {
            let args = ["--host", "test262", "--locales", file, "--profile", profile, "--batch"];
            assert_eq!(ours.with_profile(profile).args, args);
        }
    }

    /// spec 015 FR7, spec 004 FR6: a text of which one engine alone says something else than the semantics with its profile is a difference, whichever engine it is, and one of which all say the same is none.
    /// Each side is a program that answers whatever it is asked with one line.
    #[test]
    fn a_wrong_answer_about_a_text_is_found() {
        let takes_it = r#"{"completion":"normal","printed":[],"steps":1,"recomputed":0}"#;
        let refuses_it = r#"{"completion":"early-error","error":{"name":"SyntaxError","message":""},"printed":[],"steps":1,"recomputed":0}"#;
        let limits = Limits { steps: 1, time: std::time::Duration::from_secs(20), memory: 512 };
        let says = |answer: &str| Program {
            path: "sh".into(),
            args: vec!["-c".into(), format!("while read -r _; do echo '{answer}'; done")],
        };
        let compare = |answers: [(&str, &str); 3]| {
            let names =
                [("V8", "v8"), ("SpiderMonkey", "spidermonkey"), ("JavaScriptCore", "javascriptcore")];
            let side =
                |((name, profile), (ours, theirs)): ((&'static str, &'static str), (&str, &str))| Side {
                    engine: Engine { name, profile },
                    program: says(theirs),
                    theirs: Worker::new(says(theirs), limits),
                    ours: Worker::new(says(ours), limits),
                };
            let engines = names.into_iter().zip(answers).map(side).collect();
            let file = std::env::temp_dir().join(format!("differential-text-{}.js", std::process::id()));
            let mut sides = Sides { engines, limits, prelude: String::new(), file };
            sides.compare("a", Way { mode: "strict", parse: true }).unwrap()
        };
        let (yes, no) = ((takes_it, takes_it), (refuses_it, refuses_it));
        assert_eq!(compare([yes, yes, yes]), Found::Same);
        assert_eq!(compare([no, no, no]), Found::Refused);
        assert_eq!(compare([yes, no, yes]), Found::Same, "each does as its engine");
        for (at, name) in ["V8", "SpiderMonkey", "JavaScriptCore"].into_iter().enumerate() {
            for wrong in [(takes_it, refuses_it), (refuses_it, takes_it)] {
                let mut answers = [yes, yes, yes];
                answers[at] = wrong;
                let Found::Different(found) = compare(answers) else {
                    panic!("{name} with {wrong:?} is no difference")
                };
                assert_eq!((found.engine.as_str(), found.ours == found.theirs), (name, false));
            }
        }
    }

    /// spec 015 FR7: only what ends normally is taken for a program, and what is refused is a SyntaxError. A run that stops
    /// says so: it agrees with nobody.
    #[test]
    fn only_programs_are_taken() {
        let says = |completion, error| takes(&answer(completion, error, &[]));
        assert_eq!(says(Completion::Normal, None), TAKES);
        assert_eq!(says(Completion::ParseError, Some(("SyntaxError", "x"))), REFUSES);
        assert_eq!(says(Completion::EarlyError, Some(("SyntaxError", ""))), REFUSES);
        assert_eq!(
            says(Completion::ParseError, Some(("ReferenceError", "x"))),
            "refuses it with a ReferenceError"
        );
        assert_eq!(
            says(Completion::AssertFailed, Some(("Assert", "Foo, step 1"))),
            "stops with assertfailed: Foo, step 1"
        );
        assert_eq!(says(Completion::Limit, Some(("limit", "depth"))), "stops with limit: depth");
    }

    /// spec 004 FR6: a program on which an engine ends by itself is a difference, and the comparison goes on; one that fills its memory for
    /// objects took too much, as one that takes too long.
    #[test]
    fn an_engine_that_breaks_is_a_finding() {
        let ours = Outcome::Answer(answer(Completion::Normal, None, &["1"]));
        let ends = |why: &str| (is_out_of_memory(why), broken("V8", &ours, why.to_string()));
        let (is_full, found) = ends("the runner ended (signal: 11 (SIGSEGV)): x");
        let Found::Different(difference) = found else { panic!("{found:?}") };
        assert_eq!(
            (is_full, difference.what, difference.ours.as_str()),
            (false, "the engine breaks", "normal")
        );
        assert!(
            ends("the runner ended (signal: 6 (SIGABRT)): FATAL ERROR: x - JavaScript heap out of memory").0
        );
        let endless = Outcome::Answer(answer(Completion::OutOfSteps, None, &[]));
        for ours in [Outcome::OutOfTime, endless] {
            assert_eq!(broken("V8", &ours, String::new()), Found::TooLong);
        }
    }

    /// spec 004 FR6: a difference that comes from the programs before it is none, and one that the program shows alone stays.
    #[test]
    fn a_program_differs_alone() {
        // A runner that prints `said`, in which `N` is the how manieth question this is for the process.
        let runner = |said: &str| {
            let answer = format!(
                r#"{{"completion":"normal","in":null,"error":null,"printed":["{said}"],"async":null,"steps":1,"recomputed":0}}"#
            );
            let script = format!(
                "n=0; while read -r line; do n=$((n+1)); printf '%s\\n' '{answer}' | sed \"s/N/$n/\"; done"
            );
            Program { path: "sh".into(), args: vec!["-c".into(), script] }
        };
        let engine = Engine { name: "V8", profile: "v8" };
        let limits = Limits { steps: 1, time: std::time::Duration::from_secs(20), memory: 4096 };
        let file = std::env::temp_dir().join(format!("lean-web-alone-{}.js", std::process::id()));
        let sides = |ours: &str| {
            let ours = Ours { runner: runner(ours), locales: Vec::new() };
            Sides::new(&ours, &[(engine, runner("N"))], limits, "prelude.js".into(), file.clone())
        };
        let way = Way { mode: "strict", parse: false };
        let mut same = sides("1");
        for _ in 0..3 {
            assert!(matches!(same.compare("1;", way).unwrap(), Found::Same));
        }
        assert!(matches!(sides("5").compare("1;", way).unwrap(), Found::Different(_)));
        std::fs::remove_file(&file).unwrap();
    }

    /// spec 004 FR6, spec 015 FR7: a text that two engines take otherwise than the semantics with their own profiles is a difference of each, with what this one says and what the others say. While
    /// it is made smaller for one of them, what another says about it does not count.
    #[test]
    fn a_text_is_a_difference_of_each_engine() {
        let said = |name: &str, said: &str| (name.to_string(), said.to_string());
        let found = Difference {
            engine: "V8".into(),
            what: IS_A_PROGRAM,
            line: None,
            ours: TAKES.into(),
            theirs: REFUSES.into(),
            others: vec![said("SpiderMonkey", TAKES), said("JavaScriptCore", TAKES)],
            differ_too: vec![said("JavaScriptCore", REFUSES)],
        };
        let each = found.each();
        assert_eq!(each.len(), 2);
        assert_eq!(each[0].engine, "V8");
        assert_eq!(
            (each[1].engine.as_str(), each[1].ours.as_str(), each[1].theirs.as_str()),
            ("JavaScriptCore", REFUSES, TAKES)
        );
        assert_eq!(each[1].others, [said("V8", REFUSES), said("SpiderMonkey", TAKES)]);
        assert_eq!(each[1].differ_too, [said("V8", TAKES)]);
        let alone = Difference {
            others: vec![said("SpiderMonkey", TAKES), said("JavaScriptCore", REFUSES)],
            differ_too: vec![],
            ..found.clone()
        };
        assert!(alone.is_like(&found) && !each[1].is_like(&found));
        assert_eq!(alone.each().len(), 1);
    }

    /// spec 004 FR6: a difference says who is alone with it.
    #[test]
    fn engines_are_told_apart() {
        let verdict = |others: &[&str]| {
            let others = others.iter().map(|said| ("an engine".to_string(), said.to_string())).collect();
            let (ours, theirs) = ("1".to_string(), "2".to_string());
            Difference {
                engine: "V8".into(),
                what: "",
                line: None,
                ours,
                theirs,
                others,
                differ_too: Vec::new(),
            }
            .verdict()
        };
        assert_eq!(verdict(&["2", "2"]), "all engines agree against the semantics");
        assert_eq!(verdict(&["1", "1"]), "V8 is alone");
        assert_eq!(verdict(&["1", "2"]), "the engines do not agree");
        assert_eq!(verdict(&["3", "3"]), "the engines do not agree");
        assert_eq!(verdict(&[]), "no other engine was asked");
    }

    /// spec 004 FR6, FR7: the same lines and the same end are the same; another message is no difference, and
    /// another line, end or kind of error is one.
    #[test]
    fn answers_are_compared() {
        use Completion::*;
        let theirs = answer(Throw, Some(("TypeError", "x is not a function")), &["1", "2"]);
        let what = |ours: Answer, theirs: &Answer| match judge("V8", &Outcome::Answer(ours), theirs) {
            Found::Different(difference) => difference.what,
            Found::Same => "same",
            Found::Refused => "refused",
            Found::Unsupported(_) => "unsupported",
            Found::TooLong => "too long",
        };
        for (ours, found) in [
            (answer(Throw, Some(("TypeError", "")), &["1", "2"]), "same"),
            (answer(Throw, Some(("RangeError", "")), &["1", "2"]), "they end in other ways"),
            (answer(Throw, Some(("Mine", "")), &["1", "2"]), "they end in other ways"),
            (answer(Normal, None, &["1", "2"]), "they end in other ways"),
            (answer(Throw, Some(("TypeError", "")), &["1"]), "they print other things"),
            (answer(Throw, Some(("TypeError", "")), &["1", "3"]), "they print other things"),
            (answer(Throw, Some(("TypeError", "")), &["1", "2", "3"]), "they print other things"),
            (answer(EarlyError, Some(("SyntaxError", "")), &[]), "only the semantics refuses it"),
            (answer(AssertFailed, Some(("Assert", "")), &["1", "2"]), "an assertion of the standard fails"),
            (answer(Unsupported, Some(("stuck", "")), &["1"]), "the semantics is stuck"),
            // What it said before it stopped is compared.
            (answer(Unsupported, Some(("unsupported", "%Date%")), &["1"]), "unsupported"),
            (answer(Unsupported, Some(("unsupported", "%Date%")), &["2"]), "they print other things"),
            (
                answer(Unsupported, Some(("unsupported", "%Date%")), &["1", "2", "3"]),
                "they print other things",
            ),
            (answer(OutOfSteps, None, &["1"]), "too long"),
            (answer(OutOfSteps, None, &["3"]), "they print other things"),
        ] {
            assert_eq!(what(ours.clone(), &theirs), found, "{ours:?}");
        }
        let refused = answer(ParseError, Some(("SyntaxError", "")), &[]);
        assert_eq!(what(answer(EarlyError, None, &[]), &refused), "refused");
        assert_eq!(what(answer(Normal, None, &[]), &refused), "only the engine refuses it");
        // An error of the program's own has no name that both have to give.
        let own = answer(Throw, Some(("", "out of ticks")), &[]);
        assert_eq!(what(answer(Throw, Some(("A", "")), &[]), &own), "same");
        assert_eq!(judge("V8", &Outcome::OutOfTime, &own), Found::TooLong);
    }
}
