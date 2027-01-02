//! test262 (spec 004 FR1): each test in the modes that its metadata asks for, after the files of the harness, and
//! what is not run, each with its reason in the skip list.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};

use crate::drive::{Ended, Plan, Runs};
use crate::expectations::is_in;
use crate::judge::judge;
use crate::metadata::{Flag, Metadata};
use crate::runner::{Completion, Limits, Outcome, Request, Worker};
use crate::runs::{self, Mode, Skips};

pub struct Test262 {
    /// The fetched suite: `external/test262/<version>`.
    pub suite: PathBuf,
    /// The skip list.
    pub skips: PathBuf,
    /// The version set's edition of ECMA-262.
    pub edition: String,
}

/// What to ask, and what the test says about itself.
pub struct Run {
    pub metadata: Metadata,
    pub request: Request,
}

impl Test262 {
    fn skips(&self) -> Result<Skips> {
        Skips::read(&read(&self.skips)?, &read(&self.suite.join("features.txt"))?)
    }
}

impl Runs for Test262 {
    type Run = Run;

    fn name(&self) -> &str {
        "test262"
    }

    fn about(&self) -> String {
        self.edition.clone()
    }

    fn has(&self, slice: &str) -> bool {
        self.suite.join("test").join(slice).exists()
    }

    /// All of `test/`, whatever is there.
    fn whole(&self) -> Vec<String> {
        vec![String::new()]
    }

    /// Whoever adds one of these names it.
    fn first(&self) -> Vec<String> {
        Vec::new()
    }

    fn outside(&self, slices: &[String]) -> Result<Vec<String>> {
        let skips = self.skips()?;
        let mut tests = runs::tests(&self.suite, "")?;
        let gone = skips.without_a_test(&tests);
        ensure!(gone.is_empty(), "the skip list names what test262 does not have: {}", gone.join(", "));
        tests
            .retain(|test| !slices.iter().any(|slice| is_in(test, slice)) && skips.directory(test).is_none());
        Ok(tests)
    }

    fn plan(&self, slices: &[String]) -> Result<Plan<Run>> {
        let skips = self.skips()?;
        let harness = self.suite.join("harness");
        let text = |path: &Path| path.to_str().map(str::to_string).context("a path is not UTF-8");
        let mut planned = Vec::new();
        let mut skipped = BTreeMap::new();
        for slice in slices {
            for test in runs::tests(&self.suite, slice)? {
                let path = self.suite.join("test").join(&test);
                let source = std::fs::read(&path).with_context(|| format!("reading {test}"))?;
                let metadata = Metadata::read(&String::from_utf8_lossy(&source))
                    .with_context(|| format!("in {test}"))?;
                if let Some(why) =
                    skips.reason(&test, &metadata, &self.edition).with_context(|| format!("in {test}"))?
                {
                    skipped.insert(test, why);
                    continue;
                }
                let files = runs::preludes(&metadata);
                let preludes: Vec<PathBuf> = files.iter().map(|file| harness.join(file)).collect();
                for file in &preludes {
                    ensure!(file.is_file(), "{test} includes {}, which is not there", file.display());
                }
                let preludes: Vec<String> = preludes.iter().map(|p| text(p)).collect::<Result<_>>()?;
                for mode in runs::modes(&metadata) {
                    let asked = if mode == Mode::Raw { Mode::NonStrict } else { mode };
                    let request = Request {
                        test: text(&path)?,
                        mode: asked.name(),
                        preludes: preludes.clone(),
                        // Whoever runs it says how many.
                        steps: 0,
                        can_block: metadata.has(Flag::CanBlockIsFalse).then_some(false),
                        parse: false,
                    };
                    planned.push(((test.clone(), mode), Run { metadata: metadata.clone(), request }));
                }
            }
        }
        // Overlapping slices name a test twice. Runs with the same harness files follow each other, so that a
        // runner prepares them once.
        planned.sort_by(|(a, x), (b, y)| (&x.request.preludes, a).cmp(&(&y.request.preludes, b)));
        planned.dedup_by(|a, b| a.0 == b.0);
        Ok(Plan { runs: planned, skipped })
    }

    fn run(&self, worker: &mut Worker, run: &Run, limits: &Limits) -> Result<Ended> {
        let outcome = worker.ask(&Request { steps: limits.steps, ..run.request.clone() })?;
        Ok(ended(run, &outcome))
    }

    fn clause<'a>(&self, run: &'a Run) -> Option<&'a str> {
        run.metadata.esid.as_deref()
    }
}

/// How a run ended, by what came of its request.
pub fn ended(run: &Run, outcome: &Outcome) -> Ended {
    Ended {
        verdict: judge(&run.metadata, outcome),
        steps: if let Outcome::Answer(answer) = outcome { Some(answer.steps) } else { None },
        is_cut_short: outcome.is_cut_short()
            || matches!(outcome, Outcome::Answer(answer) if answer.completion == Completion::OutOfSteps),
        parts: Vec::new(),
    }
}

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR1, FR18: a test with the flag `CanBlockIsFalse` asks for an agent that cannot block, and no other
    /// test says anything about it.
    #[test]
    fn some_agents_cannot_block() {
        let root = std::env::temp_dir().join(format!("lean-web-can-block-{}", std::process::id()));
        std::fs::create_dir_all(root.join("test")).unwrap();
        std::fs::write(root.join("test/a.js"), "/*---\nflags: [raw]\n---*/").unwrap();
        std::fs::write(root.join("test/b.js"), "/*---\nflags: [raw, CanBlockIsFalse]\n---*/").unwrap();
        std::fs::write(root.join("features.txt"), "## Standard language features\nlet\n").unwrap();
        std::fs::write(root.join("skip.toml"), "[directories]\n[features]\n[editions]\n[proposals]\n")
            .unwrap();
        let suite = Test262 { suite: root.clone(), skips: root.join("skip.toml"), edition: "es2026".into() };
        let plan = suite.plan(&[String::new()]);
        std::fs::remove_dir_all(&root).unwrap();
        let plan = plan.unwrap();
        let asked: Vec<String> =
            plan.runs.iter().map(|(_, run)| serde_json::to_string(&run.request).unwrap()).collect();
        assert!(
            !asked[0].contains("canBlock") && asked[1].ends_with("\"steps\":0,\"canBlock\":false}"),
            "{asked:?}"
        );
    }
}
