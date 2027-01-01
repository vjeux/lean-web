//! The programs of `tests/programs/`: each is one line, `<name> | <edition> | <what rustc says> | <the rule> | <the program>`, where `\n` stands for a line feed. `rustc` takes it, `ok`, or refuses it
//! with the number of an error or with none, `error`; with `lint` it refuses what no rule of the language forbids. The rule is the one that the program breaks, by its name in the Reference or
//! its number in the FLS, and `ok` where it breaks none.

use std::fs;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

/// A program, and what is known of it.
pub struct Program {
    /// `names/use-twice`.
    pub id: String,
    pub edition: String,
    pub rustc: String,
    pub rule: String,
    pub text: String,
}

/// Every program of every file in the folder.
pub fn read(folder: &Path) -> Result<Vec<Program>> {
    let mut files: Vec<_> = fs::read_dir(folder)
        .with_context(|| format!("reading {}", folder.display()))?
        .map(|entry| Ok(entry?.path()))
        .collect::<Result<_>>()?;
    files.sort();
    let mut all = Vec::new();
    for file in files {
        let chapter = file.file_stem().and_then(|stem| stem.to_str()).context("a file has a name")?;
        let text = fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
        for (line, number) in text.lines().zip(1..) {
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let parts: Vec<&str> = line.splitn(5, " | ").collect();
            let [name, edition, rustc, rule, program] = parts[..] else {
                anyhow::bail!(
                    "{}:{number}: a line has a name, an edition, what rustc says, the rule and the program",
                    file.display()
                )
            };
            ensure!(
                (rustc == "ok" || rustc == "lint") == (rule == "ok"),
                "{}:{number}: rustc says `{rustc}`, and the rule is `{rule}`",
                file.display()
            );
            all.push(Program {
                id: format!("{chapter}/{name}"),
                edition: edition.to_string(),
                rustc: rustc.to_string(),
                rule: rule.to_string(),
                text: program.replace("\\n", "\n"),
            });
        }
    }
    Ok(all)
}

/// What is asked about them: whether they are taken, and by which rule not.
pub struct Programs;

impl Suite for Programs {
    fn name(&self) -> &str {
        "programs"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let library = inputs.own().join("library");
        let library = library.to_str().context("the folder of the library has no name")?;
        let all = read(&inputs.own().join("programs"))?;
        Ok(all
            .into_iter()
            .map(|program| Case {
                id: program.id,
                request: json!({ "library": library, "edition": program.edition, "check": program.text }),
                expected: json!(program.rule),
            })
            .collect())
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        match answer.get("verdict") {
            Some(own) if *own == case.expected => Verdict::pass(),
            Some(own) => Verdict::fail(format!("{own} in place of {}", case.expected)),
            None => Verdict::fail("no verdict"),
        }
    }
}
