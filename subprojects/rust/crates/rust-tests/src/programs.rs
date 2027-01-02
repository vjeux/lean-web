//! The programs of `tests/programs/`: each is one line, `<name> | <edition> | <what rustc says> | <the rule> | <the program>`, where `\n` stands for a line feed. Behind ` @@ <name> @@ ` comes another file that
//! lies beside it, and `\U{FEFF}` is one character: nothing in Rust is written so. `rustc` takes it, `ok`, or refuses it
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
    /// What lies beside it, by its names.
    pub files: Vec<(String, String)>,
}

/// A text as it stands in a line, with its escapes read: a line feed, and any other character by its number.
fn unescaped(line: &str) -> Result<String> {
    let text = line.replace("\\n", "\n");
    let mut parts = text.split("\\U{");
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let (number, rest) = part.split_once('}').context("an escape ends with a brace")?;
        out.push(
            u32::from_str_radix(number, 16)
                .ok()
                .and_then(char::from_u32)
                .context("an escape is a character")?,
        );
        out.push_str(rest);
    }
    Ok(out)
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
            let mut texts = program.split(" @@ ").map(unescaped);
            let text = texts.next().context("a line has a program")??;
            let others = texts.collect::<Result<Vec<_>>>()?;
            let files = others.chunks(2).map(|own| match own {
                [name, text] => Ok((name.clone(), text.clone())),
                _ => anyhow::bail!(
                    "{}:{number}: a file beside the program has a name and a text",
                    file.display()
                ),
            });
            all.push(Program {
                files: files.collect::<Result<_>>()?,
                id: format!("{chapter}/{name}"),
                edition: edition.to_string(),
                rustc: rustc.to_string(),
                rule: rule.to_string(),
                text,
            });
        }
    }
    Ok(all)
}

/// What the Lean program is asked about one of them.
fn request(library: &str, program: &Program) -> Value {
    let mut request = json!({ "library": library, "edition": program.edition, "check": program.text });
    if !program.files.is_empty() {
        let files = program.files.iter().map(|(name, text)| (name.clone(), json!(text)));
        request["files"] = Value::Object(files.collect());
    }
    request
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
                request: request(library, &program),
                id: program.id,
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
