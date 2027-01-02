//! The examples of the Reference, `spec-data/<text>/<version>/examples.txt` (spec 006 FR17): for each sentence programs that keep it and programs that don't, written from the sentence before its Lean. What is
//! right is the text's answer: `{"verdict": "ok"}`, or `{"error": …}` with the rule that the program breaks, or with a list of them where several sentences forbid it. The compiler that
//! `rust-toolchain.toml` pins is asked as well, and has its own number there.

use std::path::{Path, PathBuf};
use std::{env, fs, process};

use anyhow::{Context as _, Result};
use conformance::examples::{self, Asks};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::programs::Program;
use crate::rustc;

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let library = inputs.own().join("library");
        let library = library.to_str().context("the folder of the library has no name")?;
        let mut cases = examples::cases(&inputs.own().join("../spec-data"))?;
        let macros = inputs.own().join("macros");
        for case in &mut cases {
            case.request["library"] = json!(library);
            // The program gets the text of each crate that it's given.
            let given = names(&case.request, "with");
            if !given.is_empty() {
                let texts = given.iter().map(|name| {
                    let file = macros.join(format!("{name}.rs"));
                    Ok((
                        name.clone(),
                        json!(
                            fs::read_to_string(&file)
                                .with_context(|| format!("reading {}", file.display()))?
                        ),
                    ))
                });
                case.request["with"] = Value::Object(texts.collect::<Result<_>>()?);
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let right = case.expected.get("error").or_else(|| case.expected.get("verdict"));
        match (answer.get("verdict"), right) {
            (Some(own), Some(right)) if own == right || is_one_of(own, right) => Verdict::pass(),
            (Some(own), Some(right)) => Verdict::fail(format!("{own} in place of {right}")),
            _ => Verdict::fail("no verdict"),
        }
    }
}

/// The names in a list of a request.
fn names(request: &Value, field: &str) -> Vec<String> {
    let all = request.get(field).and_then(Value::as_array).into_iter().flatten();
    all.filter_map(Value::as_str).map(str::to_string).collect()
}

/// Whether several sentences forbid a program, and the answer names one of them.
fn is_one_of(own: &Value, right: &Value) -> bool {
    right.as_array().is_some_and(|rules| rules.contains(own))
}

/// The compiler, asked for the answers.
pub struct Rustc {
    scratch: PathBuf,
    /// Where the crates with procedural macros are that a program can be given.
    macros: PathBuf,
}

impl Rustc {
    pub fn new(macros: &Path) -> Result<Rustc> {
        let scratch = env::temp_dir().join(format!("rust-examples-{}", process::id()));
        fs::create_dir_all(&scratch)?;
        Ok(Rustc { scratch, macros: macros.to_path_buf() })
    }
}

impl Drop for Rustc {
    fn drop(&mut self) {
        // What is left of it is only scratch.
        let _ = fs::remove_dir_all(&self.scratch);
    }
}

impl Asks for Rustc {
    fn name(&self) -> &str {
        "rustc"
    }

    fn version(&mut self) -> Result<String> {
        rustc::version()
    }

    /// A refusal is an `error`, with its number if it has one.
    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        let text = |name: &str| {
            request[name].as_str().map(str::to_string).with_context(|| format!("`{name}` is a text"))
        };
        let files = request.get("files").and_then(Value::as_object).into_iter().flatten();
        let program = Program {
            id: "example".into(),
            edition: text("edition")?,
            rustc: String::new(),
            rule: String::new(),
            text: text("check")?,
            files: files
                .map(|(name, text)| (name.clone(), text.as_str().unwrap_or_default().to_string()))
                .collect(),
            crate_type: request.get("crate type").and_then(Value::as_str).unwrap_or("lib").to_string(),
            with: names(request, "with"),
        };

        let said = rustc::asked(&program, Path::new(&self.scratch), &self.macros)?;
        Ok(Some(if said == "ok" { json!({ "verdict": "ok" }) } else { json!({ "error": said }) }))
    }
}
