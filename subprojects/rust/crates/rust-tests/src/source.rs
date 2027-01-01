//! The source of the library as the release has it: that `core`, `alloc`, `std` and the crates that these are made of are read, that every macro in them is expanded, and that every
//! import and every name in a signature or a body leads somewhere. The library is the largest program there is for that, and no test was written for it.

use anyhow::{Context as _, Result};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

/// Where the archive has the library.
const LIBRARY: &str = "rust-src/lib/rustlib/src/rust/library";

/// Its crates on Linux without the `backtrace` feature, each behind those that it needs.
const CRATES: [&str; 14] = [
    "core",
    "compiler_builtins",
    "rustc_std_workspace_core",
    "alloc",
    "rustc_std_workspace_alloc",
    "cfg_if",
    "libc",
    "std_detect",
    "hashbrown",
    "rustc_demangle",
    "unwind",
    "panic_unwind",
    "panic_abort",
    "std",
];

pub struct Source;

impl Suite for Source {
    fn name(&self) -> &str {
        "source"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let library = inputs.directory("rust-src")?.join(LIBRARY);
        let library = library.to_str().context("the folder of the library has no name")?;
        Ok(vec![Case {
            id: "library/all".to_string(),
            request: json!({ "library": library }),
            expected: json!(CRATES),
        }])
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        match (answer.get("crates"), answer.get("wrong").and_then(Value::as_str)) {
            (Some(crates), _) if *crates == case.expected => Verdict::pass(),
            (Some(crates), _) => Verdict::fail(format!("{crates} in place of {}", case.expected)),
            (None, why) => Verdict::fail(why.unwrap_or("no answer")),
        }
    }
}
