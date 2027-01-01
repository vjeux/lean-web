//! What is known of an engine, by the case of `tests/profiles/wasm/` that shows it: which calls it is about, and what is left of an answer without that. Two answers that are the same without it are explained.

use crate::engines::{Engine, JAVASCRIPTCORE, SPIDERMONKEY, V8};

/// The rows that no program touches, for the count of the disagreements that a comparison reaches.
pub const LEFT_OUT: &[&str] = &[];

/// The rows after which both sides go on with the same objects, by the same names, whatever they said.
pub const GOES_ON: &[&str] = &[
    "wasm/names-of-functions",
    "wasm/stack-of-an-exception",
    "wasm/object-for-a-funcref",
    "wasm/order-of-the-imports",
    "wasm/index-of-a-payload",
];

/// A call of a program: its line, which can end with remarks of whoever wrote it (`programs.rs`).
pub struct Call<'a> {
    pub program: &'a [&'a str],
    pub line: &'a str,
}

impl Call<'_> {
    fn has(&self, text: &str) -> bool {
        self.line.contains(text)
    }

    /// Whether it has a remark.
    fn is(&self, remark: &str) -> bool {
        self.line
            .rsplit_once("; // ")
            .is_some_and(|(_, remarks)| remarks.split(", ").any(|own| own == remark))
    }
}

struct Row {
    case: &'static str,
    engines: &'static [&'static Engine],
    is_about: fn(&Call) -> bool,
    /// What is left of what a side says.
    rest: fn(&[String]) -> Vec<String>,
}

/// Nothing is left: what the call does is not the same, so no later call can be compared.
fn nothing(_: &[String]) -> Vec<String> {
    vec![]
}

/// That it ends with an error, whichever it is: several things are wrong, and not every engine finds the same one first.
fn any_error(says: &[String]) -> Vec<String> {
    match says.last() {
        Some(end) if end.starts_with("throws ") => vec!["throws".into()],
        _ => says.to_vec(),
    }
}

/// The same lines with one error for two.
fn one_error(says: &[String], [one, other]: [&str; 2]) -> Vec<String> {
    let mut says = says.to_vec();
    if let Some(end) =
        says.last_mut().filter(|end| [one, other].contains(&end.strip_prefix("throws ").unwrap_or_default()))
    {
        *end = "throws".into();
    }
    says
}

/// The lines without those that start or end so.
fn without(says: &[String], start: &str, end: &str) -> Vec<String> {
    let is_other = |line: &&String| !(line.starts_with(start) && line.ends_with(end));
    says.iter().filter(is_other).cloned().collect()
}

/// The lines without the names of functions.
fn without_names(says: &[String]) -> Vec<String> {
    let line = |line: &String| {
        let mut parts = line.split("name-w-e: \"");
        let first = parts.next().unwrap_or_default().to_string();
        parts.fold(first, |own, part| own + "name" + part.split_once('"').map_or("", |(_, rest)| rest))
    };
    says.iter().map(line).collect()
}

const ROWS: &[Row] = &[
    Row {
        case: "wasm/names-of-functions",
        engines: &[&V8, &SPIDERMONKEY],
        is_about: |call| call.program.iter().any(|line| line.contains("builtins: ['js-string'")),
        rest: without_names,
    },
    Row {
        case: "wasm/names-of-functions",
        engines: &[&JAVASCRIPTCORE],
        is_about: |_| true,
        rest: without_names,
    },
    Row {
        case: "wasm/order-of-the-options",
        engines: &[&V8, &SPIDERMONKEY, &JAVASCRIPTCORE],
        is_about: |call| call.has("noticed('o'"),
        rest: |says| without(&without(says, "o.", ""), "", " in o"),
    },
    Row {
        case: "wasm/stack-of-an-exception",
        engines: &[&V8],
        is_about: |call| call.program.iter().any(|line| line.contains("traceStack: true")),
        rest: |says| says.iter().map(|line| line.replace("{ stack-e: a getter }", "{  }")).collect(),
    },
    Row {
        case: "wasm/minimum-in-a-descriptor",
        engines: &[&JAVASCRIPTCORE],
        is_about: |call| call.has("noticed('d'"),
        rest: |says| without(says, "d.minimum", ""),
    },
    Row {
        case: "wasm/order-of-a-descriptor",
        engines: &[&V8, &JAVASCRIPTCORE],
        is_about: |call| call.has("new WebAssembly.Memory(") || call.has("new WebAssembly.Table("),
        rest: |says| match says.last().map(String::as_str) {
            // One of two mistakes is found before the rest is read.
            Some("throws RangeError" | "throws TypeError" | "throws SyntaxError") => vec!["throws".into()],
            _ => without(says, "d.", ""),
        },
    },
    Row {
        case: "wasm/options-after-the-payload",
        engines: &[&V8, &JAVASCRIPTCORE],
        is_about: |call| call.has("new WebAssembly.Exception(") && call.has("], 1)"),
        rest: any_error,
    },
    Row {
        case: "wasm/index-of-a-payload",
        engines: &[&SPIDERMONKEY],
        is_about: |call| call.has(".getArg("),
        rest: any_error,
    },
    Row {
        case: "wasm/index-of-a-payload",
        engines: &[&JAVASCRIPTCORE],
        is_about: |call| call.has(".getArg("),
        rest: |says| one_error(says, ["RangeError", "TypeError"]),
    },
    Row {
        case: "wasm/object-for-a-funcref",
        engines: &[&SPIDERMONKEY],
        is_about: |call| call.has("new WebAssembly.Instance(") && !call.is("several imports"),
        rest: |says| one_error(says, ["LinkError", "TypeError"]),
    },
    Row {
        case: "wasm/order-of-the-imports",
        engines: &[&V8, &SPIDERMONKEY, &JAVASCRIPTCORE],
        is_about: |call| call.is("several imports"),
        rest: any_error,
    },
    Row {
        case: "wasm/values-that-are-left-out",
        engines: &[&V8, &SPIDERMONKEY, &JAVASCRIPTCORE],
        is_about: |call| call.has("given("),
        rest: |says| {
            if says.iter().any(|line| line == "undefined is given") { vec![] } else { says.to_vec() }
        },
    },
    Row {
        case: "wasm/names-of-custom-sections",
        engines: &[&V8],
        is_about: |call| call.has(".customSections(") && call.has(", undefined)"),
        rest: nothing,
    },
    Row {
        case: "wasm/lists-that-are-no-array",
        engines: &[&V8, &SPIDERMONKEY],
        is_about: |call| call.is("parameters in no array"),
        rest: nothing,
    },
    Row {
        case: "wasm/payloads-that-are-too-long",
        engines: &[&SPIDERMONKEY],
        is_about: |call| call.is("a long payload"),
        rest: nothing,
    },
    Row {
        case: "wasm/value-for-an-empty-table",
        engines: &[&V8],
        is_about: |call| call.has("new WebAssembly.Table(") && call.has("given("),
        rest: nothing,
    },
    Row {
        case: "wasm/large-tables",
        engines: &[&SPIDERMONKEY],
        is_about: |call| call.has("new WebAssembly.Table("),
        rest: |says| match says.last().map(String::as_str) {
            Some("throws RangeError" | "throws RuntimeError" | "throws TypeError") => vec!["throws".into()],
            _ => says.to_vec(),
        },
    },
    Row {
        case: "wasm/builtins-imported-twice",
        engines: &[&V8, &JAVASCRIPTCORE],
        is_about: |call| call.program.iter().any(|line| line.ends_with("; a builtin twice")),
        rest: nothing,
    },
    Row {
        case: "wasm/growing-by-many-pages",
        engines: &[&V8],
        is_about: |call| {
            let many = ["9223372036854775808n", "18446744073709551616n", "18446744073709551615n"];
            call.has(".grow(") && many.iter().any(|by| call.has(by))
        },
        rest: nothing,
    },
    Row {
        case: "wasm/undefined-in-a-payload",
        engines: &[&V8],
        is_about: |call| call.has(".getArg(") || call.has("new WebAssembly.Exception("),
        rest: |says| match says {
            [asked @ .., end] if ["0", "NaN"].contains(&end.as_str()) => asked.to_vec(),
            [first, ..] if first == "undefined is given" => vec![],
            _ => says.to_vec(),
        },
    },
    Row {
        case: "wasm/strings-without-an-import-object",
        engines: &[&V8],
        is_about: |call| call.is("only strings are imported"),
        rest: nothing,
    },
    Row {
        case: "wasm/tables-of-exceptions",
        engines: &[&V8, &SPIDERMONKEY, &JAVASCRIPTCORE],
        is_about: |call| call.is("a table of exceptions"),
        rest: nothing,
    },
    Row {
        case: "wasm/functions-of-the-host",
        engines: &[&JAVASCRIPTCORE],
        is_about: |call| {
            call.is("a function of the host")
                || call.program.iter().any(|line| line.contains("a function of the host again"))
        },
        rest: nothing,
    },
];

/// The rows that explain why a call says something else, if some do: one of them, or two together.
pub fn rows(engine: &Engine, call: &Call, ours: &[String], theirs: &[String]) -> Option<Vec<&'static str>> {
    let about = |row: &&Row| row.engines.iter().any(|own| own.name == engine.name) && (row.is_about)(call);
    let all: Vec<&Row> = ROWS.iter().filter(about).collect();
    if let Some(row) = all.iter().find(|row| (row.rest)(ours) == (row.rest)(theirs)) {
        return Some(vec![row.case]);
    }
    let both = |one: &Row, other: &Row, says: &[String]| (other.rest)(&(one.rest)(says));
    all.iter().find_map(|one| {
        let other = all.iter().find(|other| both(one, other, ours) == both(one, other, theirs))?;
        Some(vec![one.case, other.case])
    })
}
