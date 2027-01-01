//! The engines that modules are compared with, and what each of them is known to do otherwise than the text.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::Program;
use serde_json::Value;

use crate::generate::Features;

/// Messages, each with the conditions that an engine means by it. It has one for several of them. The text knows only that it is a trap, so where two
/// conditions hold, an engine may look at them in another order than the machine here, and the message is then about the other one.
type Traps = &'static [(&'static str, &'static [&'static str])];

/// The program that runs modules, in the directory of its input.
#[derive(Clone, Copy)]
enum Shell {
    Node,
    SpiderMonkey,
    JavaScriptCore,
}

pub struct Engine {
    /// The name of the comparison and of the input.
    pub name: &'static str,
    /// The name in what is said.
    pub says: &'static str,
    shell: Shell,
    /// What it has beyond release 3.0, without a flag.
    pub features: Features,
    /// What it calls a trap.
    traps: Traps,
    /// The rows of the disagreements that name this engine for a module that it takes and that is refused here, each with whether it takes one only for what is wrong in code that is never reached.
    rows: &'static [(&'static str, bool)],
    /// What it says of a module that it refuses and that is valid here, with why: a row of the disagreements, or a limit. Also what its `validate` throws.
    refusals: &'static [(&'static str, &'static str)],
    /// The operators `relaxed_laneselect` in which the highest bit of each byte of the mask chooses that byte: `wasm/relaxed-laneselect`.
    pub selects_by_bytes: &'static [&'static str],
    /// Whether a function of such an operator chooses by the bytes of the mask in its first calls, and bit by bit in the later ones: `wasm/relaxed-laneselect-later`.
    pub selects_by_bits_later: bool,
}

/// The JavaScript Interface has limits (§8) that the core specification does not have. An engine that holds to them departs from nothing.
pub const LIMIT: &str = "a limit of the JavaScript Interface";

/// What is explained by the code of a module being wrong only where it is never reached.
const UNREACHED: &str = "wasm/unreachable-code-that-is-not-valid";

const LABELS: &str = "wasm/labels-of-legacy-exceptions";

pub const V8: Engine = Engine {
    name: "node",
    says: "V8",
    shell: Shell::Node,
    features: Features { threads: true, legacy: true, wide: false, compact: false },
    traps: &[
        ("unreachable", &["unreachable"]),
        // The bounds are looked at before the alignment, and before whether a memory is shared.
        ("memory access out of bounds", &["memoryBounds", "dataBounds", "unaligned", "unshared"]),
        // A segment is looked at before the array that it is written to.
        ("data segment out of bounds", &["dataBounds", "arrayBounds"]),
        // Of an active segment, which does not fit into its memory.
        ("data segment is out of bounds", &["memoryBounds"]),
        ("element segment out of bounds", &["elemBounds", "arrayBounds"]),
        ("table index is out of bounds", &["tableBounds", "undefinedElement", "elemBounds"]),
        // A copy looks at all of its destination before its source.
        ("array element access out of bounds", &["arrayBounds", "nullArray"]),
        ("divide by zero", &["divideByZero"]),
        ("remainder by zero", &["divideByZero"]),
        ("divide result unrepresentable", &["integerOverflow"]),
        ("float unrepresentable in integer range", &["integerOverflow", "invalidConversion"]),
        ("null function or function signature mismatch", &["signature", "uninitializedElement"]),
        ("function signature mismatch", &["signature", "uninitializedElement"]),
        (
            "dereferencing a null pointer",
            &["nullFunction", "nullReference", "nullI31", "nullStructure", "nullArray"],
        ),
        ("rethrowing null value", &["nullException"]),
        ("illegal cast", &["cast"]),
        ("operation does not support unaligned accesses", &["unaligned"]),
        ("Atomics.wait cannot be called in this context", &["unshared"]),
        // The length is looked at before the segment. An engine may have a limit for it.
        ("requested new array is too large", &["dataBounds", "elemBounds"]),
    ],
    rows: &[
        ("wasm/br-on-non-null-without-a-reference", false),
        ("wasm/attribute-in-two-bytes", false),
        ("wasm/heap-type-in-two-bytes", false),
        ("wasm/elements-that-are-numbers", false),
        ("wasm/legacy-exceptions-beside-others", false),
    ],
    // Its limit for a memory with 64-bit addresses is lower than that of the JavaScript Interface, which is 2^37 - 1 pages.
    refusals: &[
        ("implementation limit (262144 pages)", "wasm/large-memories"),
        ("implementation limit", LIMIT),
        ("larger than the maximum", LIMIT),
        ("local count too large", LIMIT),
        ("for array.new_fixed too large, maximum is 10000", LIMIT),
    ],
    selects_by_bytes: &["fd8a02"],
    selects_by_bits_later: false,
};

pub const SPIDERMONKEY: Engine = Engine {
    name: "spidermonkey",
    says: "SpiderMonkey",
    shell: Shell::SpiderMonkey,
    features: Features { threads: true, legacy: true, wide: true, compact: true },
    traps: &[
        ("unreachable executed", &["unreachable"]),
        // Whatever ends before the place. An address that has no 64 bits with its offset is looked at before its alignment.
        (
            "index out of bounds",
            &[
                "memoryBounds",
                "dataBounds",
                "arrayBounds",
                "elemBounds",
                "tableBounds",
                "undefinedElement",
                "unaligned",
            ],
        ),
        ("table index out of bounds", &["tableBounds"]),
        ("unaligned memory access", &["unaligned"]),
        ("atomic wait on non-shared memory", &["unshared"]),
        ("indirect call to null", &["uninitializedElement"]),
        ("indirect call signature mismatch", &["signature"]),
        ("integer divide by zero", &["divideByZero"]),
        ("integer overflow", &["integerOverflow"]),
        ("invalid conversion to integer", &["invalidConversion"]),
        (
            "dereferencing null pointer",
            &["nullFunction", "nullReference", "nullException", "nullI31", "nullStructure", "nullArray"],
        ),
        ("bad cast", &["cast"]),
        // The length is looked at before the segment.
        ("too many array elements", &["dataBounds", "elemBounds"]),
    ],
    rows: &[
        ("wasm/br-on-non-null-without-a-reference", true),
        ("wasm/attribute-in-two-bytes", false),
        ("wasm/legacy-exceptions-beside-others", false),
    ],
    refusals: &[
        ("validate throws out of memory", "wasm/operands-that-are-cut-off"),
        ("too many locals", LIMIT),
        ("too many array.new_fixed elements", LIMIT),
        ("initial memory size too big", LIMIT),
        ("maximum memory size too big", LIMIT),
    ],
    selects_by_bytes: &["fd8a02", "fd8b02", "fd8c02"],
    selects_by_bits_later: false,
};

pub const JAVASCRIPTCORE: Engine = Engine {
    name: "javascriptcore",
    says: "JavaScriptCore",
    shell: Shell::JavaScriptCore,
    features: Features { threads: true, legacy: true, wide: true, compact: false },
    traps: &[
        ("Unreachable code should not be executed", &["unreachable"]),
        // An address that is no multiple of the width is one too for a wait and a wake, and so is a memory that is not shared for a wait.
        ("Out of bounds memory access", &["memoryBounds", "dataBounds", "unaligned", "unshared"]),
        (
            "Invalid data segment initialization: segment of 4 bytes memory of 65536 bytes, at offset 65534, segment writes outside of memory",
            &["memoryBounds"],
        ),
        ("Unaligned memory access", &["unaligned"]),
        ("Out of bounds or failed to allocate in array.new_data", &["dataBounds"]),
        ("Out of bounds or failed to allocate in array.new_elem", &["elemBounds"]),
        ("Out of bounds array.init_data", &["dataBounds", "arrayBounds"]),
        ("Out of bounds array.init_elem", &["elemBounds", "arrayBounds"]),
        ("Out of bounds array.get", &["arrayBounds"]),
        ("Out of bounds array.set", &["arrayBounds"]),
        ("Out of bounds array.fill", &["arrayBounds"]),
        ("Out of bounds array.copy", &["arrayBounds"]),
        ("Out of bounds table access", &["tableBounds", "elemBounds"]),
        ("Element is trying to set an out of bounds table index", &["tableBounds"]),
        ("Out of bounds call_indirect", &["undefinedElement"]),
        ("call_indirect to a signature that does not match", &["signature", "uninitializedElement"]),
        ("Division by zero", &["divideByZero"]),
        ("Integer overflow", &["integerOverflow"]),
        ("Out of bounds Trunc operation", &["integerOverflow", "invalidConversion"]),
        ("call_ref to a null reference", &["nullFunction"]),
        ("ref.as_non_null to a null reference", &["nullReference"]),
        ("throw_ref on a null reference", &["nullException"]),
        ("i31.get_<sx> to a null reference", &["nullI31"]),
        // Also of a cast of null to a type without null.
        ("access to a null reference", &["nullStructure", "nullArray", "cast"]),
        ("array.init_data to a null reference", &["nullArray"]),
        ("ref.cast failed to cast reference to target heap type", &["cast"]),
    ],
    rows: &[
        ("wasm/br-on-non-null-without-a-reference", false),
        ("wasm/br-on-cast-without-a-reference", false),
        ("wasm/heap-type-in-two-bytes", false),
        ("wasm/legacy-exceptions-beside-others", false),
        (UNREACHED, true),
    ],
    refusals: &[
        ("delegate target isn't a try", LABELS),
        ("can't use delegate at the top-level of a function", LABELS),
        ("rethrow doesn't refer to a catch block", LABELS),
        // It says so of `rethrow`, too.
        ("br / br_if's target", LABELS),
        ("Function's number of locals is too big", LIMIT),
    ],
    selects_by_bytes: &["fd8902", "fd8a02", "fd8b02", "fd8c02"],
    selects_by_bits_later: true,
};

pub const ENGINES: [&Engine; 3] = [&V8, &SPIDERMONKEY, &JAVASCRIPTCORE];

impl Engine {
    /// Whether a message is about this condition. V8 begins one of an instantiation with who says it, and has numbers in brackets behind it, and JavaScriptCore has there what was evaluated.
    pub fn is_called(&self, ours: &str, theirs: &str) -> bool {
        let name = ours.split(' ').next().unwrap_or_default();
        let theirs = theirs.strip_prefix("WebAssembly.Instance(): ").unwrap_or(theirs);
        let theirs = theirs.split(" (").next().unwrap_or_default();
        // Which segment it is stands in the message, and how large that is.
        let words =
            |text: &str| text.chars().filter(|c| !c.is_ascii_digit()).collect::<String>().replace("  ", " ");
        self.traps.iter().any(|(message, names)| words(message) == words(theirs) && names.contains(&name))
    }

    /// The program that answers for it, in the directory of its input.
    pub fn program(&self, directory: &Path) -> Result<Program> {
        self.program_of(directory, include_str!("engine.js"))
    }

    /// The same with another script that answers.
    pub fn program_of(&self, directory: &Path, script: &str) -> Result<Program> {
        let adapter = ["-e".to_string(), script.to_string()];
        let shell = directory.join("shell");
        let (path, before) = match self.shell {
            Shell::Node => {
                let release = directory.join("release");
                let mut found: Vec<PathBuf> = Vec::new();
                for entry in
                    std::fs::read_dir(&release).with_context(|| format!("reading {}", release.display()))?
                {
                    found.push(entry?.path().join("bin/node"));
                }
                let [path] = &found[..] else { bail!("{} programs in {}", found.len(), release.display()) };
                (path.clone(), vec![])
            }
            Shell::SpiderMonkey => (shell.join("js"), vec![format!("LD_LIBRARY_PATH={}", shell.display())]),
            Shell::JavaScriptCore => (shell.join("jsc"), vec![]),
        };
        ensure!(path.is_file(), "no {}", path.display());
        // The libraries of one shell are beside it, which `env` says to it.
        let Some(first) = before.first().cloned() else {
            return Ok(Program { path, args: adapter.into() });
        };
        let path = path.to_str().context("a path is not UTF-8")?.to_string();
        Ok(Program { path: "env".into(), args: [first, path].into_iter().chain(adapter).collect() })
    }

    /// The row of the disagreements that says why this engine takes a module that is refused here, if the bytes at the place are what the row is about, or if it is wrong only in code that is never reached and
    /// the engine looks away there.
    pub fn row(&self, ours: &Value, bytes: &[u8]) -> Option<&'static str> {
        let kind = ours["malformed"].as_str().or_else(|| ours["invalid"].as_str())?;
        let at = ours["place"].as_u64().and_then(|place| bytes.get(place as usize..)).unwrap_or_default();
        let about = match (kind.split(' ').next()?, at) {
            _ if kind.starts_with("mismatch \"br_on_non_null needs a label") => {
                "wasm/br-on-non-null-without-a-reference"
            }
            _ if kind.starts_with("mismatch \"br_on_cast") && kind.contains("needs a label") => {
                "wasm/br-on-cast-without-a-reference"
            }
            ("tagAttribute", [0x80, ..]) => "wasm/attribute-in-two-bytes",
            // One of the abstract types, as a number with a sign in two bytes or more.
            ("heapType", [0xE9..=0xF4, ..]) => "wasm/heap-type-in-two-bytes",
            ("referenceType", [0x7B..=0x7F, ..]) => "wasm/elements-that-are-numbers",
            ("legacyBeside", _) => "wasm/legacy-exceptions-beside-others",
            _ => UNREACHED,
        };
        // Also `else`, `catch`, `delegate` or `catch_all` in a block that it does not belong to. No answer says whether it is reached; the case of the row has some that are, and they are refused.
        let is_mark = matches!(
            (kind.split(' ').next()?, at),
            ("endExpected", [0x05, ..]) | ("illegalOpcode", [0x07 | 0x18 | 0x19, ..])
        );
        let is_unreached = is_mark || ours["unreached"] == true;
        let has = |row: &str| self.rows.iter().find(|(own, only)| *own == row && (is_unreached || !only));
        has(about).or_else(|| has(UNREACHED)).map(|(row, _)| *row)
    }

    /// Why it refuses a module that is valid here, if its message is one of those that say so. A message about labels does only for a module that has such.
    pub fn refuses_for(&self, theirs: &str, has_odd_labels: bool) -> Option<&'static str> {
        let known = self.refusals.iter().find(|(words, _)| theirs.contains(words)).map(|(_, why)| *why);
        known.filter(|why| *why != LABELS || has_odd_labels)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// spec 016 FR8, FR11: a message of an engine stands for the conditions that it is given for, and for no other.
    #[test]
    fn traps_have_their_messages() {
        assert!(V8.is_called("undefinedElement 7", "table index is out of bounds"));
        assert!(!V8.is_called("undefinedElement 7", "illegal cast"));
        assert!(!V8.is_called("cast", "unreachable") && !V8.is_called("cast", "something new"));
        let instance =
            "WebAssembly.Instance(): data segment 0 is out of bounds (offset 48, length 6, memory size 1)";
        assert!(V8.is_called("memoryBounds", instance) && !V8.is_called("dataBounds", instance));
        // Each has its own words, and those of another one say nothing.
        let null = "indirect call to null";
        assert!(SPIDERMONKEY.is_called("uninitializedElement 2", null) && !V8.is_called("signature", null));
        assert!(!SPIDERMONKEY.is_called("signature", null));
        let evaluated = "Division by zero (evaluating 'run()')";
        assert!(JAVASCRIPTCORE.is_called("divideByZero", evaluated));
        assert!(!JAVASCRIPTCORE.is_called("integerOverflow", evaluated));
        let segment = "Invalid data segment initialization: segment of 7 bytes memory of 0 bytes, at offset 12, segment writes outside of memory (evaluating 'x')";
        assert!(JAVASCRIPTCORE.is_called("memoryBounds", segment));
    }

    /// spec 016 FR8, spec 004 FR26: a row of the disagreements explains a module whose bytes are what it is about, and no other one, and only in an engine that it names.
    #[test]
    fn rows_are_about_their_bytes() {
        let malformed = |why: &str| json!({ "malformed": why, "place": 1 });
        let tag = malformed("tagAttribute");
        assert_eq!(V8.row(&tag, &[9, 0x80, 0]), Some("wasm/attribute-in-two-bytes"));
        assert_eq!(SPIDERMONKEY.row(&tag, &[9, 0x80, 0]), Some("wasm/attribute-in-two-bytes"));
        assert_eq!(JAVASCRIPTCORE.row(&tag, &[9, 0x80, 0]), None);
        assert_eq!(V8.row(&tag, &[9, 1, 0]), None);
        assert_eq!(V8.row(&malformed("heapType"), &[9, 0xF0, 0x7F]), Some("wasm/heap-type-in-two-bytes"));
        assert_eq!(SPIDERMONKEY.row(&malformed("heapType"), &[9, 0xF0, 0x7F]), None);
        assert_eq!(V8.row(&malformed("heapType"), &[9, 0x60]), None);
        assert_eq!(V8.row(&json!({ "refused": "x" }), &[9]), None);
        // What is wrong only where nothing is reached, which one engine doesn't look at, and another one doesn't in one instruction.
        let wrong = |why: &str, unreached: bool| match unreached {
            true => json!({ "invalid": why, "unreached": true }),
            false => json!({ "invalid": why }),
        };
        let row = "wasm/unreachable-code-that-is-not-valid";
        assert_eq!(JAVASCRIPTCORE.row(&wrong("operands [i32] []", true), &[]), Some(row));
        assert_eq!(JAVASCRIPTCORE.row(&wrong("operands [i32] []", false), &[]), None);
        assert_eq!(V8.row(&wrong("operands [i32] []", true), &[]), None);
        let label = "mismatch \"br_on_non_null needs a label that takes a reference\"";
        let row = "wasm/br-on-non-null-without-a-reference";
        assert_eq!(SPIDERMONKEY.row(&wrong(label, true), &[]), Some(row));
        assert_eq!(SPIDERMONKEY.row(&wrong(label, false), &[]), None);
        assert_eq!(V8.row(&wrong(label, false), &[]), Some(row));
        let label = "mismatch \"br_on_cast_fail needs a label that takes a reference\"";
        let row = "wasm/br-on-cast-without-a-reference";
        assert_eq!(JAVASCRIPTCORE.row(&wrong(label, false), &[]), Some(row));
        assert_eq!(V8.row(&wrong(label, false), &[]), None);
        // A mark of a block that it does not belong to.
        let row = "wasm/unreachable-code-that-is-not-valid";
        assert_eq!(JAVASCRIPTCORE.row(&malformed("endExpected"), &[9, 0x05]), Some(row));
        assert_eq!(JAVASCRIPTCORE.row(&malformed("illegalOpcode 25 none"), &[9, 0x19]), Some(row));
        assert_eq!(JAVASCRIPTCORE.row(&malformed("illegalOpcode 6 none"), &[9, 0x06]), None);
        assert_eq!(V8.row(&malformed("endExpected"), &[9, 0x05]), None);
    }

    /// spec 016 FR8, spec 004 FR26: a valid module that an engine refuses is known by what the engine says of it and by what the module has, and by nothing else.
    #[test]
    fn refusals_have_their_reasons() {
        let label = "WebAssembly.Module doesn't validate: rethrow doesn't refer to a catch block, in function at index 0";
        assert_eq!(JAVASCRIPTCORE.refuses_for(label, true), Some("wasm/labels-of-legacy-exceptions"));
        assert_eq!(JAVASCRIPTCORE.refuses_for(label, false), None);
        assert_eq!(V8.refuses_for(label, true), None);
        assert_eq!(V8.refuses_for("size 7 is larger than the maximum", false), Some(LIMIT));
        // What each says one above a limit of the JavaScript Interface. V8 has a lower one for memories with 64-bit addresses.
        for (engine, says) in [
            (
                &V8,
                "Compiling function #0 failed: Requested length 10001 for array.new_fixed too large, maximum is 10000 @+27",
            ),
            (&V8, "Compiling function #0 failed: local count too large @+23"),
            (
                &V8,
                "initial table size (10000001 elements) is larger than implementation limit (10000000 elements) @+13",
            ),
            (&SPIDERMONKEY, "at offset 27: too many array.new_fixed elements"),
            (&SPIDERMONKEY, "at offset 26: too many locals"),
            (&SPIDERMONKEY, "at offset 19: maximum memory size too big"),
            (
                &JAVASCRIPTCORE,
                "WebAssembly.Module doesn't parse at byte 4: Function's number of locals is too big 50001 maximum 50000",
            ),
        ] {
            assert_eq!(engine.refuses_for(says, false), Some(LIMIT), "{says}");
        }
        let memory =
            "initial memory size (262145 pages) is larger than implementation limit (262144 pages) @+12";
        assert_eq!(V8.refuses_for(memory, false), Some("wasm/large-memories"));
        assert_eq!(JAVASCRIPTCORE.refuses_for("only by `validate`", true), None);
        assert_eq!(V8.refuses_for("validate throws out of memory", false), None);
    }
}
