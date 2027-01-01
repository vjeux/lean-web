//! What the core suite says, and the library does not: its words for each condition, and the module that its scripts import from.
//!
//! The library names the condition that failed. A script has the words of the reference interpreter for it, which compares only how they begin. So a
//! module that is refused for another reason than the script gives is a failure (spec 016 FR12).

/// The module that every script finds under the name `spectest`, as `interpreter/README.md` describes it. Its functions print there, and give nothing back.
pub const BEFORE: &str = r#"
(module $spectest
  (global (export "global_i32") i32 (i32.const 666))
  (global (export "global_i64") i64 (i64.const 666))
  (global (export "global_f32") f32 (f32.const 666.6))
  (global (export "global_f64") f64 (f64.const 666.6))
  (table (export "table") 10 20 funcref)
  (table (export "table64") i64 10 20 funcref)
  (memory (export "memory") 1 2)
  (func (export "print"))
  (func (export "print_i32") (param i32))
  (func (export "print_i64") (param i64))
  (func (export "print_f32") (param f32))
  (func (export "print_f64") (param f64))
  (func (export "print_i32_f32") (param i32 f32))
  (func (export "print_f64_f64") (param f64 f64)))
(register "spectest" $spectest)"#;

/// The conditions whose words are always the same.
const WORDS: &[(&str, &str, &str)] = &[
    ("malformed", "unexpectedEnd", "unexpected end"),
    ("malformed", "sectionEnd", "unexpected end of section or function"),
    ("malformed", "magicHeader", "magic header not detected"),
    ("malformed", "version", "unknown binary version"),
    ("malformed", "integerTooLong", "integer representation too long"),
    ("malformed", "integerTooLarge", "integer too large"),
    ("malformed", "utf8", "malformed UTF-8 encoding"),
    ("malformed", "sectionId", "malformed section id"),
    ("malformed", "sectionSize", "section size mismatch"),
    ("malformed", "contentAfterLastSection", "unexpected content after last section"),
    ("malformed", "lengthOutOfBounds", "length out of bounds"),
    ("malformed", "endExpected", "END opcode expected"),
    ("malformed", "functionAndCode", "function and code section have inconsistent lengths"),
    ("malformed", "dataCountAndData", "data count and data section have inconsistent lengths"),
    ("malformed", "dataCountRequired", "data count section required"),
    ("malformed", "importKind", "malformed import kind"),
    ("malformed", "limitsFlags", "malformed limits flags"),
    ("malformed", "memoryFlags", "malformed memop flags"),
    ("malformed", "mutability", "malformed mutability"),
    ("malformed", "referenceType", "malformed reference type"),
    ("malformed", "tableInitializer", "zero byte expected"),
    ("malformed", "tooManyLocals", "too many locals"),
    ("malformed", "illegalCharacter", "illegal character"),
    ("malformed", "unclosedString", "unclosed string"),
    ("malformed", "controlCharacter", "illegal control character"),
    ("malformed", "illegalEscape", "illegal escape"),
    ("malformed", "codePoint", "malformed UTF-8 codepoint"),
    ("malformed", "unclosedComment", "unclosed comment"),
    ("malformed", "unclosedAnnotation", "unclosed annotation"),
    ("malformed", "emptyAnnotation", "empty annotation id"),
    ("malformed", "emptyId", "empty identifier"),
    ("malformed", "constantRange", "constant out of range"),
    ("malformed", "alignment", "alignment must be a power of two"),
    ("malformed", "laneLiterals", "wrong number of lane literals"),
    ("malformed", "laneIndices", "wrong number of lane indices"),
    ("malformed", "mismatchingLabel", "mismatching label"),
    ("malformed", "inlineType", "inline function type"),
    ("malformed", "starts", "multiple start sections"),
    ("malformed", "sharedId", "identifier not allowed"),
    ("malformed", "legacyBeside", "legacy exception handling"),
    ("invalid", "legacyBeside", "legacy exception handling"),
    ("invalid", "noCatch", "invalid rethrow label"),
    ("invalid", "atomicAlignment", "atomic alignment must be natural"),
    ("invalid", "noMaximum", "shared memory must have maximum"),
    ("trap", "unaligned", "unaligned atomic"),
    ("trap", "unshared", "expected shared memory"),
    ("invalid", "constant", "constant expression required"),
    ("invalid", "alignment", "alignment must not be larger than natural"),
    ("invalid", "offset", "offset out of range"),
    ("invalid", "lane", "invalid lane index"),
    ("invalid", "arity", "invalid result arity"),
    ("invalid", "arrayTypes", "array types do not match"),
    ("invalid", "arrayContent", "array type is not numeric or vector"),
    ("invalid", "supertypes", "multiple supertypes"),
    ("invalid", "minimum", "size minimum must not be greater than maximum"),
    ("invalid", "memorySize", "memory size"),
    ("invalid", "tableSize", "table size"),
    ("invalid", "tagResults", "non-empty tag result type"),
    ("invalid", "start", "start function"),
    ("trap", "unreachable", "unreachable"),
    ("trap", "divideByZero", "integer divide by zero"),
    ("trap", "integerOverflow", "integer overflow"),
    ("trap", "invalidConversion", "invalid conversion to integer"),
    ("trap", "memoryBounds", "out of bounds memory access"),
    ("trap", "tableBounds", "out of bounds table access"),
    ("trap", "arrayBounds", "out of bounds array access"),
    ("trap", "dataBounds", "out of bounds memory access"),
    ("trap", "elemBounds", "out of bounds table access"),
    ("trap", "signature", "indirect call type mismatch"),
    ("trap", "cast", "cast failure"),
    ("trap", "nullFunction", "null function reference"),
    ("trap", "nullReference", "null reference"),
    ("trap", "nullException", "null exception reference"),
    ("trap", "nullI31", "null i31 reference"),
    ("trap", "nullStructure", "null structure reference"),
    ("trap", "nullArray", "null array reference"),
    ("exhausted", "frames", "call stack exhausted"),
    ("unlinkable", "missing", "unknown import"),
    ("unlinkable", "incompatible", "incompatible import type"),
];

/// The words of the reference interpreter for a condition, whose name can have behind it what it is about: `unknown "type" 3`. `at` is how a text
/// goes on from the place where it is wrong, or what an annotation is in.
pub fn words(kind: &str, condition: &str, at: &str) -> Option<String> {
    if let "malformed_custom" | "invalid_custom" = kind {
        let (id, condition) = condition.split_once(' ')?;
        return of_annotation(kind, id, condition, at);
    }
    let (name, about) = condition.split_once(' ').unwrap_or((condition, ""));
    let parts: Vec<&str> = about.split('"').map(str::trim).filter(|part| !part.is_empty()).collect();
    let of = |what: &str| {
        let words = format!("{what} {}", parts.join(" "));
        Some(words.replacen("element segment", "elem segment", 1))
    };
    match (kind, name) {
        // A string that is broken is no identifier and no annotation, so these have none.
        ("malformed", "unclosedString" | "controlCharacter" | "illegalEscape" | "codePoint")
            if at.starts_with("$\"") =>
        {
            return Some("empty identifier".to_string());
        }
        ("malformed", "unclosedString" | "controlCharacter" | "illegalEscape" | "codePoint")
            if at.starts_with("(@\"") =>
        {
            return Some("empty annotation id".to_string());
        }
        // Scripts have two words of their own for the results of calls, so a reader of scripts knows them where a module does not go on with them.
        ("malformed", "reserved") if matches!(parts[..], ["nan:canonical" | "nan:arithmetic"]) => {
            return of("unexpected token");
        }
        ("malformed", "reserved") => return of("unknown operator"),
        ("malformed", "unexpectedToken") => return of("unexpected token"),
        ("malformed", "indexRange") => return Some(format!("i{about} constant out of range")),
        ("malformed", "importAfter") => return of("import after"),
        ("malformed", "duplicate") => {
            return of("duplicate").map(|words| words.replacen("function", "func", 1));
        }
        ("malformed" | "invalid", "unknown") => return of("unknown"),
        ("malformed", "illegalOpcode") => {
            let numbers =
                about.split(|c: char| !c.is_ascii_digit()).filter_map(|digits| digits.parse::<u32>().ok());
            return Some(
                numbers.fold("illegal opcode".to_string(), |words, number| format!("{words} {number:02x}")),
            );
        }
        ("invalid", "operands" | "leftOver") => {
            let (wanted, there) = about.split_once("] [")?;
            let what = if name == "operands" { "instruction" } else { "block" };
            let words = format!("type mismatch: {what} requires {wanted}] but stack has [{there}");
            return Some(words.replace(", ", " "));
        }
        ("invalid", "mismatch") => return Some("type mismatch".to_string()),
        ("invalid", "uninitialized") => return of("uninitialized local"),
        ("invalid", "undeclared") => return of("undeclared function reference"),
        ("invalid", "immutable") => return of("immutable"),
        ("invalid", "forward") => {
            return of("forward use of type").map(|words| format!("{words} in sub type definition"));
        }
        ("invalid", "subtype") => {
            return of("sub type").map(|words| format!("{words} does not match super type"));
        }
        ("invalid", "exported") => return Some("duplicate export name".to_string()),
        ("trap", "undefinedElement") => return of("undefined element"),
        ("trap", "uninitializedElement") => return of("uninitialized element"),
        _ => {}
    }
    WORDS.iter().find(|(of, own, _)| *of == kind && *own == name).map(|(_, _, words)| (*words).to_string())
}

/// The conditions of annotations whose words are always the same, each with the id of the annotation, or `contents` for the bytes of a name section.
const OF_ANNOTATIONS: &[(&str, &str, &str)] = &[
    ("custom", "sectionNameExpected", "@custom annotation: missing section name"),
    ("custom", "utf8", "@custom annotation: malformed UTF-8 encoding"),
    ("custom", "unexpectedToken", "@custom annotation: unexpected token"),
    ("custom", "sectionKind", "@custom annotation: malformed section kind"),
    ("custom", "placement", "@custom annotation: malformed placement"),
    ("custom", "misplacedCustom", "misplaced @custom annotation"),
    ("name", "nameExpected", "@name annotation: string expected"),
    ("name", "unexpectedToken", "@name annotation: unexpected token"),
    ("name", "utf8", "malformed UTF-8 encoding"),
    ("name", "parameterName", "@name annotation: param names not allowed here"),
    ("name", "misplacedName", "misplaced @name annotation"),
    (HINT, "severalHints", "@metadata.code.branch_hint annotation: duplicate annotation"),
    (HINT, "hintOutside", "@metadata.code.branch_hint annotation: not in a function"),
    (HINT, "target", "@metadata.code.branch_hint annotation: invalid target"),
    ("contents", "nameSubsection", "invalid name subsection id"),
    ("contents", "sectionEnd", "unexpected end of name subsection"),
    ("contents", "lengthOutOfBounds", "unexpected end of name section"),
    ("contents", "sectionSize", "name subsection size mismatch"),
    ("contents", "utf8", "malformed UTF-8 encoding"),
];

const HINT: &str = "metadata.code.branch_hint";

/// What each subsection of a name section names, by its number.
const SUBSECTIONS: &[&str] = &[
    "module",
    "function",
    "local",
    "label",
    "type",
    "table",
    "memory",
    "global",
    "elem",
    "data",
    "field",
    "tag",
    "param",
    "tag param",
];

/// The words for an annotation, or for what the contents of a name section say. `within` is the word of the declaration that has the annotation, or
/// the number of the subsection.
fn of_annotation(kind: &str, id: &str, condition: &str, within: &str) -> Option<String> {
    let (name, about) = condition.split_once(' ').unwrap_or((condition, ""));
    let short = |what: &str| match what {
        "element segment" => "elem".to_string(),
        "data segment" => "data".to_string(),
        "parameter" => "param".to_string(),
        what => what.to_string(),
    };
    let parts: Vec<String> =
        about.split('"').map(str::trim).filter(|part| !part.is_empty()).map(short).collect();
    let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
    let of_subsection = || SUBSECTIONS.get(within.parse::<usize>().ok()?);
    Some(match (kind, id, name, &parts[..]) {
        ("malformed_custom", "name", "severalNames", ["module"]) => {
            "@name annotation: multiple module".to_string()
        }
        ("malformed_custom", "name", "severalNames", ["param"]) if within == "tag" => {
            "@name annotation: multiple tag param names".to_string()
        }
        ("malformed_custom", "name", "severalNames", [what]) => {
            format!("@name annotation: multiple {what} names")
        }
        ("malformed_custom", "name", "severalDeclared", [what]) => {
            format!("@name annotation: multiple {what}s declared")
        }
        ("malformed_custom", "contents", "nameTwice", []) => {
            format!("custom @name: duplicate {} name", of_subsection()?)
        }
        ("malformed_custom", "contents", "nameOrder", []) => {
            format!("custom @name: {} names out of order", of_subsection()?)
        }
        ("malformed_custom", "contents", "nameMapTwice", []) => {
            format!("custom @name: duplicate {} name map", of_subsection()?)
        }
        ("malformed_custom", "contents", "nameMapOrder", []) => {
            format!("custom @name: {} name maps out of order", of_subsection()?)
        }
        ("invalid_custom", "contents", "index", [what, x]) => {
            format!("custom @name: invalid {what} index {x}")
        }
        ("invalid_custom", "contents", "inner", [what, y, whose, x]) => {
            format!("custom @name: invalid {what} index {y} for {whose} {x}")
        }
        ("invalid_custom", "contents", "noStructure", [x]) => format!("custom @name: non-struct type {x}"),
        ("invalid_custom", "contents", "noFunctionType", [x]) => {
            format!("custom @name: non-function type {x}")
        }
        _ => {
            let is_invalid = name == "target";
            let (_, _, words) = OF_ANNOTATIONS
                .iter()
                .find(|(of, own, _)| *of == id && *own == name)
                .filter(|_| (kind == "invalid_custom") == is_invalid)?;
            (*words).to_string()
        }
    })
}

#[cfg(test)]
mod tests {
    use super::words;

    /// spec 016 FR12: a condition has one wording in a kind of refusal, with what it is about where a script can say that.
    #[test]
    fn conditions_have_the_words_of_the_suite() {
        let said = |kind: &str, condition: &str, at: &str| words(kind, condition, at).unwrap_or_default();
        for (kind, condition, at, expected) in [
            ("malformed", "unexpectedEnd", "", "unexpected end"),
            ("malformed", "alignment", "align=3", "alignment must be a power of two"),
            ("invalid", "alignment", "", "alignment must not be larger than natural"),
            ("malformed", "illegalOpcode 255 none", "", "illegal opcode ff"),
            ("malformed", "illegalOpcode 253 (some 4)", "", "illegal opcode fd 04"),
            ("malformed", "reserved \"i32.nothing\"", "i32.noth", "unknown operator i32.nothing"),
            ("malformed", "reserved \"nan:canonical\"", "nan:cano", "unexpected token nan:canonical"),
            ("malformed", "controlCharacter", "\"a\t\"", "illegal control character"),
            ("malformed", "controlCharacter", "$\"a\t\"", "empty identifier"),
            ("malformed", "unclosedString", "(@\"a", "empty annotation id"),
            ("malformed", "duplicate \"function\" \"f\"", "", "duplicate func f"),
            ("malformed", "unknown \"element segment\" \"e\"", "", "unknown elem segment e"),
            ("malformed", "duplicate \"element segment\" \"e\"", "", "duplicate elem segment e"),
            ("malformed", "indexRange 32", "", "i32 constant out of range"),
            ("invalid", "unknown \"type\" 3", "", "unknown type 3"),
            (
                "invalid",
                "operands [i32, (ref null func)] []",
                "",
                "type mismatch: instruction requires [i32 (ref null func)] but stack has []",
            ),
            ("invalid", "forward 7", "", "forward use of type 7 in sub type definition"),
            ("trap", "uninitializedElement 2", "", "uninitialized element 2"),
            ("trap", "dataBounds", "", "out of bounds memory access"),
        ] {
            assert_eq!(said(kind, condition, at), expected);
        }
        assert!(words("trap", "alignment", "").is_none() && words("malformed", "nobody", "").is_none());
        // One name has one line.
        for (i, (kind, name, _)) in super::WORDS.iter().enumerate() {
            assert!(!super::WORDS[..i].iter().any(|(of, own, _)| of == kind && own == name), "{kind} {name}");
        }
    }
}
