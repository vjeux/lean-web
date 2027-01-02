//! Calls of a library that Node has, once for both sides (spec 021 FR25): a file of ours in C++ with a function `calls` is an addon for the pinned release, which prints what the library answers; and our own reader makes
//! Lean of the same file, as it does of Node's, in which the calls go to what stands in the library's place. A test there holds what it prints to what the release has printed.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use processors::in_parallel;

use crate::clang::Clang;
use crate::functions::owner_of;
use crate::owners::Whose;
use crate::tree::linked::{self, Signature, by_pointer_named};

/// What makes an addon of such a file.
const ADDON: &str = "crates/node-source/tests/addon.cc";

/// The files with calls of OpenSSL, and the one that asks it for its names.
const OPENSSL: &str = "crates/node-source/tests/openssl";
const NAMES: &str = "crates/node-source/tests/openssl/names.cc";

/// Where their tests are.
pub const TESTS: &str = "lean/NodeHost/Calls";

/// Files of ours, each a test, and the name of its module.
const CALLS: &[(&str, &str)] = &[
    ("agreeing", "Agreeing"),
    ("bio", "Bio"),
    ("certificate_edges", "CertificateEdges"),
    ("certificate_keys", "CertificateKeys"),
    ("certificate_names", "CertificateNames"),
    ("certificate_parts", "CertificateParts"),
    ("certificates", "Certificates"),
    ("ciphers", "Ciphers"),
    ("codes", "Codes"),
    ("curve_keys", "CurveKeys"),
    ("curve_signing", "CurveSigning"),
    ("curves", "Curves"),
    ("derivations", "Derivations"),
    ("digests", "Digests"),
    ("errors", "Errors"),
    ("field_keys", "FieldKeys"),
    ("keys", "Keys"),
    ("lattice_keys", "LatticeKeys"),
    ("hash_keys", "HashKeys"),
    ("lattice_signing", "LatticeSigning"),
    ("hash_signing", "HashSigning"),
    ("making", "Making"),
    ("making_fields", "MakingFields"),
    ("memory", "Memory"),
    ("numbers", "Numbers"),
    ("odd_keys", "OddKeys"),
    ("pem", "Pem"),
    ("signing", "Signing"),
];

/// The functions of the file that the library calls back, by their types, and who asks for them in Lean (`NodeHost.Asked`).
const CALLED_BACK: &[(Signature, &str)] = &[
    ((&[], "Unit"), "run"),
    ((&["Ptr"], "Unit"), "finish"),
    ((&["Ptr"], "Int32"), "choose"),
    ((&["Ptr", "Ptr"], "Int32"), "compare"),
    ((&["Ptr", "Ptr"], "Unit"), "each"),
    ((&["Ptr", "Ptr", "Ptr", "Ptr"], "Unit"), "eachByName"),
    ((&["Ptr", "UInt64", "Ptr"], "Int32"), "line"),
    ((&["Ptr", "Ptr", "Int32"], "Int32"), "bytes"),
    ((&["Ptr", "Int32", "Int64", "Ptr"], "Int64"), "control"),
    ((&["Ptr", "Int32", "Int32", "Ptr"], "Int32"), "password"),
    ((&["Int32", "Int32", "Ptr"], "Int32"), "progress"),
];

/// The program of the release in the directory of its library and its tests.
pub fn program(node: &Path) -> Result<PathBuf> {
    let release = node.join("release");
    for entry in std::fs::read_dir(&release).with_context(|| format!("reading {}", release.display()))? {
        let program = entry?.path().join("bin/node");
        if program.is_file() {
            return Ok(program);
        }
    }
    bail!("no program in {}", release.display())
}

/// The headers that the release brings.
fn headers(node: &Path) -> Result<PathBuf> {
    Ok(program(node)?.parent().context("a program in a directory")?.join("../include/node"))
}

/// What an addon prints in the release: of a file that is one by itself, or of one that has nothing but `calls`.
pub fn of_release(clang: &Clang, node: &Path, file: &str) -> Result<String> {
    let text = std::fs::read_to_string(file).with_context(|| format!("reading {file}"))?;
    let calls = (!text.contains("NODE_MODULE_INIT")).then(|| Path::new(file));
    let own = if calls.is_some() { ADDON } else { file };
    let addon = clang.addon(Path::new(own), calls, &headers(node)?)?;
    let script = format!("require({:?}).run()", addon.display().to_string());
    // No variable says anything to the library, and a file that the calls write is beside the addon.
    let program = program(node)?.canonicalize()?;
    let scratch = addon.parent().context("an addon in a directory")?;
    let output = Command::new(program).env_clear().current_dir(scratch).args(["-e", &script]).output()?;
    if !output.status.success() {
        let said = String::from_utf8_lossy(&output.stdout);
        let last: Vec<&str> = said.lines().rev().take(9).collect();
        let last: Vec<String> = last.iter().rev().map(|line| format!("\n{line}")).collect();
        bail!(
            "{file}: {}: {} behind{}",
            output.status,
            String::from_utf8_lossy(&output.stderr),
            last.concat()
        );
    }
    String::from_utf8(output.stdout).with_context(|| format!("{file} prints no UTF-8"))
}

/// The tests, by their paths in `TESTS`.
pub fn tests(clang: &Clang, node: &Path) -> Result<generated::Files> {
    let of_c = clang.names_of_c()?;
    let called_back: Vec<Signature> = CALLED_BACK.iter().map(|(of, _)| *of).collect();
    let one = |(name, title): &(&str, &str)| -> Result<(String, String)> {
        let file = format!("{OPENSSL}/{name}.cc");
        let said = of_release(clang, node, &file)?;
        let tree = clang.tree_of_ours(Path::new(&file), &headers(node)?)?;
        let part =
            linked::part(tree, &file, None, &BTreeSet::new()).with_context(|| format!("reading {file}"))?;
        if let Some((of, why)) = part.refused.iter().next() {
            bail!("{file}: `{of}` is not read whole: {why}");
        }
        let owner = |name: &str| match owner_of(name, &of_c) {
            Some("C's library") => Ok(Whose::Of("c".to_string())),
            Some("OpenSSL") => Ok(Whose::Of("openssl".to_string())),
            other => bail!("{file} calls `{name}`, of {}", other.unwrap_or("nobody")),
        };
        let whole = linked::link(vec![part], owner, &called_back, &[])?;
        let by_text = by_text(Path::new(&format!("{OPENSSL}/{name}.text")))?;
        Ok((format!("{title}Test.lean"), module(&file, title, whole, &said, &by_text)?))
    };
    let mut out: generated::Files = in_parallel(CALLS, one).into_iter().collect::<Result<_>>()?;
    out.insert("NamesTest.lean".to_string(), names(&of_release(clang, node, NAMES)?)?);
    Ok(out)
}

/// The test of what the library says of itself: the lines of the release, which `NodeHost.Openssl.Lines` has from the library's own files.
fn names(said: &str) -> Result<String> {
    let lines: Vec<String> = said.lines().map(quoted).collect();
    ensure!(!lines.is_empty(), "{NAMES} says nothing");
    // Lean takes much longer for one large literal.
    let parts: Vec<String> = lines
        .chunks(100)
        .enumerate()
        .map(|(i, part)| format!("def wanted{i} : List String := [\n  {}]\n", part.join(",\n  ")))
        .collect();
    let all: Vec<String> = (0..parts.len()).map(|i| format!("wanted{i}")).collect();
    Ok(format!(
        "import NodeHost.Openssl.Lines\n\n/-! What `{NAMES}` prints in the pinned release, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/\n\nset_option linter.all false\n\nnamespace NodeHost.Calls.NamesTest\n\n{}\n/-- spec 021 FR25: what OpenSSL's own files say here of its objects, its algorithms, its errors and its curves is what the release says of itself. -/\ndef are_as_released : Bool := NodeHost.Openssl.Lines.differ ({}) == []\n\n#guard are_as_released\n\nend NodeHost.Calls.NamesTest\n",
        parts.join("\n"),
        all.join(" ++ ")
    ))
}

/// A text as Lean writes it.
pub fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            '\t' => out += "\\t",
            '\r' => out += "\\r",
            c if c < ' ' || c == '\x7F' => out += &format!("\\x{:02x}", u32::from(c)),
            c => out.push(c),
        }
    }
    out + "\""
}

/// The lines that a text gives for some calls where the release can give others, `<number of the line> |<the line as it is printed>`, which is empty or begins with a space or not; no file, none.
fn by_text(path: &Path) -> Result<Vec<(usize, String)>> {
    if !path.exists() {
        return Ok(Vec::new());
    }
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let lines = text.lines().filter(|line| !line.is_empty() && !line.starts_with('#'));
    let all: Vec<(usize, String)> = lines
        .map(|line| {
            let (number, own) = line.split_once(" |").with_context(|| format!("`{line}` has no ` |`"))?;
            Ok((
                number.parse().with_context(|| format!("`{number}` is no number of a line"))?,
                own.to_string(),
            ))
        })
        .collect::<Result<_>>()?;
    // They stand by the sentences that they are for, so in any order.
    let numbers: BTreeSet<usize> = all.iter().map(|(number, _)| *number).collect();
    ensure!(numbers.len() == all.len(), "{}: a line twice", path.display());
    Ok(all)
}

/// One test: the file in Lean, whom it calls, what of it is called back, what the release has printed, and what a text gives instead.
fn module(
    file: &str,
    title: &str,
    whole: linked::Whole,
    said: &str,
    by_text: &[(usize, String)],
) -> Result<String> {
    let space = format!("NodeHost.Calls.{title}Test");
    let mut others = String::new();
    for whose in ["c", "openssl", linked::GIVEN] {
        let own = whole.outside.iter().filter(|((of, _), _)| of == whose);
        let fields: Vec<String> = own
            .map(|((_, name), of)| match whose {
                // A pointer leads to nobody else's function here.
                linked::GIVEN => {
                    format!(
                        "{name} := fun{} => missing \"a function of others\"",
                        " _".repeat(of.types.len())
                    )
                }
                _ => format!("{name} := {whose}.{name}"),
            })
            .collect();
        if !fields.is_empty() {
            others += &format!("  {whose} := {{\n    {} }}\n", fields.join("\n    "));
        }
    }
    let back: Vec<String> = CALLED_BACK
        .iter()
        .map(|((types, ret), field)| format!("{field} := through.{}", by_pointer_named(types, ret)))
        .collect();
    let calls = whole.call("_Z5callsv").with_context(|| format!("{file} has no function `calls`"))?;
    let text = whole.text()?;
    let lines: Vec<String> = said.lines().map(|line| format!("  {}", quoted(line))).collect();
    ensure!(!lines.is_empty(), "{file} says nothing");
    for (number, _) in by_text {
        ensure!(
            (1..=lines.len()).contains(number),
            "{file} prints {} lines, and no line {number}",
            lines.len()
        );
    }
    let printed = if by_text.is_empty() {
        format!(
            "/-- What the release prints. -/\ndef wanted : List String := [\n{}]\n\n/-- spec 021 FR25: what the same calls print here is what they print in the release. -/",
            lines.join(",\n")
        )
    } else {
        let own: Vec<String> =
            by_text.iter().map(|(number, line)| format!("  ({number}, {})", quoted(line))).collect();
        format!(
            "/-- What the release prints. -/\ndef released : List String := [\n{}]\n\n/-- What a text gives for some calls, by the number of the line that they print (`{}`). -/\ndef by_text : List (Nat × String) := [\n{}]\n\ndef wanted : List String := released.mapIdx fun i line => (by_text.lookup (i + 1)).getD line\n\n/-- spec 021 FR25: what the same calls print here is what they print in the release, but for the lines that a text gives otherwise (DEC-15). -/",
            lines.join(",\n"),
            file.replace(".cc", ".text"),
            own.join(",\n")
        )
    };
    Ok(format!(
        "import NodeHost.Printed\n\n/-! `{file}` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/\n\nset_option linter.all false\nset_option maxRecDepth 100000\n\nnamespace {space}\n\nopen Node.Cpp\n\nsection\nvariable [Surroundings]\n\n{}\n\n/-- Whom it calls. -/\ndef others (c : NodeProgram.Gen.OutsideC) (openssl : NodeProgram.Gen.OutsideOpenssl) : Outside where\n{others}\nend\n\n/-- What of it is called back. -/\ndef back (c : NodeProgram.Gen.OutsideC) (openssl : NodeProgram.Gen.OutsideOpenssl) : Asked :=\n  let through := through (others c openssl)\n  {{ nobody with\n    {} }}\n\n{printed}\ndef are_as_released : Bool := (printed variables back fun c openssl => do\n  let outside := others c openssl\n  let through := through outside\n  begin_ outside\n  {calls}) == wanted\n\n#guard are_as_released\n\nend {space}\n",
        text.trim_end(),
        back.join("\n    "),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR25: what the release prints is in a test as it is, whatever characters it has.
    #[test]
    fn a_text_is_one_of_lean() {
        assert_eq!(quoted("a\t\"b\\\" \u{b}\u{7f}é\r"), "\"a\\t\\\"b\\\\\\\" \\x0b\\x7fé\\r\"");
    }
}
