//! The plain instructions of the text format in the form in which the parser reads them: a row for each production of `Tplaininstr_` by its
//! keyword, with what follows it and the instruction that it is. And the theorems that the rows have all of them and no other.
//!
//! The productions that are abbreviations only say that an index is left out, and are read by hand (`Wasm.Text.Instructions`), as are the few
//! instructions whose operands no other has. `Wasm.Text.Plain` has the forms that the cases of the theorems use, by the kind of a row.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use anyhow::{Context, Result, bail, ensure};

use super::con::{Con, Item};

/// The keywords whose operands are read by hand.
const BY_HAND: &[&str] = &[
    "select",
    "br_table",
    "br_on_cast",
    "br_on_cast_fail",
    "call_indirect",
    "return_call_indirect",
    "ref.null",
    "ref.test",
    "ref.cast",
    "array.new_fixed",
    "i32.const",
    "i64.const",
    "f32.const",
    "f64.const",
    "v128.const",
    "i8x16.shuffle",
];

/// The conditions of an instruction that name what is read. They have to be unfolded to see that they hold for every value.
const OF_OPERANDS: &str = "Instr.";

/// The spaces of indices that a production names, as `Tfuncidx_` does.
fn space(premise: &str) -> Option<&str> {
    let grammar = premise.strip_prefix("Spec.T")?.split(' ').next()?;
    grammar.strip_suffix('_').filter(|name| name.ends_with("idx"))
}

/// The keyword of a production, and the instruction that it is, which ends its conclusion.
fn conclusion(con: &Con) -> Result<(&str, &str)> {
    let rest = con.conclusion.split_once("[\"").context("no keyword")?.1;
    let (keyword, rest) = rest.split_once('"').context("a keyword without its end")?;
    let at = rest.find(" (Instr.").or_else(|| rest.find(" Instr.")).context("no instruction")?;
    Ok((keyword, rest[at + 1..].trim()))
}

/// A term with a proof where its name stands.
fn put(term: &str, name: &str, proof: &str) -> String {
    let is_letter = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = term;
    while let Some(at) = rest.find(is_letter) {
        out += &rest[..at];
        let word = &rest[at..];
        let end = word.find(|c| !is_letter(c)).unwrap_or(word.len());
        out += if &word[..end] == name { proof } else { &word[..end] };
        rest = &word[end..];
    }
    out + rest
}

/// The row of a production, or none if it is read by hand.
pub fn row(con: &Con) -> Result<Option<String>> {
    let (keyword, instruction) = conclusion(con)?;
    if BY_HAND.contains(&keyword) {
        return Ok(None);
    }
    let mut instruction = instruction.to_string();
    let mut operands: Vec<(String, &str)> = vec![];
    for item in &con.items {
        match item {
            Item::Binder(..) => {}
            Item::Proof(name, prop) => {
                let unfolded = prop.split(' ').next().filter(|name| name.starts_with(OF_OPERANDS));
                let by = unfolded.map(|name| format!("unfold {name}; ")).unwrap_or_default();
                instruction = put(&instruction, name, &format!("(by {by}decide +kernel)"));
            }
            Item::Premise(premise) => {
                let variable = premise.rsplit(' ').next().context("an empty premise")?;
                let kind = if let Some(space) = space(premise) {
                    format!(".{space}")
                } else if let Some(rest) = premise.strip_prefix("Spec.Tmemarg_ ") {
                    format!("(.memarg {})", rest.split(' ').next().unwrap_or_default())
                } else if premise.starts_with("Spec.Tlaneidx ") {
                    ".lane".to_string()
                } else if premise.starts_with("Spec.Tfieldidx__ ") {
                    ".field".to_string()
                } else {
                    bail!("an operand that no row has: {premise}")
                };
                operands.push((kind, variable));
            }
        }
    }
    let kinds: Vec<&str> = operands.iter().map(|(kind, _)| kind.as_str()).collect();
    let variables: String = operands.iter().map(|(_, variable)| format!(" {variable}")).collect();
    let row = match kinds.as_slice() {
        [] => format!(".alone ({instruction})"),
        [".lane"] => format!(".lane fun{variables} => {instruction}"),
        [first, ".field"] if *first == ".typeidx" => format!(".field fun{variables} => {instruction}"),
        [_, memarg, ".lane"] => {
            let natural = memarg.trim_matches(['(', ')']).trim_start_matches(".memarg ");
            format!(".memoryLane {natural} fun{variables} => {instruction}")
        }
        [_, memarg] if memarg.starts_with("(.memarg") => {
            let natural = memarg.trim_matches(['(', ')']).trim_start_matches(".memarg ");
            format!(".memory {natural} fun{variables} => {instruction}")
        }
        [one] => format!(".index {one} fun{variables} => {instruction}"),
        [one, two] => format!(".indices {one} {two} fun{variables} => {instruction}"),
        _ => bail!("{} operands", kinds.len()),
    };
    Ok(Some(format!("  (\"{keyword}\", {row})")))
}

/// The module with the rows of these productions, which are all of `Tplaininstr_` but its abbreviations, and with every word of the grammars: "only those
/// tokens are defined to be keywords that occur as a terminal symbol in literal form" (`text/lexical.rst`).
pub fn module(cons: &[Con], words: &BTreeSet<String>) -> Result<String> {
    let mut rows = vec![];
    let mut by_hand = vec![];
    for con in cons {
        match row(con).with_context(|| con.name.clone())? {
            Some(row) => rows.push(row),
            None => by_hand.push(conclusion(con)?.0),
        }
    }
    by_hand.dedup();
    for keyword in BY_HAND {
        ensure!(by_hand.contains(keyword), "no production has the keyword {keyword}");
    }
    let mut out = String::from(
        "import Wasm.Text.Operands\n\n/-!\nThe plain instructions of the text format, by their keyword: what follows it, and which instruction it is.\nGenerated from the productions of `Tplaininstr_` in the WebAssembly specification. Do not edit.\n-/\n\nset_option maxRecDepth 8000\nset_option linter.unusedVariables false\n\nnamespace Wasm.Text\n\n",
    );
    let parts: Vec<&[String]> = rows.chunks(IN_ONE).collect();
    for (i, part) in parts.iter().enumerate() {
        writeln!(out, "def rows_{i} : List (String × Row) := [\n{}]\n", part.join(",\n"))?;
    }
    let all = (0..parts.len()).map(|i| format!("rows_{i}")).collect::<Vec<_>>().join(" ++ ");
    let words: Vec<String> = words
        .iter()
        .filter(|word| word.starts_with(|c: char| c.is_ascii_lowercase()))
        .map(|word| format!("\"{word}\""))
        .collect();
    let quoted: Vec<String> = by_hand.iter().map(|keyword| format!("\"{keyword}\"")).collect();
    writeln!(
        out,
        "/-- The keywords of plain instructions with their operands. -/\ndef plainRows : List (String × Row) := {all}\n\n/-- The keywords whose operands are read by hand. -/\ndef keywordsByHand : List String := [{}]\n\n/-- Every word that stands in a grammar. -/\ndef keywords : List String := [\n  {}]\n\nend Wasm.Text",
        quoted.join(", "),
        words.chunks(12).map(|line| line.join(", ")).collect::<Vec<_>>().join(",\n  ")
    )?;
    Ok(out)
}

/// What a production has behind its keyword, by the constructor of its row, or nothing where it is read by hand.
fn kind(con: &Con) -> Result<Option<String>> {
    let Some(row) = row(con)? else { return Ok(None) };
    let kind = row.split_once(", .").context("a row")?.1;
    Ok(Some(kind.split(' ').next().unwrap_or_default().to_string()))
}

/// The names of the premises of a production in a case, behind a hole for each proof that it takes.
fn arguments(con: &Con) -> String {
    let proofs = con.items.iter().filter(|item| matches!(item, Item::Proof(..))).count();
    let premises = con.items.iter().filter(|item| matches!(item, Item::Premise(..))).count();
    " _".repeat(proofs) + &(1..=premises).map(|i| format!(" g_{i}")).collect::<String>()
}

/// The constructor with the proofs that it takes.
fn constructor(con: &Con) -> String {
    let proof = |item: &Item| match item {
        Item::Proof(_, prop) => {
            Some(match prop.split(' ').next().filter(|name| name.starts_with(OF_OPERANDS)) {
                Some(name) => format!(" (by unfold {name}; decide +kernel)"),
                None => " (by decide +kernel)".to_string(),
            })
        }
        _ => None,
    };
    let proofs: String = con.items.iter().filter_map(proof).collect();
    if proofs.is_empty() { format!(".{}", con.name) } else { format!("(.{}{proofs})", con.name) }
}

/// How many rows one list of them has: the compiler doesn't take all at once.
const IN_ONE: usize = 100;

/// The module with the theorems that the rows, and what is read by hand, have every plain instruction of the grammar and no other, by cases.
pub fn complete(cons: &[Con], abbreviations: &[Con]) -> Result<String> {
    let short =
        |keyword: &str| abbreviations.iter().find(|con| first_word(con).is_ok_and(|own| own == keyword));
    let (mut sound, mut cases) = (vec![], vec![]);
    let mut places = std::collections::BTreeMap::new();
    for con in cons {
        let (keyword, _) = conclusion(con)?;
        let all = arguments(con);
        let Some(kind) = kind(con).with_context(|| con.name.clone())? else {
            cases.push(format!(
                "  | {}{all} => exact .hand (hand_{}{})",
                con.name,
                con.name,
                all.replace(" _", "")
            ));
            continue;
        };
        let place = format!("(in_{} {} rfl)", sound.len() / IN_ONE, sound.len() % IN_ONE);
        cases.push(format!("  | {}{all} => exact .row {place} (.{kind}{})", con.name, all.replace(" _", "")));
        places.insert(keyword, (place, kind.clone()));
        let own = constructor(con);
        let other = short(keyword).map(|con| format!(".{}", con.name));
        sound.push(match (kind.as_str(), other) {
            ("index", Some(other)) => format!("(.index_or_none {own} {other})"),
            ("indices", Some(other)) if con.name.ends_with("_COPY") => format!("(.copy {own} {other})"),
            ("indices", Some(other)) => format!("(.init (by decide) {own} {other})"),
            ("memory" | "memoryLane", Some(other)) => format!("(.{kind} {own} {other})"),
            ("index" | "indices", None) => format!("(.{kind} rfl {own})"),
            (_, None) => format!("(.{kind} {own})"),
            (_, Some(other)) => bail!("{other} is no abbreviation of an index"),
        });
    }
    for con in abbreviations {
        let all = arguments(con);
        let (before, _) = all.rsplit_once(' ').context("an abbreviation without what it stands for")?;
        let Some((place, kind)) = places.get(first_word(con)?) else {
            cases.push(format!("  | {}{all} ih => exact .hand (hand_{}{before} ih)", con.name, con.name));
            continue;
        };
        let by = match kind.as_str() {
            "index" => format!("without_index {place} rfl ih"),
            "indices" if con.name.ends_with("_copy") => format!("without_indices {place} rfl ih"),
            "indices" => format!("without_first {place} rfl (by decide){before} ih"),
            "memory" => format!("without_memory {place} ih"),
            "memoryLane" => format!("without_memory_lane {place}{before} ih"),
            _ => bail!("{} is no abbreviation of an index", con.name),
        };
        cases.push(format!("  | {}{all} ih => exact {by}", con.name));
    }
    let mut out = String::from(
        "import Wasm.Text.Plain\n\n/-!\nThe plain instructions of the grammar are those of the rows and those that are read by hand.\nGenerated from the productions of `Tplaininstr_` in the WebAssembly specification. Do not edit.\n-/\n\nset_option maxRecDepth 8000\nset_option linter.unusedVariables false\n\nnamespace Wasm.Text\n\nvariable {I : IdCtxt}\n\n",
    );
    let parts: Vec<&[String]> = sound.chunks(IN_ONE).collect();
    for (i, part) in parts.iter().enumerate() {
        writeln!(
            out,
            "theorem in_{i} {{w : String}} {{row : Row}} (k : Nat) (h : rows_{i}[k]? = some (w, row)) : rowOf[w]? = some row := by\n  have := List.mem_of_getElem? h\n  exact row_of (by unfold plainRows; simp [this])\n\ntheorem sound_{i} : AllSound I rows_{i} :=\n  .cons {} .nil{}\n",
            part.join(" (\n  .cons "),
            ")".repeat(part.len() - 1)
        )?;
    }
    let all: String = (1..parts.len()).map(|i| format!(".append sound_{i}")).collect::<Vec<_>>().join(" |>");
    writeln!(
        out,
        "/-- spec 016 FR2: what the rows have, the grammar derives. -/\ntheorem rows_sound : AllSound I plainRows := by\n  unfold plainRows; exact sound_0 |>{all}\n\n/-- spec 016 FR2: and every plain instruction of the grammar has a row, or is read by hand. -/\ntheorem plain_found {{us : List String}} {{v : Instr}} (g : Spec.Tplaininstr_ I us v) : Found I us v := by\n  induction g with\n{}\n\nend Wasm.Text",
        cases.join("\n")
    )?;
    Ok(out)
}

/// The keyword of an abbreviation, which its conclusion begins with.
fn first_word(con: &Con) -> Result<&str> {
    let rest = con.conclusion.split_once("[\"").context("no keyword")?.1;
    Ok(rest.split_once('"').context("a keyword without its end")?.0)
}
