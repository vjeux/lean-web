//! How much there is of each form in a text (spec 073 FR2): what a program can read, and what somebody has to write from its sentences.

use std::collections::BTreeMap;

use units::sentences::{Form, Passage};

use crate::text::{Is, Text, Unit};

/// How many sentences some words have.
fn sentences(words: &str) -> usize {
    let mut passage = Passage::default();
    passage.push(words, Form::Prose);
    passage.parts().len()
}

/// What is counted under one heading: the line, and how many.
type Counts = BTreeMap<String, usize>;

fn add(counts: &mut Counts, what: impl Into<String>, many: usize) {
    *counts.entry(what.into()).or_default() += many;
}

/// The counts of a text, as lines for people.
pub fn show(text: &Text) -> String {
    let (mut units, mut forms, mut examples) = (Counts::new(), Counts::new(), Counts::new());
    let mut pages: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    for unit in &text.units {
        add(&mut units, kind(unit), 1);
        let of_page = pages.entry(unit.file.as_str()).or_default();
        for part in &unit.parts {
            let (form, many) = match &part.is {
                Is::Prose => match part.note.as_ref().map(|(kind, _)| kind.as_str()) {
                    None if part.words.starts_with(['-', '*', '+', '#'])
                        || part.words.starts_with(|c: char| c.is_ascii_digit()) =>
                    {
                        ("sentences in items of lists".to_string(), sentences(&part.words))
                    }
                    None => ("sentences in paragraphs".to_string(), sentences(&part.words)),
                    Some(note) => (
                        format!("sentences in blocks [!{}]", note.split('-').next().unwrap_or(note)),
                        sentences(&part.words),
                    ),
                },
                Is::Production(_) => ("productions".to_string(), 1),
                Is::Signs => ("lists of signs".to_string(), 1),
                Is::Table => ("tables, or rows with a name of their own".to_string(), 1),
                Is::Example(example) => {
                    let marks: Vec<&str> = example
                        .marks
                        .iter()
                        .map(|mark| if mark.starts_with('E') { "E…" } else { mark })
                        .collect();
                    add(
                        &mut examples,
                        if marks.is_empty() { "without a mark".to_string() } else { marks.join(", ") },
                        1,
                    );
                    ("examples in Rust".to_string(), 1)
                }
                Is::Shown(_) => ("other things that are shown".to_string(), 1),
            };
            add(&mut forms, form, many);
            of_page.1 += many;
        }
        of_page.0 += 1;
    }
    let total = |counts: &Counts| counts.values().sum::<usize>();
    let mut out = format!("{}: {} units with {} parts\n", text.name, total(&units), total(&forms));
    let mut section = |title: &str, counts: &Counts| {
        out += &format!("\n{title}\n");
        let mut lines: Vec<_> = counts.iter().collect();
        lines.sort_by_key(|(what, many)| (std::cmp::Reverse(**many), what.as_str()));
        lines.iter().for_each(|(what, many)| out += &format!("{many:>7}  {what}\n"));
    };
    section("units by their kind", &units);
    section("parts by their form", &forms);
    section("examples in Rust by their marks", &examples);
    out += "\npages, with their units and parts\n";
    for (page, (units, parts)) in pages {
        out += &format!("{units:>7} {parts:>7}  {page}\n");
    }
    out
}

/// What kind of unit one is, by what the text says of it.
fn kind(unit: &Unit) -> String {
    match (&unit.rubric, unit.is_named) {
        (_, true) if unit.parts.is_empty() => "names of sections".to_string(),
        (Some(rubric), true) => format!("statements under {rubric}"),
        (None, true) => "rules or statements without a rubric".to_string(),
        (Some(rubric), false) => format!("what has no name under {rubric}"),
        (None, false) => "what has only a title".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use crate::{fls, reference};

    /// spec 073 FR1, FR2: units by their kind, and parts by their form, in both texts.
    #[test]
    fn both_texts_are_counted() {
        let page = "r[a]\n# A\n\nr[a.b]\nOne. Two.\n\n> [!NOTE]\n> Three.\n\n- Four.\n\n| A |\n|--|\n\n```rust,compile_fail,E0001\nx\n```\n";
        let shown = super::show(&reference::of(&[("src/a.md".to_string(), page.to_string())]).unwrap());
        for line in [
            "rust-reference: 2 units with 6 parts",
            "      1  names of sections",
            "      1  rules or statements without a rubric",
            "      2  sentences in paragraphs",
            "      1  sentences in items of lists",
            "      1  sentences in blocks [!NOTE]",
            "      1  tables, or rows with a name of their own",
            "      1  compile_fail, E…",
            "      2       6  src/a.md",
        ] {
            assert!(shown.lines().any(|own| own == line), "{line}:\n{shown}");
        }
        let page = ".. rubric:: Undefined Behavior\n\n:dp:`fls_a`\nIt is so.\n\n.. rubric:: Examples\n\n.. code-block:: rust\n\n   x\n";
        let shown = super::show(&fls::of(&[("src/a.rst".to_string(), page.to_string())]).unwrap());
        for line in [
            "      1  statements under Undefined Behavior",
            "      1  what has no name under Examples",
            "      1  without a mark",
        ] {
            assert!(shown.lines().any(|own| own == line), "{line}:\n{shown}");
        }
    }
}
