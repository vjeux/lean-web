//! The map of spec 006: every subsystem, its specs, who works on it, and the milestone that is its checkpoint (spec 006 FR13).

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, ensure};

use crate::tree::Tree;

/// Where the map is.
pub const SPEC: &str = "specs/006-milestones-and-lanes/spec.md";

/// A row of the map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub subsystem: String,
    pub specs: BTreeSet<u16>,
    pub agent: String,
    pub checkpoint: String,
}

/// Every row, in the order of the map.
pub fn rows(tree: &Tree) -> Result<Vec<Row>> {
    let text = tree.files.get(SPEC).with_context(|| format!("no {SPEC}"))?;
    let section = text.split("\n## The map\n").nth(1).with_context(|| format!("{SPEC} has no map"))?;
    let section = section.split("\n## ").next().unwrap_or_default();
    let cells = |line: &str| -> Vec<String> {
        line.trim().trim_matches('|').split('|').map(|cell| cell.trim().to_string()).collect()
    };
    let mut lines = section.lines().filter(|line| line.starts_with('|'));
    let head = lines.next().map(cells).unwrap_or_default();
    ensure!(
        head == ["Subsystem", "Specs", "Agent now", "Checkpoint"],
        "the map of {SPEC} has another head: {head:?}"
    );
    let mut rows: Vec<Row> = Vec::new();
    for line in lines.skip(1) {
        let cells = cells(line);
        let [subsystem, specs, agent, checkpoint] = &cells[..] else {
            anyhow::bail!("the map of {SPEC}: `{line}` has not four cells");
        };
        let specs = numbers(specs);
        ensure!(!specs.is_empty(), "the map of {SPEC}: {subsystem} has no spec");
        ensure!(
            rows.iter().all(|row| row.subsystem != *subsystem),
            "the map of {SPEC} has {subsystem} twice"
        );
        rows.push(Row {
            subsystem: subsystem.clone(),
            specs,
            agent: agent.clone(),
            checkpoint: checkpoint.clone(),
        });
    }
    ensure!(!rows.is_empty(), "the map of {SPEC} is empty");
    Ok(rows)
}

/// The specs that a cell names, `016`, `010–015` or `010 FR10, 013 (…)`: every number of three digits, and those between two with a
/// dash.
fn numbers(cell: &str) -> BTreeSet<u16> {
    let characters: Vec<char> = cell.chars().collect();
    let mut found = BTreeSet::new();
    let mut last: Option<(u16, usize)> = None;
    let mut at = 0;
    while at < characters.len() {
        let digits = characters[at..].iter().take_while(|c| c.is_ascii_digit()).count();
        let is_alone = at == 0 || !characters[at - 1].is_alphanumeric();
        if digits == 3 && is_alone {
            let number: u16 = characters[at..at + 3].iter().collect::<String>().parse().unwrap_or_default();
            match last {
                Some((from, end)) if characters[end..at] == ['–'] => found.extend(from..=number),
                _ => drop(found.insert(number).then_some(())),
            }
            last = Some((number, at + 3));
        }
        at += digits.max(1);
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Repo;

    /// spec 006 FR13: the map is read as it stands, with ranges of specs and what is said beside them.
    #[test]
    fn the_map_is_read() {
        let map = |rows: &str| {
            let text = format!(
                "# x\n\n## The map\n\nWho does what.\n\n| Subsystem | Specs | Agent now | Checkpoint |\n|---|---|---|---|\n{rows}\n## Requirements\n\n| A | 011 | b | M1 |\n"
            );
            super::rows(&Tree::of(&[(SPEC, &text)]))
        };
        let rows = map("| ECMA-262 | 010–015 | notation | M2 |\n| Temporal | 010 FR10, 013 (with 017) | queue, 2nd | M2 |\n").unwrap();
        assert_eq!(rows[0].specs, (10..=15).collect());
        assert_eq!(rows[1].specs, [10, 13, 17].into());
        assert_eq!(
            (rows.len(), rows[1].subsystem.as_str(), rows[1].agent.as_str()),
            (2, "Temporal", "queue, 2nd")
        );
        for wrong in [
            "",
            "| A | none | b | M1 |\n",
            "| A | 010 | b |\n",
            "| A | 010 | b | M1 |\n| A | 011 | b | M1 |\n",
        ] {
            assert!(map(wrong).is_err(), "{wrong}");
        }
        // The one that is committed: every spec that it names is there.
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let specs = crate::specs::read(&tree).0;
        let rows = super::rows(&tree).unwrap();
        assert!(rows.len() > 20);
        // Or its row says that it is to be written.
        for number in rows.iter().flat_map(|row| &row.specs).filter(|number| !specs.contains_key(number)) {
            assert!(
                tree.files[SPEC].contains(&format!("| {number:03}, to be written |")),
                "spec {number:03}"
            );
        }
    }
}
