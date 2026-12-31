//! How a comparison went, for `cargo xtask measure` (spec 006 FR16): each program that compares says at its end how many cases it had.

use std::collections::BTreeSet;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};

/// Where it says so, from the root of the checkout, where these programs run.
const FILE: &str = "target/compared.json";

/// The page with a line for each thing that somebody does otherwise than the text, and the one whose section for Node has what the pinned Node does so (spec 004 FR26).
const DISAGREEMENTS: &str = "docs/disagreements.md";
const DIFFERENCES: &str = "DIFFERENCES.md";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Compared {
    /// How many cases both sides have answered. One that a side cannot answer yet is none.
    pub cases: usize,
    /// How many of them have another answer, and no line says why.
    pub differ: usize,
    /// How many have another answer for a reason that a line of `docs/disagreements.md` has, or an entry for Node in `DIFFERENCES.md`. They are no agreement, so whoever
    /// says that none differs says this too.
    pub known: usize,
    /// How many reasons these are.
    pub kinds: usize,
    /// How many such reasons the cases stay away from, so that nobody counts how often they would come up: programs that are written for an engine leave out what it is known to do otherwise.
    pub without: usize,
}

impl Compared {
    /// What came of a comparison in the checkout at `root`: its cases, those that nobody has explained, and with the name of each case of `tests/profiles/` that explains
    /// some how many it explains. One that has no line and no entry explains nothing.
    pub fn of<'a>(
        root: &Path,
        (cases, differ): (usize, usize),
        known: impl IntoIterator<Item = (&'a str, usize)>,
    ) -> Result<Compared> {
        let known: Vec<(&str, usize)> = known.into_iter().filter(|(_, count)| *count > 0).collect();
        have_lines(root, known.iter().map(|(name, count)| (*name, format!("{count} cases differ"))))?;
        let kinds = known.iter().map(|(name, _)| name).collect::<BTreeSet<_>>().len();
        let known = known.iter().map(|(_, count)| count).sum();
        Ok(Compared { cases, differ, known, kinds, without: 0 })
    }

    /// The same for cases that leave out what these cases of `tests/profiles/` show. One that has no line and no entry is no reason to.
    pub fn without<'a>(self, root: &Path, names: impl IntoIterator<Item = &'a str>) -> Result<Compared> {
        let names: BTreeSet<&str> = names.into_iter().collect();
        have_lines(
            root,
            names.iter().map(|name| (*name, "programs leave out what an engine does".to_string())),
        )?;
        Ok(Compared { without: names.len(), ..self })
    }

    /// `0 of them differ, 2,230 are known in 3 kinds`: never the one without the other. With what the cases leave out: `, and 24 kinds are left out`.
    pub fn shown(self) -> String {
        let Compared { differ, known, kinds, without, .. } = self;
        let left_out = match without {
            0 => String::new(),
            _ => format!(", and {} kinds are left out", grouped(without)),
        };
        format!(
            "{} of them differ, {} are known in {} kinds{left_out}",
            grouped(differ),
            grouped(known),
            grouped(kinds)
        )
    }

    /// Write it down.
    pub fn say(self) -> Result<()> {
        self.write(Path::new(FILE))
    }

    fn write(self, file: &Path) -> Result<()> {
        std::fs::create_dir_all(file.parent().context("a file is in a directory")?)?;
        std::fs::write(file, serde_json::to_string(&self)?)
            .with_context(|| format!("writing {}", file.display()))
    }

    /// What the comparison says that was started in the checkout at `root` since `forget`.
    pub fn read(root: &Path) -> Result<Compared> {
        let file = root.join(FILE);
        let text = std::fs::read_to_string(&file).with_context(|| {
            format!("reading {}, where a comparison says how many cases it had", file.display())
        })?;
        serde_json::from_str(&text).with_context(|| format!("reading {}", file.display()))
    }

    /// Take away what an earlier one has said.
    pub fn forget(root: &Path) -> Result<()> {
        let file = root.join(FILE);
        if file.exists() {
            std::fs::remove_file(&file).with_context(|| format!("removing {}", file.display()))?;
        }
        Ok(())
    }
}

/// Whether each of these cases of `tests/profiles/` has its line or its entry; an error says what is said of one that has none.
fn have_lines<'a>(root: &Path, names: impl IntoIterator<Item = (&'a str, String)>) -> Result<()> {
    let mut names = names.into_iter().peekable();
    if names.peek().is_none() {
        return Ok(());
    }
    let read =
        |file: &str| std::fs::read_to_string(root.join(file)).with_context(|| format!("reading {file}"));
    let (page, differences) = (read(DISAGREEMENTS)?, read(DIFFERENCES)?);
    let node = of_node(&differences);
    for (name, what) in names {
        let line = format!("| `{name}` |");
        let is_there = page.lines().any(|own| own.starts_with(&line))
            || node.contains(&format!("`tests/profiles/{name}."));
        ensure!(is_there, "{what} as `{name}` says, and neither {DISAGREEMENTS} nor {DIFFERENCES} has it");
    }
    Ok(())
}

/// The section of `DIFFERENCES.md` that has what the pinned Node does otherwise than a standard.
pub fn of_node(differences: &str) -> &str {
    let mut sections = differences.split("\n## ");
    sections.find(|section| section.starts_with("Node\n")).unwrap_or_default()
}

/// A number with a comma between each three digits.
pub fn grouped(number: usize) -> String {
    let digits = number.to_string();
    let mut shown = String::new();
    for (i, digit) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            shown.push(',');
        }
        shown.push(digit);
    }
    shown
}

#[cfg(test)]
mod tests {
    use super::*;

    fn root(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("lean-web-compared-{}-{name}", std::process::id()))
    }

    /// spec 006 FR16: what a comparison says is what is read of it, and nothing of an earlier one is.
    #[test]
    fn a_comparison_says_how_it_went() {
        let root = root("said");
        let compared = Compared { cases: 12, differ: 1, known: 3, kinds: 2, without: 5 };
        compared.write(&root.join(FILE)).unwrap();
        assert_eq!(Compared::read(&root).unwrap(), compared);
        // One that doesn't say how many are known says nothing.
        std::fs::write(root.join(FILE), r#"{"cases":12,"differ":0}"#).unwrap();
        assert!(Compared::read(&root).is_err());
        // Nor does one that leaves something out and does not say of how many kinds.
        std::fs::write(root.join(FILE), r#"{"cases":12,"differ":0,"known":0,"kinds":0}"#).unwrap();
        assert!(Compared::read(&root).is_err());
        Compared::forget(&root).unwrap();
        assert!(Compared::read(&root).is_err());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 006 FR16, spec 004 FR26: a case that differs is known only by a line of `docs/disagreements.md` or an entry for Node in `DIFFERENCES.md`, and stands beside those
    /// that differ.
    #[test]
    fn what_is_known_has_its_line() {
        let root = root("known");
        std::fs::create_dir_all(root.join("docs")).unwrap();
        let page = "| Case | What |\n|---|---|\n| `rfc1/one` | x | y | |\n| `rfc1/two` | x | y | |\n| – | `rfc1/three` | y | |\n";
        std::fs::write(root.join(DISAGREEMENTS), page).unwrap();
        let differences = "# D\n\n## Web\n\n- `tests/profiles/rfc1/four.case`\n\n## Node\n\n- **Tests**: `tests/profiles/rfc2/one.case`.\n\n## More\n\n\
                           - `tests/profiles/rfc2/two.case`\n";
        std::fs::write(root.join(DIFFERENCES), differences).unwrap();
        let of = |known: &[(&'static str, usize)]| Compared::of(&root, (2_000, 0), known.iter().copied());
        let compared = of(&[("rfc1/one", 1_000), ("rfc1/two", 234), ("rfc1/one", 1)]).unwrap();
        assert_eq!(compared, Compared { cases: 2_000, differ: 0, known: 1_235, kinds: 2, without: 0 });
        assert_eq!(compared.shown(), "0 of them differ, 1,235 are known in 2 kinds");
        assert_eq!(of(&[]).unwrap().shown(), "0 of them differ, 0 are known in 0 kinds");
        assert_eq!(
            of(&[("rfc2/one", 3), ("rfc1/one", 4)]).unwrap(),
            Compared { cases: 2_000, differ: 0, known: 7, kinds: 2, without: 0 }
        );
        // What programs leave out has its line, too, and stands beside the others.
        let without = |names: &[&'static str]| of(&[]).unwrap().without(&root, names.iter().copied());
        let left_out = without(&["rfc1/one", "rfc2/one", "rfc1/one"]).unwrap();
        assert_eq!((left_out.without, left_out.kinds), (2, 0));
        assert_eq!(left_out.shown(), "0 of them differ, 0 are known in 0 kinds, and 2 kinds are left out");
        assert_eq!(without(&[]).unwrap(), of(&[]).unwrap());
        let why = without(&["rfc1/one", "rfc1/three"]).unwrap_err().to_string();
        assert!(why.contains("leave out what an engine does as `rfc1/three` says"), "{why}");
        // A line that has no case of its own explains none, and neither does a name that is only in another cell or in another section.
        for without in ["rfc1/three", "rfc1/on", "rfc1/four", "rfc2/two", "rfc2/on", ""] {
            let why = of(&[("rfc1/one", 5), (without, 7)]).unwrap_err().to_string();
            assert!(why.contains(&format!("7 cases differ as `{without}` says")), "{why}");
        }
        assert_eq!(of(&[("rfc1/four", 0)]).unwrap().kinds, 0);
        std::fs::remove_dir_all(&root).unwrap();
    }
}
