//! Corrections of the grammar: rules that do not say what the text means (spec 067 FR17, spec 002 FR1).
//!
//! The page is read as it is. The generated Lean is from the grammar with these changes. Each has a name, a page in `docs/spec-issues/`
//! and an entry in `DIFFERENCES.md`:
//!
//! ```text
//! correction wgsl-depth-mode
//!   rule
//!     builtin_attr :
//!     '@' 'builtin' '(' builtin_value_name ',' ? ')'
//!   becomes
//!     builtin_attr :
//!     '@' 'builtin' '(' builtin_value_name ( ',' depth_mode_name ) ? ')'
//!
//!     depth_mode_name :
//!     ident_pattern_token
//! ```
//!
//! What stands under `rule` is a whole rule of the text, so a correction that no longer fits a new version stops the generator.

use anyhow::{Context as _, Result, bail, ensure};

use crate::grammar::Rule;

#[derive(Debug)]
pub struct Correction {
    pub name: String,
    written: Rule,
    becomes: Vec<Rule>,
}

/// The corrections in a file. Lines that start with `#` say something to the reader.
pub fn read(text: &str) -> Result<Vec<Correction>> {
    let mut out: Vec<Correction> = Vec::new();
    let text = text.lines().filter(|line| !line.starts_with('#')).collect::<Vec<_>>().join("\n");
    let mut parts = text.split("correction ");
    ensure!(
        parts.next().is_some_and(|first| first.trim().is_empty()),
        "something is before the first correction"
    );
    for part in parts {
        let (name, rest) = part.split_once('\n').context("a correction has more than a name")?;
        let read = || -> Result<Correction> {
            let rest = rest.strip_prefix("  rule\n").context("`rule` begins it")?;
            let (written, becomes) = rest.split_once("\n  becomes\n").context("`becomes` is missing")?;
            let becomes =
                becomes.split("\n\n").map(str::trim).filter(|rule| !rule.is_empty()).map(Rule::parse);
            Ok(Correction {
                name: name.to_string(),
                written: Rule::parse(written)?,
                becomes: becomes.collect::<Result<_>>()?,
            })
        };
        let correction = read().with_context(|| format!("in the correction {name}"))?;
        ensure!(!correction.becomes.is_empty(), "nothing becomes of what {name} corrects");
        ensure!(out.iter().all(|other| other.name != name), "two corrections are called {name}");
        out.push(correction);
    }
    Ok(out)
}

/// The rules with their corrections.
pub fn correct(rules: &mut Vec<Rule>, corrections: &[Correction]) -> Result<()> {
    for correction in corrections {
        let Some(place) = rules.iter().position(|rule| *rule == correction.written) else {
            bail!("{} corrects a rule that the text does not have: {}", correction.name, correction.written);
        };
        rules.splice(place..=place, correction.becomes.iter().cloned());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const ONE: &str = "# why\ncorrection a-comma\n  rule\n    list :\n    'a' ( ',' 'a' ) *\n  becomes\n    list :\n    one ',' ?\n    \
        | one ',' list\n\n    one :\n    /[a-z]/\n";

    /// spec 067 FR17: a correction puts other rules in the place of one that the text has, and of no other one.
    #[test]
    fn a_correction_fits_the_text() {
        let corrections = read(ONE).unwrap();
        let mut rules =
            vec![Rule::parse("list : 'a' ( ',' 'a' ) *").unwrap(), Rule::parse("other : list").unwrap()];
        correct(&mut rules, &corrections).unwrap();
        let shown: Vec<String> = rules.iter().map(Rule::to_string).collect();
        assert_eq!(shown, ["list :\none ',' ?\n| one ',' list", "one :\n/[a-z]/", "other :\nlist"]);
        assert!(correct(&mut rules, &corrections).is_err());
        for (from, to) in [
            ("  becomes", "  become"),
            ("  rule", "  rules"),
            ("list :\n    'a'", "list\n    'a'"),
            ("correction a", "a"),
        ] {
            assert!(read(&ONE.replacen(from, to, 1)).is_err(), "{from}");
        }
        assert!(read(&format!("{ONE}{ONE}")).is_err());
    }

    /// The words of every module that somebody has written in a directory and in those below it.
    fn modules_in(directory: &std::path::Path) -> String {
        let entries = std::fs::read_dir(directory).unwrap_or_else(|e| panic!("{}: {e}", directory.display()));
        let paths = entries.map(|entry| entry.expect("the entry reads").path());
        let read = |path: std::path::PathBuf| match path.is_dir() {
            true => modules_in(&path),
            false => std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display())),
        };
        paths.filter(|path| !path.ends_with("Gen")).map(read).collect()
    }

    /// spec 067 FR17, spec 002 FR1: every correction has a page in docs/spec-issues, a row in its list, an entry in DIFFERENCES.md and a
    /// theorem or a test that names it.
    #[test]
    fn wgsl_corrections_have_a_page_and_an_entry() {
        let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let file = |path: &str| {
            std::fs::read_to_string(project.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
        };
        let (list, tests) =
            (file("../../docs/spec-issues/README.md"), file("lean/Shaders/Test/Wgsl/Corrections.lean"));
        let differences = file("../../DIFFERENCES.md");
        let section =
            differences.split("\n## ").find(|section| section.starts_with("WGSL\n")).expect("a section");
        let entries = section.split("(docs/spec-issues/").skip(1).filter_map(|rest| rest.split_once(".md)"));
        let entries: Vec<&str> = entries.map(|(name, _)| name).collect();
        let mut names = Vec::new();
        for version in std::fs::read_dir(project.join("spec-data/wgsl")).expect("there are versions") {
            let path = version.expect("the entry reads").path().join("corrections.txt");
            let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            names.extend(
                read(&text).expect("the corrections read").into_iter().map(|correction| correction.name),
            );
        }
        for name in &names {
            assert!(project.join(format!("../../docs/spec-issues/{name}.md")).is_file(), "no page {name}");
            assert!(list.contains(&format!("\n| [{name}]({name}.md) | ")), "no row for {name}");
            assert!(tests.contains(&format!("(`{name}`)")), "no test names {name}");
        }
        // The others are in Lean: what a profile says, or what every profile does, names its page. What a generator has written says nothing of it.
        let modules = modules_in(&project.join("lean/Shaders/Wgsl"));
        for entry in entries.iter().filter(|entry| !names.iter().any(|name| name == *entry)) {
            assert!(modules.contains(&format!("`docs/spec-issues/{entry}.md`")), "no Lean names {entry}");
            assert!(list.contains(&format!("\n| [{entry}]({entry}.md) | ")), "no row for {entry}");
        }
        assert!(names.iter().all(|name| entries.contains(&name.as_str())), "{entries:?}, {names:?}");
    }
}
