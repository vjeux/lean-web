//! The Lean modules of the workspace: every `.lean` file under `lean/`, and under that of each sub-project
//! (spec 060 FR3), generated ones included (git ignores those, spec 003 FR8, and every check still applies to
//! them).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};

use crate::cli::Verdict;
use crate::generate::Lacking;
use crate::repo::Repo;
use crate::{deps, generate, layout, lean};

/// One Lean file of the workspace.
#[derive(Clone, Debug)]
pub struct Module {
    /// From the root: `lean/Ecma/Machine/Step.lean`.
    pub path: String,
    /// `Ecma.Machine.Step`.
    pub name: String,
    pub text: String,
}

impl Module {
    pub fn new(path: &str, text: &str) -> Module {
        let inside = layout::inside(path, "lean/").unwrap_or(path);
        let name = inside.strip_suffix(".lean").unwrap_or(inside).replace('/', ".");
        Module { path: path.to_string(), name, text: text.to_string() }
    }

    /// The library it belongs to: the first part of its name.
    pub fn library(&self) -> &str {
        self.name.split('.').next().unwrap_or(&self.name)
    }
}

/// Those of a build of everything, which has no library that is built by its name only (`deps::is_apart`).
pub fn of_a_whole_build(mut modules: Vec<Module>) -> Vec<Module> {
    modules.retain(|module| !deps::is_apart(module.library()));
    modules
}

/// Every module that can be built here, once `write` has run, which writes the generated ones (`generate::write`, or a
/// build). A list made before it leaves them out on a fresh checkout, and a check would pass without
/// having looked at them.
pub fn after(repo: &Repo, write: impl FnOnce(&Repo) -> Result<Verdict>) -> Result<Vec<Module>> {
    ensure!(write(repo)? == Verdict::Pass, "the Lean modules could not be generated and built");
    present(repo)
}

/// Every module but those of libraries that cannot be made here, for they or what they import are made from a text that is not here.
pub fn present(repo: &Repo) -> Result<Vec<Module>> {
    let lacking = generate::lacking(repo)?;
    let mut modules = load(repo)?;
    modules.retain(|module| !lacking.libraries.contains(module.library()));
    Ok(modules)
}

/// The names of those.
pub fn names(repo: &Repo, lacking: &Lacking) -> Result<BTreeSet<String>> {
    let all = load(repo)?.into_iter().filter(|module| !lacking.libraries.contains(module.library()));
    Ok(all.map(|module| module.name).collect())
}

/// Every module there is now, sorted by path.
pub fn load(repo: &Repo) -> Result<Vec<Module>> {
    let mut paths = Vec::new();
    let mut open = vec![repo.path("lean")];
    // What is there and not what the list of sub-projects says, so that nothing hides.
    if repo.path("subprojects").is_dir() {
        for entry in std::fs::read_dir(repo.path("subprojects")).context("reading subprojects")? {
            open.push(entry?.path().join("lean"));
        }
        open.retain(|directory| directory.is_dir());
    }
    while let Some(directory) = open.pop() {
        for entry in
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?
        {
            let path = entry?.path();
            if path.is_dir() {
                open.push(path);
            } else if path.extension().is_some_and(|e| e == "lean") {
                paths.push(path);
            }
        }
    }
    paths.sort();
    let mut modules = Vec::new();
    for path in paths {
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let path = path.strip_prefix(&repo.root)?.to_str().context("a path is not UTF-8")?;
        modules.push(Module::new(path, &text));
    }
    Ok(modules)
}

/// The modules that a change to these ones reaches: they, and each that imports one of them, however indirectly.
/// One that is gone reaches what still imports it.
pub fn reached<'a>(modules: &'a [Module], changed: &[&'a str]) -> BTreeSet<&'a str> {
    let mut importers: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for module in modules {
        for import in lean::header(&module.text).imports {
            importers.entry(import.module.to_string()).or_default().push(&module.name);
        }
    }
    let mut reached = BTreeSet::new();
    let mut open = changed.to_vec();
    while let Some(module) = open.pop() {
        if reached.insert(module) {
            open.extend(importers.get(module).into_iter().flatten());
        }
    }
    reached
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR8, spec 005 FR2, FR3, spec 060 FR3: a check on every module sees the ones that the build writes, on a
    /// checkout that did not have them; and there is nothing to check when the build fails.
    #[test]
    fn modules_are_listed_after_they_are_written() {
        let root = std::env::temp_dir().join(format!("lean-web-modules-{}", std::process::id()));
        let repo = Repo { root };
        std::fs::create_dir_all(repo.path("lean/A/Gen")).unwrap();
        std::fs::create_dir_all(repo.path("subprojects/fonts/lean/Fonts")).unwrap();
        std::fs::create_dir_all(repo.path("subprojects/net/specs")).unwrap();
        std::fs::write(repo.path("lean/A/B.lean"), "").unwrap();
        std::fs::write(repo.path("subprojects/fonts/lean/Fonts/Cmap.lean"), "").unwrap();
        let write = |repo: &Repo| {
            std::fs::write(repo.path("lean/A/Gen/C.lean"), "")?;
            Ok(Verdict::Pass)
        };
        let names: Result<Vec<String>> =
            after(&repo, write).map(|modules| modules.into_iter().map(|m| m.name).collect());
        let failed = after(&repo, |_| Ok(Verdict::Fail));
        std::fs::remove_dir_all(&repo.root).unwrap();
        assert_eq!(names.unwrap(), ["A.B", "A.Gen.C", "Fonts.Cmap"]);
        assert!(failed.is_err());
    }

    /// spec 004 FR10, spec 060 FR3: a change reaches what imports it, across libraries, and nothing else.
    #[test]
    fn changes_reach_what_imports_them() {
        let modules = [
            Module::new("subprojects/unicode/lean/Unicode/Data.lean", "import Std.Data.HashMap\n"),
            Module::new("subprojects/unicode/lean/Unicode/Bidi.lean", "import Unicode.Data\n"),
            Module::new(
                "subprojects/fonts/lean/Fonts/Shape.lean",
                "import Unicode.Bidi\nimport Fonts.Cmap\n",
            ),
            Module::new("subprojects/fonts/lean/Fonts/Cmap.lean", ""),
            Module::new("lean/Ecma/A.lean", "import Ecma.Gone\n"),
        ];
        let reached = |changed: &str| reached(&modules, &[changed]).into_iter().collect::<Vec<_>>().join(" ");
        assert_eq!(reached("Unicode.Data"), "Fonts.Shape Unicode.Bidi Unicode.Data");
        assert_eq!(reached("Fonts.Cmap"), "Fonts.Cmap Fonts.Shape");
        assert_eq!(reached("Ecma.Gone"), "Ecma.A Ecma.Gone");
    }
}
