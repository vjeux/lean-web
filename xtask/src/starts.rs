//! What a program in Lean does before anybody asks it something (spec 004 FR10). A definition without arguments is computed by every program whose modules have it, when that starts, whether anybody needs it
//! or not. On Jan 1 2027 a test of animated paths was such a one: `lean-web-operations` worked 13 s before it read its first request, with 900 MB, and a landing starts it once for each of 77 processors;
//! the same had happened to `lean-web-locales` hours before. Nothing that a program says is wrong by that, so no test sees it.
//!
//! So whoever builds a program of ours for others starts it once with nothing to read, and refuses it when it works for longer than `MOST`.

use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};

use crate::processes;
use crate::repo::Repo;
use crate::tree::{Finding, Tree};

/// The most that a processor may work for a program that is asked nothing. What reads the tables of all interfaces takes 0.8 s.
const MOST: Duration = Duration::from_secs(2);

/// For how long one is looked at that does not end.
const LONGEST: Duration = Duration::from_secs(60);

/// Start each of these executables of the lakefile, one after the other, and say which of them work too long before they read anything.
pub fn check(repo: &Repo, names: &[&str]) -> Result<Vec<Finding>> {
    let all = programs_in(&Tree::load(repo)?)?;
    let mut findings = Vec::new();
    for name in names.iter().filter(|name| all.iter().any(|own| own == *name)) {
        let took = work_of(repo.command(&repo.path(".lake/build/bin").join(name).to_string_lossy()))?;
        findings.extend(finding(name, took));
    }
    Ok(findings)
}

fn finding(name: &str, took: Duration) -> Option<Finding> {
    let message = format!(
        "`{name}` works for {:.1} s before it reads its first request, and every runner of a suite does that again: a definition without arguments in one of its modules is computed when it starts. Give it an argument, \
         `(_ : Unit)`, or make less of it; `gdb -p` shows which it is, as `_init_…`",
        took.as_secs_f64()
    );
    (took > MOST).then(|| Finding::new("lakefile.toml", 0, message))
}

/// How long processors work for a program that is given nothing to read, until it ends or is ended, as somebody saw it last before that.
fn work_of(mut command: Command) -> Result<Duration> {
    command.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
    let mut child = command.spawn().with_context(|| format!("starting {command:?}"))?;
    let (started, mut worked) = (Instant::now(), Duration::ZERO);
    while child.try_wait()?.is_none() {
        worked = worked.max(processes::worked(child.id()).unwrap_or_default());
        if started.elapsed() > LONGEST {
            child.kill()?;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    Ok(worked)
}

/// The executables that the lakefile has.
fn programs_in(tree: &Tree) -> Result<Vec<String>> {
    let lakefile: toml::Table = tree.files.get("lakefile.toml").context("no lakefile.toml")?.parse()?;
    let all = lakefile.get("lean_exe").and_then(toml::Value::as_array).into_iter().flatten();
    Ok(all.filter_map(|own| Some(own.get("name")?.as_str()?.to_string())).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR10: a program that computes before it reads is told from one that only waits for its input, by what processors do for it and not by the clock.
    #[test]
    fn what_works_before_it_reads_is_found() {
        let of = |script: &str| {
            let mut command = Command::new("sh");
            command.args(["-c", script]);
            work_of(command).unwrap()
        };
        assert!(of("sleep 0.3; read line") < Duration::from_millis(200));
        let busy = of("n=0; while [ $n -lt 300000 ]; do n=$((n+1)); done; read line");
        assert!(busy > Duration::from_millis(50), "{busy:?}");
        assert!(finding("lean-web-x", MOST).is_none());
        let found = finding("lean-web-x", MOST + Duration::from_millis(100)).unwrap();
        assert!(found.to_string().contains("`lean-web-x` works for 2.1 s"), "{found}");
    }

    /// spec 004 FR10: what is asked for by name is a program of the lakefile, or a module, which nobody starts.
    #[test]
    fn programs_are_those_of_the_lakefile() {
        let tree = Tree::of(&[(
            "lakefile.toml",
            "[[lean_lib]]\nname = \"Ecma\"\n\n[[lean_exe]]\nname = \"one\"\nroot = \"One.Main\"\n",
        )]);
        assert_eq!(programs_in(&tree).unwrap(), ["one"]);
    }
}
