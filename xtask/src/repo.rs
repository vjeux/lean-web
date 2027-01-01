//! The repository the command runs in: where it is, and running programs in it.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use anyhow::{Context as _, Result, bail};

/// The checkout `cargo xtask` runs in.
#[derive(Clone, Debug)]
pub struct Repo {
    pub root: PathBuf,
}

impl Repo {
    /// The checkout this `xtask` belongs to: cargo names its package directory when it runs it;
    /// run by hand, the working directory or one of its parents.
    pub fn find() -> Result<Repo> {
        let start = match std::env::var_os("CARGO_MANIFEST_DIR") {
            Some(dir) => PathBuf::from(dir),
            None => std::env::current_dir().context("reading the working directory")?,
        };
        let root = start
            .ancestors()
            .find(|dir| dir.join("specs/README.md").is_file() && dir.join("lakefile.toml").is_file())
            .with_context(|| format!("no lean-web checkout at or above {}", start.display()))?;
        Ok(Repo { root: root.to_path_buf() })
    }

    pub fn path(&self, relative: impl AsRef<Path>) -> PathBuf {
        self.root.join(relative)
    }

    /// Where the branch left the main branch: what a change is compared with.
    pub fn merge_base(&self) -> Result<String> {
        let base = output(self.command("git").args(["merge-base", "origin/main", "HEAD"]))
            .context("finding where the branch left origin/main (name the commit with --base)")?;
        Ok(base.trim().to_string())
    }

    /// The tree of a commit: two commits with the same files have the same one.
    pub fn tree_of(&self, commit: &str) -> Result<String> {
        let tree = format!("{commit}^{{tree}}");
        Ok(output(self.command("git").args(["rev-parse", "--verify", &tree]))?.trim().to_string())
    }

    /// Whether everything here is in the commit that is checked out.
    pub fn is_clean(&self) -> Result<bool> {
        Ok(output(self.command("git").args(["status", "--porcelain"]))?.is_empty())
    }

    /// A program to run at the root of the checkout.
    pub fn command(&self, program: &str) -> Command {
        let mut command = Command::new(program);
        command.current_dir(&self.root);
        #[cfg(test)]
        if program == "git" {
            crate::clock::tell_git(&mut command);
        }
        command
    }
}

/// The cargo that runs this command, which has the pinned toolchain.
pub fn cargo(repo: &Repo) -> Command {
    repo.command(&std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string()))
}

/// Run a command with its output going to ours; whether it succeeded. An error if it cannot start.
pub fn run(command: &mut Command) -> Result<bool> {
    let shown = show(command);
    let status = command.status().with_context(|| format!("running `{shown}`"))?;
    Ok(status.success())
}

/// Run a command and return its standard output; an error, with its standard error, if it fails.
pub fn output(command: &mut Command) -> Result<String> {
    text_of(command, |command| Ok(command.output()?))
}

/// The same where somebody else runs it.
pub fn text_of(command: &mut Command, run: impl Fn(&mut Command) -> Result<Output>) -> Result<String> {
    let shown = show(command);
    let text = String::from_utf8(bytes_of(command, run)?);
    text.with_context(|| format!("`{shown}` printed text that is not UTF-8"))
}

/// The same for output that may be anything.
pub fn bytes(command: &mut Command) -> Result<Vec<u8>> {
    bytes_of(command, |command| Ok(command.output()?))
}

fn bytes_of(command: &mut Command, run: impl Fn(&mut Command) -> Result<Output>) -> Result<Vec<u8>> {
    let shown = show(command);
    let out = run(command).with_context(|| format!("running `{shown}`"))?;
    if !out.status.success() {
        bail!("`{shown}` failed ({}): {}", out.status, String::from_utf8_lossy(&out.stderr).trim());
    }
    Ok(out.stdout)
}

fn show(command: &Command) -> String {
    let mut words = vec![command.get_program().to_string_lossy().into_owned()];
    words.extend(command.get_args().map(|a| a.to_string_lossy().into_owned()));
    words.join(" ")
}

/// A repository of its own for a test, removed at the end.
#[cfg(test)]
pub struct Scratch(pub Repo);

#[cfg(test)]
impl Scratch {
    pub fn new(name: &str) -> Scratch {
        let root = std::env::temp_dir().join(format!("lean-web-scratch-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let scratch = Scratch(Repo { root });
        scratch.git(&["init", "--quiet"]);
        scratch
    }

    pub fn git(&self, args: &[&str]) -> String {
        let config = [
            "user.name=Christopher Chedeau",
            "user.email=vjeuxx@gmail.com",
            "commit.gpgsign=false",
            "core.hooksPath=",
        ];
        let mut command = self.0.command("git");
        for setting in config {
            command.args(["-c", setting]);
        }
        output(command.args(args)).unwrap()
    }

    /// Commit files with one line each, and remove the ones without; the commit's short name.
    pub fn commit(&self, files: &[(&str, Option<&str>)], message: &str) -> String {
        for (name, line) in files {
            match line {
                Some(line) => {
                    std::fs::create_dir_all(self.0.path(name).parent().unwrap()).unwrap();
                    std::fs::write(self.0.path(name), format!("{line}\n")).unwrap();
                }
                None => std::fs::remove_file(self.0.path(name)).unwrap(),
            }
        }
        self.git(&["add", "--all"]);
        self.git(&["commit", "--quiet", "--allow-empty", "--message", message]);
        self.git(&["log", "-1", "--format=%h"]).trim().to_string()
    }
}

#[cfg(test)]
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0.root);
    }
}
