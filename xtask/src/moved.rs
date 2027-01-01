//! What cargo has built in `target/` is for the checkout that it was built in (spec 003 FR6). Cargo does not see that a checkout was copied or
//! moved: it goes by the times of the files, and takes a program for current that says where the sources of another checkout are, or that was even
//! built from others. Tests then read the files of that checkout, and pass or fail for them. Lake compares contents, and needs none of this.

use std::ffi::OsStr;
use std::fs::OpenOptions;
use std::io::{Read as _, Seek as _, Write as _};
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, ensure};

use crate::programs;
use crate::repo::{self, Repo};

/// Which checkout everything beside it was built in.
const OWNER: &str = "target/checkout.txt";

/// Says to a program that was built again in which checkout that was: once is enough. It can start the program of another checkout, such as that of
/// the commit that a branch starts from, which has to be built again itself then, and gets this too.
const AGAIN: &str = "LEAN_WEB_BUILT_AGAIN";

/// The directory of this package in the checkout that this program was built in.
pub const BUILT_IN: &str = env!("CARGO_MANIFEST_DIR");

/// Have the programs in `target/` be those of this checkout. Those of ours that were built in another one, or that nobody knows of where they were
/// built, are forgotten; what is from outside is the same everywhere. Whether the program that runs now, which was built in this directory, is not the
/// one of this checkout either.
pub fn forget_others(repo: &Repo, built_in: &str) -> Result<bool> {
    let here = repo.root.canonicalize().context("finding the checkout")?;
    let here = here.to_str().context("the path of the checkout is not UTF-8")?;
    let is_ours = Path::new(built_in).canonicalize().is_ok_and(|own| own.parent() == Some(Path::new(here)));
    let path = repo.path(OWNER);
    std::fs::create_dir_all(repo.path("target")).context("creating target/")?;
    let file = OpenOptions::new().read(true).write(true).create(true).truncate(false).open(&path);
    let mut file = file.with_context(|| format!("opening {OWNER}"))?;
    // Another command that starts now waits until this one is done.
    file.lock().with_context(|| format!("locking {OWNER}"))?;
    let mut owner = String::new();
    file.read_to_string(&mut owner).with_context(|| format!("reading {OWNER}"))?;
    if owner.trim() == here {
        return Ok(!is_ours);
    }
    // Without the generators, nothing but `cargo xtask` was built in a checkout.
    let has_others = !owner.is_empty() || repo.path(programs::PLACE).is_dir() || !is_ours;
    if has_others {
        let whose = if owner.is_empty() { "nobody knows which checkout" } else { owner.trim() };
        // What a command says on its output can be for another program, as the words of git in `cargo xtask push` are.
        eprintln!("the programs in target/ are built again: they are from {whose}, and this is {here}");
        for profile in [&[][..], &["--release"]] {
            // What is in this checkout, wherever this program was built.
            let mut clean = repo::cargo(repo);
            clean.env_remove("CARGO_TARGET_DIR");
            clean.args(["clean", "--quiet", "--workspace"]).args(profile);
            ensure!(repo::run(&mut clean)?, "`cargo clean` failed");
        }
    }
    file.set_len(0).and_then(|()| file.rewind()).with_context(|| format!("writing {OWNER}"))?;
    file.write_all(format!("{here}\n").as_bytes()).with_context(|| format!("writing {OWNER}"))?;
    Ok(has_others)
}

/// Run a command line of `cargo xtask` again, with the program that belongs here.
pub fn again(repo: &Repo, line: &[String]) -> Result<ExitCode> {
    let here = repo.root.canonicalize().context("finding the checkout")?;
    ensure!(
        !is_again(std::env::var_os(AGAIN).as_deref(), &here),
        "this program was built again, and is still that of {BUILT_IN}"
    );
    let mut command = repo::cargo(repo);
    // From where it was asked, for what a relative path names.
    command.current_dir(std::env::current_dir().context("reading the working directory")?).env(AGAIN, here);
    command.args(["run", "--quiet", "--package", "xtask", "--manifest-path"]).arg(repo.path("Cargo.toml"));
    let status = command.arg("--").args(line).status().context("running cargo")?;
    Ok(status.code().and_then(|code| u8::try_from(code).ok()).map_or(ExitCode::from(2), ExitCode::from))
}

/// Whether what is said is that this checkout was built again, and not another one.
fn is_again(said: Option<&OsStr>, here: &Path) -> bool {
    said.is_some_and(|said| Path::new(said) == here)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR6: in a checkout that was moved, cargo takes a test program for current that says where the checkout was. After this it says where
    /// it is; and in a new checkout, or one that stays where it is, nothing is built twice.
    #[test]
    fn a_moved_checkout_builds_its_programs_again() {
        let place = std::env::temp_dir().join(format!("lean-web-moved-{}", std::process::id()));
        let one = Repo { root: place.join("one") };
        std::fs::create_dir_all(one.path("crates/a/src")).unwrap();
        let write = |name: &str, text: &str| std::fs::write(one.path(name), text).unwrap();
        write("Cargo.toml", "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\n");
        write("crates/a/Cargo.toml", "[package]\nname = \"a\"\nedition = \"2024\"\n");
        write("crates/a/src/main.rs", "fn main() { print!(\"{}\", env!(\"CARGO_MANIFEST_DIR\")) }\n");
        let says = |repo: &Repo, profile: &[&str]| {
            let mut command = crate::second_tree::cargo(&repo.root);
            // The toolchain of this build, which that directory does not name.
            command.env("RUSTUP_TOOLCHAIN", std::env::var_os("RUSTUP_TOOLCHAIN").unwrap_or_default());
            command.args(["run", "--quiet", "--offline"]).args(profile);
            repo::output(&mut command).unwrap()
        };
        let of = |repo: &Repo| repo.path("crates/a").canonicalize().unwrap().display().to_string();
        let mark = |repo: &Repo, program_of: &Repo| {
            forget_others(repo, program_of.path("crates").to_str().unwrap()).unwrap()
        };
        // A new one, where only what runs was built.
        assert_eq!(says(&one, &[]), of(&one));
        assert!(!mark(&one, &one));
        assert_eq!(says(&one, &["--release"]), of(&one));
        assert!(!mark(&one, &one));
        let two = Repo { root: place.join("two") };
        std::fs::rename(&one.root, &two.root).unwrap();
        assert_eq!(
            says(&two, &[]),
            one.path("crates/a").display().to_string(),
            "cargo sees it by itself now"
        );
        assert!(mark(&two, &one));
        assert_eq!((says(&two, &[]), says(&two, &["--release"])), (of(&two), of(&two)));
        assert!(!mark(&two, &two));
        // One from before there was a mark.
        std::fs::remove_file(two.path(OWNER)).unwrap();
        assert!(mark(&two, &two) && !mark(&two, &two));
        // The program of another checkout, where everything else is as it should be: nothing is forgotten, and it does not go on.
        std::fs::create_dir_all(one.path("crates")).unwrap();
        assert_eq!(says(&two, &[]), of(&two));
        assert!(mark(&two, &one) && two.path("target/debug/a").is_file());
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 003 FR6, spec 004 FR10: a checkout is built again once, and the program of the commit that a branch starts from is another checkout's: that this
    /// one was built again says nothing of it.
    #[test]
    fn each_checkout_is_built_again_once() {
        let (here, base) = (Path::new("/a/lean-web"), Path::new("/a/lean-web/target/landing/base"));
        assert!(is_again(Some(here.as_os_str()), here));
        assert!(!is_again(Some(here.as_os_str()), base) && !is_again(None, here));
    }
}
