//! What the pinned compiler says of the programs of `tests/programs/`.

use std::path::Path;
use std::process::{Command, Stdio};
use std::{env, fs, process};

use anyhow::{Context as _, Result, ensure};

use crate::programs::{self, Program};

/// The version of the compiler, by itself: `1.101.0`.
pub fn version() -> Result<String> {
    let output = Command::new("rustc").arg("--version").output().context("running rustc")?;
    let said = String::from_utf8_lossy(&output.stdout).into_owned();
    Ok(said.split(' ').nth(1).context("rustc says its version")?.to_string())
}

/// The crates with procedural macros that a program is given, compiled once: each is a file of `tests/macros`.
fn compiled(name: &str, macros: &Path, folder: &Path) -> Result<String> {
    let made = folder.join(format!("lib{name}.so"));
    if !made.is_file() {
        let output = Command::new("rustc")
            .args([
                "--crate-name",
                name,
                "--crate-type",
                "proc-macro",
                "--edition",
                "2024",
                "--cap-lints",
                "allow",
            ])
            .arg("--out-dir")
            .arg(folder)
            .arg(macros.join(format!("{name}.rs")))
            .stdin(Stdio::null())
            .output()
            .context("running rustc")?;
        ensure!(
            output.status.success(),
            "rustc refuses {name}.rs: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    Ok(format!("{name}={}", made.display()))
}

/// `ok`, the number of the first error that has one, or `error`. Lints say nothing here, since none is a rule of the language.
pub fn asked(program: &Program, folder: &Path, macros: &Path) -> Result<String> {
    let given = program.with.iter().map(|name| compiled(name, macros, folder)).collect::<Result<Vec<_>>>()?;
    let folder = folder.join(program.id.replace('/', "-"));
    fs::create_dir_all(&folder)?;
    let file = folder.join("x.rs");
    fs::write(&file, &program.text)?;
    for (name, text) in &program.files {
        let beside = folder.join(name);
        beside.parent().map_or(Ok(()), fs::create_dir_all)?;
        fs::write(beside, text)?;
    }
    // A name that is given has to be the one that the crate says.
    let name: &[&str] = if program.text.contains("crate_name") { &[] } else { &["--crate-name", "x"] };
    let output = Command::new("rustc")
        .args(name)
        .args(["--crate-type", &program.crate_type, "--emit", "metadata", "--cap-lints", "allow"])
        .args(given.iter().flat_map(|one| ["--extern", one]))
        .args(["--edition", &program.edition, "-o"])
        .arg(file.with_extension("rmeta"))
        .arg(&file)
        .stdin(Stdio::null())
        .output()
        .context("running rustc")?;
    if output.status.success() {
        return Ok("ok".to_string());
    }
    let said = String::from_utf8_lossy(&output.stderr);
    let first = said.lines().find(|line| line.starts_with("error")).unwrap_or("error");
    let number = first.strip_prefix("error[").and_then(|rest| rest.split(']').next());
    Ok(number.unwrap_or("error").to_string())
}

/// Ask about every program, and say where a line has something else. Whether none has.
pub fn check(folder: &Path) -> Result<bool> {
    let mut all = programs::read(folder)?;
    // Those beside it need the whole library, which is the compiler's own.
    all.extend(programs::of_file(&folder.with_file_name("beside-the-library.txt"))?);
    let scratch = env::temp_dir().join(format!("rust-tests-{}", process::id()));
    fs::create_dir_all(&scratch)?;
    let macros = folder.with_file_name("macros");
    let answers = processors::in_parallel(&all, |program| asked(program, &scratch, &macros));
    fs::remove_dir_all(&scratch)?;
    let mut wrong = Vec::new();
    for (program, said) in all.iter().zip(answers) {
        let said = said?;
        if said != program.rustc && !(program.rustc == "lint" && said == "ok") {
            wrong.push(format!("{}: {said}, and not {}", program.id, program.rustc));
        }
    }
    wrong.iter().for_each(|line| println!("{line}"));
    println!("{} of {} programs are as their lines say", all.len() - wrong.len(), all.len());
    Ok(wrong.is_empty())
}
