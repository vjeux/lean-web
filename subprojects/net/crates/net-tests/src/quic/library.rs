//! What OpenSSL has of QUIC, in the program of Node: `ends.c` is compiled against its headers, and `node.js` loads it and answers for it.

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Value, json};

use crate::sides::{CERTIFICATES, Side, show_hex, unhex};

const ENDS: &str = include_str!("ends.c");

/// Where the headers are, in the directories of the inputs `node` and `node-source`.
const OF_NODE: &str = "include/node";
const OF_SOURCE: [&str; 2] =
    ["deps/openssl/config/archs/linux-x86_64/asm/include", "deps/openssl/openssl/include"];

/// The library, compiled once.
pub fn compiled(node: &Path, source: &Path) -> Result<PathBuf> {
    let release = node.join("release");
    let mut found = std::fs::read_dir(&release)
        .with_context(|| format!("reading {}", release.display()))?
        .map(|entry| Ok(entry?.path()))
        .collect::<Result<Vec<_>>>()?;
    let of_node =
        found.pop().filter(|_| found.is_empty()).context("one directory has the program of Node")?;
    let compiler = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let includes: Vec<PathBuf> =
        [of_node.join(OF_NODE)].into_iter().chain(OF_SOURCE.iter().map(|own| source.join(own))).collect();
    conformance::once("quic", "ends.node", &(&compiler, &includes, ENDS), |own| {
        let (file, made) = (own.join("ends.c"), own.join("made.node"));
        std::fs::write(&file, ENDS)?;
        let mut command = Command::new(&compiler);
        command.args(["-O1", "-shared", "-fPIC", "-w"]);
        command.args(includes.iter().map(|own| format!("-I{}", own.display())));
        let done = command.arg("-o").arg(&made).arg(&file).output();
        let done = done.with_context(|| format!("starting {compiler}"))?;
        ensure!(done.status.success(), "{command:?}: {}", String::from_utf8_lossy(&done.stderr));
        Ok(made)
    })
}

pub fn hex(own: &[u8]) -> Value {
    json!(format!("0x{}", show_hex(own)))
}

pub fn to_bytes(own: &Value) -> Result<Vec<u8>> {
    unhex(own.as_str().and_then(|own| own.strip_prefix("0x")).with_context(|| format!("{own} is no bytes"))?)
}

pub struct Library(Side);

impl Library {
    pub fn new(node: &Path, source: &Path) -> Result<Library> {
        let library = compiled(node, source)?;
        let named = format!("const LIBRARY = {:?};\n", library.display().to_string());
        Ok(Library(Side::node(node, &[CERTIFICATES, &named, include_str!("node.js")].concat())?))
    }

    pub fn call(&mut self, name: &str, with: &[Value]) -> Result<Value> {
        let answer: Value = self.0.ask(&json!({ "call": name, "with": with }))?;
        match answer.get("failed") {
            Some(why) => bail!("{name}: {why}"),
            None => Ok(answer["is"].clone()),
        }
    }
}
