//! The two programs that are asked: ours, and Node with a script of its own.

use std::path::Path;
use std::time::Duration;

use anyhow::{Context as _, bail, ensure};
use conformance::{Limits, Outcome, Program, Worker};
use serde::de::DeserializeOwned;
use serde_json::Value;

const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(120), memory: 4_096 };

/// Bytes as digits, in what both programs say.
pub mod hex {
    use serde::{Deserialize as _, Deserializer, Serializer, de::Error as _};

    pub fn serialize<S: Serializer>(own: &[u8], to: S) -> Result<S::Ok, S::Error> {
        to.serialize_str(&super::show_hex(own))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(from: D) -> Result<Vec<u8>, D::Error> {
        super::unhex(&String::deserialize(from)?).map_err(D::Error::custom)
    }
}

pub fn show_hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let digit = |own: u8| char::from(DIGITS[usize::from(own)]);
    bytes.iter().flat_map(|byte| [digit(byte >> 4), digit(byte & 15)]).collect()
}

pub fn unhex(text: &str) -> anyhow::Result<Vec<u8>> {
    let pair = |at: usize| {
        u8::from_str_radix(text.get(at..at + 2).unwrap_or(""), 16)
            .with_context(|| format!("no digits: `{text}`"))
    };
    (0..text.len()).step_by(2).map(pair).collect()
}

/// Why there is no answer from the program here: it has ended, or nobody could ask it.
pub enum Stop {
    Ended(String),
    Other(anyhow::Error),
}

impl From<anyhow::Error> for Stop {
    fn from(why: anyhow::Error) -> Stop {
        Stop::Other(why)
    }
}

/// How the program here is asked: by a comparison, or by a suite, which has the program from elsewhere.
pub type Ask<'a, E> = &'a mut dyn FnMut(&Value) -> Result<Value, E>;

/// The program of Node, from the directory of its input. It is the only one of its archive.
fn node(directory: &Path, script: &str) -> anyhow::Result<Program> {
    let release = directory.join("release");
    let mut found = Vec::new();
    for entry in std::fs::read_dir(&release).with_context(|| format!("reading {}", release.display()))? {
        found.push(entry?.path().join("bin/node"));
    }
    let [path] = &found[..] else { bail!("{} programs in {}", found.len(), release.display()) };
    ensure!(path.is_file(), "no {}", path.display());
    Ok(Program { path: path.clone(), args: vec!["-e".into(), script.into()] })
}

/// What scripts for Node that need a connection without a network have in front.
pub const END: &str = include_str!("end.js");

/// And scripts that need certificates and keys.
pub const CERTIFICATES: &str = include_str!("certificates.js");

/// A program that answers a line for each line.
pub struct Side {
    name: &'static str,
    worker: Worker,
}

impl Side {
    pub fn ours(runner: &Path) -> Side {
        let program = Program { path: runner.to_path_buf(), args: Vec::new() };
        Side { name: "our program", worker: Worker::new(program, LIMITS) }
    }

    pub fn node(directory: &Path, script: &str) -> anyhow::Result<Side> {
        Ok(Side { name: "Node", worker: Worker::new(node(directory, script)?, LIMITS) })
    }

    /// An answer, or how the program has ended.
    pub fn try_ask<A: DeserializeOwned>(&mut self, request: &Value) -> anyhow::Result<Result<A, String>> {
        Ok(match self.worker.ask::<Value>(request)? {
            Outcome::Answer(said) => {
                Ok(serde_json::from_value(said.clone()).with_context(|| format!("reading {said}"))?)
            }
            Outcome::OutOfTime => Err("no answer in time".to_string()),
            Outcome::OutOfMemory(megabytes) => Err(format!("{megabytes} MiB")),
            Outcome::Broken(why) => Err(why),
        })
    }

    /// An answer of the program here.
    pub fn answer(&mut self, request: &Value) -> Result<Value, Stop> {
        self.try_ask(request)?.map_err(Stop::Ended)
    }

    pub fn ask<A: DeserializeOwned>(&mut self, request: &Value) -> anyhow::Result<A> {
        let name = self.name;
        self.try_ask(request)?.map_err(|why| anyhow::anyhow!("{name}: {why}, for {request}"))
    }
}
