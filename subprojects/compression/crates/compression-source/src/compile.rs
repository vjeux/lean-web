//! The pinned compilers, which say what a program reaches: clang in the package of Zig for C, with the headers of glibc that it has, and the toolchain of this repository for Rust. Nothing is run.

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, ensure};
use processors::in_parallel;

use crate::graph::{self, Graph, Linked};
use crate::macros::Preprocessed;

/// The name of the package in `external.toml` that has clang.
pub const PACKAGE: &str = "zig";

/// A library in C: the folder that its files are in, those that are compiled, what is defined, and where its headers are.
pub struct OfC {
    pub folder: &'static str,
    pub files: &'static [&'static str],
    pub defines: &'static [&'static str],
    pub includes: &'static [&'static str],
    /// Headers that its source has at another place than the pin, each with both.
    pub moved: &'static [(&'static str, &'static str)],
}

/// A crate, by its folder and its name, and the features that its owner builds it with.
pub struct OfRust {
    pub folder: &'static str,
    pub name: &'static str,
    pub features: &'static [&'static str],
}

pub enum Library {
    C(OfC),
    Rust(OfRust),
}

impl Library {
    pub fn folder(&self) -> &'static str {
        match self {
            Library::C(own) => own.folder,
            Library::Rust(own) => own.folder,
        }
    }

    /// Its files as a linker sees them, each function and variable by its place in the source, and as the preprocessor of C does.
    pub fn read(&self, source: &Path, zig: &Path, scratch: &Path) -> Result<(Linked, Vec<Preprocessed>)> {
        let source = source.canonicalize().with_context(|| format!("no {}", source.display()))?;
        std::fs::create_dir_all(scratch).with_context(|| format!("making {}", scratch.display()))?;
        let (graphs, preprocessed) = match self {
            Library::C(own) => own.read(&source, zig, scratch)?.into_iter().unzip(),
            Library::Rust(own) => (vec![own.read(&source, scratch)?], vec![]),
        };
        Ok((Linked::of(graphs), preprocessed))
    }
}

/// A folder of another one, which itself has no name in it: `x/` and `x/.` would be other beginnings of a path than `x`.
fn folder_in(source: &Path, inside: &str) -> PathBuf {
    if inside.is_empty() { source.to_path_buf() } else { source.join(inside) }
}

/// A path in a folder of the source, without the steps back that an `#include` has.
pub fn inside(folder: &str, file: &str) -> String {
    let mut path: Vec<&str> = Vec::new();
    for part in folder.split('/').chain(file.split('/')).filter(|part| !part.is_empty() && *part != ".") {
        if part == ".." {
            path.pop();
        } else {
            path.push(part);
        }
    }
    path.join("/")
}

/// What a compiler says.
fn said(mut command: Command, out: &Path) -> Result<String> {
    let output = command.output().with_context(|| format!("starting {:?}", command.get_program()))?;
    ensure!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let text = std::fs::read(out).with_context(|| format!("reading {}", out.display()))?;
    Ok(String::from_utf8_lossy(&text).into_owned())
}

impl OfC {
    fn read(&self, source: &Path, zig: &Path, scratch: &Path) -> Result<Vec<(Graph, Preprocessed)>> {
        let home = zig.join("package/ziglang");
        let home = home.canonicalize().with_context(|| format!("no {}", home.display()))?;
        let program = home.join("zig");
        // A wheel does not say that a file is a program.
        std::fs::set_permissions(&program, std::os::unix::fs::PermissionsExt::from_mode(0o755)).ok();
        let folder = folder_in(source, self.folder);
        let moved = scratch.join("moved");
        for (from, to) in self.moved {
            let to = moved.join(to);
            std::fs::create_dir_all(to.parent().context("a file in no folder")?)?;
            std::fs::copy(folder.join(from), &to).with_context(|| format!("{from} for {}", to.display()))?;
        }
        let start = |file: &str| -> Command {
            let mut command = Command::new(&program);
            command.arg("clang").args(["-target", "x86_64-linux-gnu", "-nostdinc", "-w", "-std=gnu11"]);
            for own in [
                "include",
                "libc/include/x86-linux-gnu",
                "libc/include/generic-glibc",
                "libc/include/x86-linux-any",
                "libc/include/any-linux-any",
            ] {
                command.arg("-isystem").arg(home.join("lib").join(own));
            }
            command.args(["-D__GLIBC_MINOR__=28", "-DNDEBUG"]);
            command.args(self.defines.iter().map(|define| format!("-D{define}")));
            let includes =
                self.includes.iter().map(|include| folder_in(&folder, include)).chain([moved.clone()]);
            command.args(includes.map(|include| format!("-I{}", include.display())));
            for (from, to) in self.moved {
                command.arg(format!("-fdebug-prefix-map={}={from}", moved.join(to).display()));
            }
            command.arg(format!("-fdebug-prefix-map={}/=", folder.display()));
            command.arg(folder.join(file)).current_dir(scratch);
            for name in ["ZIG_GLOBAL_CACHE_DIR", "ZIG_LOCAL_CACHE_DIR"] {
                command.env(name, scratch.join("cache"));
            }
            command
        };
        let in_source = |path: &str| -> Option<String> {
            let is_moved = |to: &str| Path::new(path) == moved.join(to);
            let own = self.moved.iter().find(|(_, to)| is_moved(to)).map(|(from, _)| *from);
            Some(inside(self.folder, own.or_else(|| Path::new(path).strip_prefix(&folder).ok()?.to_str())?))
        };
        let one = |file: &&str| -> Result<(Graph, Preprocessed)> {
            let out = |end: &str| scratch.join(format!("{}.{end}", file.replace('/', "-")));
            let (llvm, expanded) = (out("ll"), out("i"));
            let mut command = start(file);
            // Without its passes a function that is always to be put into its callers is still one.
            command.args(["-g", "-O0", "-Xclang", "-disable-llvm-passes", "-fno-sanitize=all"]);
            command.args(["-S", "-emit-llvm", "-o"]).arg(&llvm);
            let graph = said(command, &llvm).with_context(|| format!("compiling {file}"))?;
            let mut command = start(file);
            command.args(["-E", "-dD", "-o"]).arg(&expanded);
            let text = said(command, &expanded).with_context(|| format!("preprocessing {file}"))?;
            Ok((graph::read(&graph), Preprocessed::read(&text, in_source)))
        };
        in_parallel(self.files, one).into_iter().collect()
    }
}

impl OfRust {
    fn read(&self, source: &Path, scratch: &Path) -> Result<Graph> {
        let folder = folder_in(source, self.folder);
        let out: PathBuf = scratch.join(format!("{}.ll", self.name));
        // It is started here, where the repository says which toolchain it has.
        let mut command = Command::new("rustc");
        command.args(["--edition", "2021", "--crate-type", "rlib", "--cap-lints", "allow"]);
        command.args(["--crate-name", self.name]);
        command
            .args(self.features.iter().flat_map(|own| ["--cfg".to_string(), format!("feature=\"{own}\"")]));
        command.args(["-C", "debuginfo=2", "-C", "opt-level=0", "-C", "codegen-units=1"]);
        command.args(["-C", "no-prepopulate-passes", "--emit=llvm-ir", "-o"]).arg(&out);
        command.arg(format!("--remap-path-prefix={}/=", folder.display())).arg(folder.join("src/lib.rs"));
        let text = said(command, &out).with_context(|| format!("compiling {}", self.name))?;
        Ok(graph::read(&text))
    }
}
