//! clang, which reads Node's C and C++ (spec 021 DEC-11): the pinned package of Zig has it, with the headers of C's and C++'s libraries for Linux. Each source file goes through the
//! preprocessor first, so that every place of the tree is one of the text, and none is inside of a macro.

use std::collections::BTreeSet;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Output, Stdio};

use anyhow::{Context, Result, ensure};

use crate::config::{FFI, FOR_C, FOR_NODE, HEADERS, LIBRARIES, Library, PROTOCOL};

/// The name of the package in `external.toml`.
pub const PACKAGE: &str = "zig";

pub struct Clang {
    program: PathBuf,
    /// Where its headers are.
    library: PathBuf,
    /// Node's source.
    source: PathBuf,
    /// Where it writes: what the preprocessor gives stays there, since the tree has places in it.
    out: PathBuf,
}

/// A directory of Node's source from which `../src/` is its `src/`, as from the one that it is built in.
const BESIDE: &str = "deps";

/// The directory with the headers that Node's build makes, in ours.
pub const MADE: &str = "/made/";

/// A file of Node's source by its name from there.
fn from_beside(file: &str) -> String {
    format!("../{file}")
}

/// A path by its whole name: clang runs in another directory than we do.
fn whole(path: &Path) -> Result<String> {
    let path = path.canonicalize().with_context(|| format!("no {}", path.display()))?;
    Ok(path.display().to_string())
}

/// What clang writes, as it comes. A tree of 2 GB has no place in memory, and whoever reads it sees at its end whether clang has read the file.
pub struct Written {
    child: Child,
    from: ChildStdout,
    /// What it says, which it can only write while somebody reads that.
    says: Option<std::thread::JoinHandle<String>>,
}

impl Read for Written {
    fn read(&mut self, to: &mut [u8]) -> std::io::Result<usize> {
        let n = self.from.read(to)?;
        if n == 0
            && let Some(says) = self.says.take()
        {
            let says = says.join().unwrap_or_default();
            if !self.child.wait()?.success() {
                return Err(std::io::Error::other(format!("clang: {says}")));
            }
        }
        Ok(n)
    }
}

/// Nobody waits for a tree that is no longer wanted.
impl Drop for Written {
    fn drop(&mut self) {
        if self.says.is_some() {
            self.child.kill().ok();
            self.child.wait().ok();
        }
    }
}

impl Clang {
    pub fn new(package: &Path, source: &Path, out: &Path) -> Result<Clang> {
        let whole = |path: &Path| path.canonicalize().with_context(|| format!("no {}", path.display()));
        std::fs::create_dir_all(out).with_context(|| format!("making {}", out.display()))?;
        let home = whole(&package.join("package/ziglang"))?;
        let program = home.join("zig");
        // A wheel does not say that a file is a program.
        std::fs::set_permissions(&program, std::os::unix::fs::PermissionsExt::from_mode(0o755)).ok();
        let own = Clang { program, library: home.join("lib"), source: whole(source)?, out: whole(out)? };
        own.make_headers()?;
        Ok(own)
    }

    /// Where the headers are that Node's build makes.
    fn made(&self) -> PathBuf {
        self.out.join(MADE.trim_matches('/'))
    }

    fn make_headers(&self) -> Result<()> {
        let from = self.source.join("deps/libffi/include/ffi.h.in");
        let text = std::fs::read_to_string(&from).with_context(|| format!("reading {}", from.display()))?;
        let text = FFI.iter().fold(text, |text, (name, value)| text.replace(name, value));
        let protocol = self.made().join(PROTOCOL.0);
        std::fs::create_dir_all(protocol.parent().context("a directory")?)?;
        std::fs::write(&protocol, PROTOCOL.1).context("writing Protocol.h")?;
        std::fs::write(self.made().join("ffi.h"), text).context("writing ffi.h")
    }

    pub fn out(&self) -> &Path {
        &self.out
    }

    /// Node's build runs in `out/`, beside `src/`, and names each file from there. So these names are in the program, `../src/node_file.cc:390` where it checks something, and are the same on every
    /// machine: from a directory beside `src/` the same words lead to the same files.
    fn command(&self, args: &[String]) -> Command {
        self.command_of("clang", args)
    }

    /// The same for another program of the package, such as its linker.
    fn command_of(&self, program: &str, args: &[String]) -> Command {
        let mut command = Command::new(&self.program);
        command.arg(program).args(args).current_dir(self.source.join(BESIDE));
        for (name, place) in [("ZIG_GLOBAL_CACHE_DIR", "cache"), ("ZIG_LOCAL_CACHE_DIR", "cache")] {
            command.env(name, self.out.join(place));
        }
        command
    }

    fn run(&self, args: &[String]) -> Result<Output> {
        self.run_it(&mut self.command(args))
    }

    fn run_it(&self, command: &mut Command) -> Result<Output> {
        let output = command.output().with_context(|| format!("starting {}", self.program.display()))?;
        ensure!(output.status.success(), "clang: {}", String::from_utf8_lossy(&output.stderr));
        Ok(output)
    }

    /// The same for what is read while it is written.
    fn start(&self, args: &[String]) -> Result<Written> {
        let mut command = self.command(args);
        command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = command.spawn().with_context(|| format!("starting {}", self.program.display()))?;
        let from = child.stdout.take().context("what clang writes")?;
        let mut says = child.stderr.take().context("what clang says")?;
        let says = std::thread::spawn(move || {
            let mut text = Vec::new();
            says.read_to_end(&mut text).ok();
            String::from_utf8_lossy(&text).into_owned()
        });
        Ok(Written { child, from, says: Some(says) })
    }

    /// What every file is compiled with: for Linux with glibc on x86-64, and with the headers of the package and no others.
    fn target() -> Vec<String> {
        ["-target", "x86_64-linux-gnu", "-nostdinc", "-w"].map(str::to_string).to_vec()
    }

    /// The headers of clang, of glibc and of Linux.
    fn headers(&self) -> Vec<String> {
        let of = [
            "include",
            "libc/include/x86-linux-gnu",
            "libc/include/generic-glibc",
            "libc/include/x86-linux-any",
            "libc/include/any-linux-any",
        ];
        let mut out: Vec<String> = of
            .iter()
            .flat_map(|own| ["-isystem".to_string(), self.library.join(own).display().to_string()])
            .collect();
        out.push("-D__GLIBC_MINOR__=28".to_string());
        out
    }

    /// Every name that the library of C has for the linker, on any system and in any version (`lib/libc/glibc/abilists`): Zig has them in a list of its own, first those of functions, then
    /// those of variables, and then those of variables of a thread. Behind a name are its entries, each with the systems, the size of a variable, the library and the versions, and the last
    /// one has a mark.
    pub fn names_of_c(&self) -> Result<BTreeSet<String>> {
        let path = self.library.join("libc/glibc/abilists");
        let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        names_of_abilists(&bytes).with_context(|| format!("{} is written in another way", path.display()))
    }

    /// The macros and the headers of a library.
    fn of(&self, library: &Library) -> Vec<String> {
        let mut out = Clang::target();
        out.extend(self.headers());
        out.push("-std=gnu11".to_string());
        out.extend(library.defines.iter().map(|define| format!("-D{define}")));
        out.extend(library.includes.iter().map(|include| format!("-I{}", from_beside(include))));
        out
    }

    /// The tree of a source file, as JSON.
    pub fn tree(&self, library: &Library, file: &str) -> Result<Written> {
        let whole = format!("{}/{file}", library.folder);
        let text = self.out.join(format!("{}.i", whole.replace('/', "_"))).display().to_string();
        let mut args = self.of(library);
        args.extend(["-E", "-o", &text, &from_beside(&whole)].map(str::to_string));
        self.run(&args).with_context(|| format!("the preprocessor on {whole}"))?;
        let mut args = Clang::target();
        args.extend(
            ["-std=gnu11", "-x", "cpp-output", "-fsyntax-only", "-Xclang", "-ast-dump=json", &text]
                .map(str::to_string),
        );
        self.start(&args).with_context(|| format!("the tree of {whole}"))
    }

    /// The tree of any source file of the release, as JSON.
    pub fn tree_of(&self, file: &str) -> Result<Written> {
        let text = self.out.join(format!("{}.i", file.replace('/', "_"))).display().to_string();
        let mut args = self.of_file(file)?;
        args.extend(["-DNDEBUG", "-E", "-o", &text, &from_beside(file)].map(str::to_string));
        self.run(&args).with_context(|| format!("the preprocessor on {file}"))?;
        let mut args = Clang::target();
        let (standard, language) =
            if file.ends_with(".c") { ("gnu11", "cpp-output") } else { ("c++20", "c++-cpp-output") };
        if language != "cpp-output" {
            args.extend(["-fno-exceptions", "-fno-rtti"].map(str::to_string));
        }
        args.push(format!("-std={standard}"));
        args.extend(
            ["-x", language, "-fsyntax-only", "-Xclang", "-ast-dump=json", &text].map(str::to_string),
        );
        self.start(&args).with_context(|| format!("the tree of {file}"))
    }

    /// How a file of our own in C++ is compiled, with the headers of the package.
    fn of_own(&self) -> Vec<String> {
        let mut args = Clang::target();
        args.push("-nostdinc++".to_string());
        for own in ["libcxx/include", "libcxxabi/include"] {
            args.extend(["-isystem".to_string(), self.library.join(own).display().to_string()]);
        }
        args.extend(OF_LIBCXX.iter().map(|define| format!("-D{define}")));
        args.extend(self.headers());
        args.extend(["-x", "c++", "-std=c++20", "-fno-exceptions", "-fno-rtti"].map(str::to_string));
        // What `__FILE__` says is the same wherever the checkout is.
        if let Ok(here) = std::env::current_dir().and_then(|here| here.canonicalize()) {
            args.push(format!("-fmacro-prefix-map={}/=", here.display()));
        }
        args
    }

    /// The tree of a file of our own in C++, which includes nothing but the headers of the package.
    pub fn tree_of_own(&self, file: &Path) -> Result<Written> {
        self.tree_with(file, None)
    }

    /// The same for one that includes the headers of a release, too.
    pub fn tree_of_ours(&self, file: &Path, headers: &Path) -> Result<Written> {
        self.tree_with(file, Some(headers))
    }

    fn tree_with(&self, file: &Path, headers: Option<&Path>) -> Result<Written> {
        let mut args = self.of_own();
        args.extend(["-w", "-fsyntax-only", "-Xclang", "-ast-dump=json"].map(str::to_string));
        if let Some(headers) = headers {
            args.push(format!("-I{}", whole(headers)?));
        }
        args.push(whole(file)?);
        self.start(&args).with_context(|| format!("the tree of {}", file.display()))
    }

    /// An addon for the pinned program, from a file of our own and the headers that a release brings: where it is, for `require`. `calls` is another file that this one includes by the name `CALLS`, and then the addon is
    /// called like that one.
    pub fn addon(&self, file: &Path, calls: Option<&Path>, headers: &Path) -> Result<PathBuf> {
        let name = calls.unwrap_or(file).file_stem().context("the name of an addon")?;
        let name = name.to_string_lossy().into_owned();
        let (object, addon) = (self.out.join(format!("{name}.o")), self.out.join(format!("{name}.node")));
        let mut args = self.of_own();
        args.extend(["-O1", "-fPIC", "-DBUILDING_NODE_EXTENSION"].map(str::to_string));
        args.extend([format!("-DNODE_GYP_MODULE_NAME={name}"), format!("-I{}", whole(headers)?)]);
        if let Some(calls) = calls {
            args.push(format!("-DCALLS={:?}", whole(calls)?));
        }
        args.extend(["-c".to_string(), "-o".to_string(), object.display().to_string(), whole(file)?]);
        self.run(&args).with_context(|| format!("compiling {}", file.display()))?;
        let args = ["-shared", "-o", &addon.display().to_string(), &object.display().to_string()]
            .map(str::to_string);
        self.run_it(&mut self.command_of("ld.lld", &args)).with_context(|| format!("linking {name}"))?;
        Ok(addon)
    }

    /// How a source file of the release is compiled.
    fn of_file(&self, file: &str) -> Result<Vec<String>> {
        let include = |place: &str| format!("-I{}", from_beside(place));
        let define = |define: &&str| format!("-D{define}");
        Ok(if let Some(library) = LIBRARIES.iter().find(|library| file.starts_with(library.folder)) {
            self.of(library)
        } else {
            let mut out = Clang::target();
            let is_c = file.ends_with(".c");
            if !is_c {
                out.push("-nostdinc++".to_string());
                for own in ["libcxx/include", "libcxxabi/include"] {
                    out.extend(["-isystem".to_string(), self.library.join(own).display().to_string()]);
                }
                out.extend(OF_LIBCXX.iter().map(define));
                out.extend(["-std=c++20", "-fno-exceptions", "-fno-rtti"].map(str::to_string));
                out.extend(FOR_NODE.iter().map(define));
                out.extend(HEADERS.iter().map(|place| include(place)));
                out.push(format!("-I{}", self.made().display()));
            }
            out.extend(self.headers());
            if is_c {
                out.push("-std=gnu11".to_string());
                let (_, defines, includes) = FOR_C
                    .iter()
                    .find(|(folder, ..)| file.starts_with(folder))
                    .with_context(|| format!("nobody says how {file} is compiled"))?;
                out.extend(defines.iter().map(define));
                out.extend(includes.iter().map(|place| include(place)));
            }
            if file.starts_with("deps/ncrypto/") {
                out.push("-DNCRYPTO_BSSL_LIBDECREPIT_MISSING=1".to_string());
            }
            if file.ends_with("/engine.cc") {
                out.extend(
                    ["-DNCRYPTO_ENGINE_COMPAT=1", "-DOPENSSL_SUPPRESS_DEPRECATED"].map(str::to_string),
                );
            }
            out
        })
    }

    /// A source file of the release as clang compiles it for debugging, in LLVM's own language as text.
    pub fn for_debugging(&self, file: &str) -> Result<Vec<u8>> {
        let mut args = self.of_file(file)?;
        // A function without a name is called by its place, which is the same on every machine then.
        for place in [&self.source, &self.library] {
            args.push(format!("-fdebug-prefix-map={}/=", place.display()));
        }
        args.extend(
            [
                "-DNDEBUG",
                "-O0",
                "-g",
                "-Xclang",
                "-debug-info-kind=line-tables-only",
                "-fno-sanitize=all",
                "-S",
                "-emit-llvm",
                "-o",
                "-",
            ]
            .map(str::to_string),
        );
        args.push(from_beside(file));
        Ok(self.run(&args)?.stdout)
    }

    /// Compiles a file that includes one of a library's, with a look at every read and write, for the comparison.
    pub fn compile(&self, library: &Library, text: &Path, to: &Path) -> Result<()> {
        let mut args = self.of(library);
        args.push(format!("-I{}", self.source.display()));
        // What `clang` itself would check at each access is a call here, so that `runtime.c` can say no.
        args.extend(CHECKED.iter().map(|flag| flag.to_string()));
        args.extend([
            "-c".to_string(),
            "-o".to_string(),
            to.display().to_string(),
            text.display().to_string(),
        ]);
        self.run(&args).with_context(|| format!("compiling {}", text.display()))?;
        Ok(())
    }
}

/// The names in Zig's list of what glibc has for the linker.
fn names_of_abilists(bytes: &[u8]) -> Option<BTreeSet<String>> {
    let mut rest = bytes.iter().copied();
    let mut names = BTreeSet::new();
    let word = |rest: &mut dyn Iterator<Item = u8>| -> Option<String> {
        String::from_utf8(rest.take_while(|byte| *byte != 0).collect()).ok()
    };
    // The libraries, the versions of three bytes, and the systems.
    for _ in 0..rest.next()? {
        word(&mut rest)?;
    }
    for _ in 0..rest.next()? * 3 {
        rest.next()?;
    }
    for _ in 0..rest.next()? {
        word(&mut rest)?;
    }
    for has_size in [false, true, true] {
        let count = u16::from_le_bytes([rest.next()?, rest.next()?]);
        let mut is_new = true;
        for _ in 0..count {
            if is_new {
                names.insert(word(&mut rest)?);
            }
            // Numbers of seven bits in each byte, which has another bit while there is more.
            for _ in 0..1 + usize::from(has_size) {
                while rest.next()? & 0x80 != 0 {}
            }
            is_new = rest.next()? & 0x80 != 0;
            // The last version has that bit too.
            while rest.next()? & 0x80 == 0 {}
        }
    }
    rest.next().is_none().then_some(names)
}

/// How Zig's build has the headers of C++'s library.
const OF_LIBCXX: &[&str] = &[
    "_LIBCPP_ABI_VERSION=1",
    "_LIBCPP_ABI_NAMESPACE=__1",
    "_LIBCPP_HAS_THREADS=1",
    "_LIBCPP_HAS_MONOTONIC_CLOCK=1",
    "_LIBCPP_HAS_TERMINAL=1",
    "_LIBCPP_HAS_MUSL_LIBC=0",
    "_LIBCPP_HAS_VENDOR_AVAILABILITY_ANNOTATIONS=0",
    "_LIBCPP_HAS_FILESYSTEM=1",
    "_LIBCPP_HAS_RANDOM_DEVICE=1",
    "_LIBCPP_HAS_LOCALIZATION=1",
    "_LIBCPP_HAS_UNICODE=1",
    "_LIBCPP_HAS_WIDE_CHARACTERS=1",
    "_LIBCPP_HAS_TIME_ZONE_DATABASE=1",
    "_LIBCPP_PSTL_BACKEND_SERIAL",
    "_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_NONE",
];

/// What the compiled side of a comparison looks at: every read and write, every branch, and what every variable is before somebody writes it.
const CHECKED: &[&str] = &[
    "-Wno-everything",
    "-g",
    "-O0",
    "-fPIC",
    "-fno-builtin",
    "-fsanitize=kernel-address,undefined",
    "-fsanitize-trap=undefined",
    "-fno-sanitize=function,alignment",
    "-fsanitize-coverage=trace-pc-guard,trace-cmp,pc-table",
    "-ftrivial-auto-var-init=pattern",
    "-mllvm",
    "-asan-instrumentation-with-call-threshold=0",
    "-mllvm",
    "-asan-stack=0",
    "-mllvm",
    "-asan-globals=1",
    "-mllvm",
    "-asan-detect-invalid-pointer-sub",
];

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR25: the names of C's library come from the list of the compiler's package. One library, one version, one system, two functions, a variable of 8 bytes, and none of a thread.
    #[test]
    fn names_of_c_are_read() {
        let head = [&[1][..], b"c\0", &[1, 2, 17, 0, 1], b"x86_64-linux-gnu\0"].concat();
        let functions =
            [&[3, 0][..], b"puts\0", &[1, 0, 0, 0x80], &[0x81, 1, 0x80, 0x80], b"free\0", &[1, 0x80, 0x80]]
                .concat();
        let variables = [&[1, 0][..], b"stdout\0", &[1, 8, 0x80, 0x80], &[0, 0]].concat();
        let all = [head, functions, variables].concat();
        let names = |bytes: &[u8]| names_of_abilists(bytes);
        assert_eq!(names(&all), Some(["free", "puts", "stdout"].map(str::to_string).into()));
        assert_eq!(names(&all[..all.len() - 1]), None);
        assert_eq!(names(&[&all[..], &[0]].concat()), None);
    }
}
