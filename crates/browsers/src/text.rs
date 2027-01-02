//! HarfBuzz and FreeType for the browsers that take them from the system, so that what they say of a text would be another thing on another machine: HarfBuzz shapes the text, and FreeType has the outlines. WebKit's build for Linux
//! brings neither, and Firefox no FreeType. Both are compiled from their pinned sources, once, and stand in front of the system's (`Browser::with_text`).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, ensure};
use conformance::once;

/// The names under which a program for Linux asks for them.
pub const HARFBUZZ: &str = "libharfbuzz.so.0";
pub const FREETYPE: &str = "libfreetype.so.6";

/// FreeType's files in C, of which each includes the others of its module. What no browser calls itself, such as `ftbdf.c`, is there for the system's fontconfig, which takes the same library.
const OF_FREETYPE: &[&str] = &[
    "base/ftbase",
    "base/ftbbox",
    "base/ftbdf",
    "base/ftbitmap",
    "base/ftcid",
    "base/ftdebug",
    "base/ftfstype",
    "base/ftgasp",
    "base/ftglyph",
    "base/ftgxval",
    "base/ftinit",
    "base/ftmm",
    "base/ftotval",
    "base/ftpatent",
    "base/ftpfr",
    "base/ftstroke",
    "base/ftsynth",
    "base/ftsystem",
    "base/fttype1",
    "base/ftwinfnt",
    "autofit/autofit",
    "bdf/bdf",
    "cff/cff",
    "cid/type1cid",
    "gzip/ftgzip",
    "lzw/ftlzw",
    "pcf/pcf",
    "pfr/pfr",
    "psaux/psaux",
    "pshinter/pshinter",
    "psnames/psnames",
    "raster/raster",
    "sdf/sdf",
    "sfnt/sfnt",
    "smooth/smooth",
    "svg/svg",
    "truetype/truetype",
    "type1/type1",
    "type42/type42",
    "winfonts/winfnt",
];

/// The modules of FreeType's own list but for the one that hands glyphs to Apple's system, which Linux has not.
fn modules(list: &str) -> String {
    let own = list.lines().filter(|line| !line.contains("hvf_driver_class"));
    own.map(|line| format!("{line}\n")).collect()
}

fn run(command: &mut Command) -> Result<()> {
    let output = command.output().with_context(|| format!("starting {command:?}"))?;
    ensure!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    Ok(())
}

fn here(source: &Path) -> Result<PathBuf> {
    source.canonicalize().with_context(|| format!("no sources in {}", source.display()))
}

/// Each library is in a directory of its own.
fn directory(library: &Path) -> Result<PathBuf> {
    Ok(library.parent().context("a library is in a directory")?.to_path_buf())
}

/// The directory with HarfBuzz as a library.
pub fn harfbuzz(source: &Path) -> Result<PathBuf> {
    let source = here(source)?;
    let compiler = std::env::var("CXX").unwrap_or_else(|_| "c++".to_string());
    let soname = format!("-Wl,-soname,{HARFBUZZ}");
    let flags = [
        "-std=c++17",
        "-O2",
        "-w",
        "-fPIC",
        "-shared",
        "-fno-exceptions",
        "-fno-rtti",
        "-DHAVE_PTHREAD",
        &soname,
    ];
    let library = once("harfbuzz-library", HARFBUZZ, &(&compiler, &source, flags), |own| {
        let library = own.join(HARFBUZZ);
        let mut command = Command::new(&compiler);
        command
            .args(flags)
            .arg(source.join("src/harfbuzz.cc"))
            .args(["-lpthread", "-lm", "-o"])
            .arg(&library);
        run(&mut command)?;
        Ok(library)
    })?;
    directory(&library)
}

/// The directory with FreeType as a library, each file compiled on a processor of its own.
pub fn freetype(source: &Path) -> Result<PathBuf> {
    let source = here(source)?;
    let compiler = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let list = source.join("include/freetype/config/ftmodule.h");
    let modules =
        modules(&std::fs::read_to_string(&list).with_context(|| format!("reading {}", list.display()))?);
    let flags = ["-O2", "-w", "-fPIC", "-DFT2_BUILD_LIBRARY", "-DFT_CONFIG_MODULES_H=\"modules.h\""];
    let library =
        once("freetype-library", FREETYPE, &(&compiler, &source, &modules, flags, OF_FREETYPE), |own| {
            std::fs::write(own.join("modules.h"), &modules)?;
            let object = |i: usize| own.join(format!("{i}.o"));
            let next = AtomicUsize::new(0);
            let one = || -> Result<()> {
                while let Some((i, file)) =
                    Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|i| Some((i, OF_FREETYPE.get(i)?)))
                {
                    let mut command = Command::new(&compiler);
                    command.args(flags).arg(format!("-I{}", own.display()));
                    command.arg(format!("-I{}", source.join("include").display())).arg("-c");
                    run(command.arg(source.join(format!("src/{file}.c"))).arg("-o").arg(object(i)))?;
                }
                Ok(())
            };
            std::thread::scope(|scope| {
                let threads: Vec<_> = (0..processors::share()).map(|_| scope.spawn(one)).collect();
                threads.into_iter().try_for_each(|thread| thread.join().expect("compiling does not panic"))
            })?;
            let library = own.join(FREETYPE);
            let mut command = Command::new(&compiler);
            // A name that nobody defines is found here, and not when a browser asks for it.
            command.args(["-shared", "-Wl,--no-undefined"]).arg(format!("-Wl,-soname,{FREETYPE}"));
            run(command.args((0..OF_FREETYPE.len()).map(object)).args(["-lm", "-o"]).arg(&library))?;
            Ok(library)
        })?;
    directory(&library)
}

/// Whether each library of these directories is among the files that are open, and no other one of its name, `libz` for `libz.so.1`.
pub fn are_open(directories: &[PathBuf], open: &BTreeSet<PathBuf>) -> Result<()> {
    let name = |path: &Path| {
        let name = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
        name.split_once(".so").map(|(name, _)| name.to_string())
    };
    for directory in directories {
        let entries =
            std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
        for entry in entries {
            let own = entry?.path();
            let Some(own) = name(&own).map(|name| (name, own)) else { continue };
            let all: Vec<&PathBuf> = open.iter().filter(|path| name(path).as_ref() == Some(&own.0)).collect();
            ensure!(all == [&own.1], "{} is pinned, and these are open: {all:?}", own.1.display());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR22: a pinned library that a browser doesn't have open is found, and so is the system's copy beside it.
    #[test]
    fn libraries_of_the_machine_are_found() {
        let directory = std::env::temp_dir().join(format!("lean-web-libraries-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let own = directory.join(FREETYPE);
        std::fs::write(&own, "").unwrap();
        std::fs::write(directory.join("modules.h"), "").unwrap();
        let system = PathBuf::from("/usr/lib64/libfreetype.so.6.20.1");
        let other = PathBuf::from("/usr/lib64/libharfbuzz.so.0");
        let are = |open: &[&PathBuf]| {
            are_open(std::slice::from_ref(&directory), &open.iter().copied().cloned().collect())
        };
        assert!(are(&[&own, &other]).is_ok());
        for wrong in [&[&other][..], &[&system], &[&own, &system], &[]] {
            assert!(are(wrong).is_err(), "{wrong:?}");
        }
        std::fs::remove_dir_all(&directory).unwrap();
    }

    /// spec 064 FR22: FreeType for a browser has every module of its own list but the one of another system.
    #[test]
    fn freetype_has_all_modules_but_apples() {
        let list = "/* A list. */\nFT_USE_MODULE( FT_Driver_ClassRec, tt_driver_class )\nFT_USE_MODULE( FT_Driver_ClassRec, hvf_driver_class )\nFT_USE_MODULE( FT_Driver_ClassRec, bdf_driver_class )\n";
        let own = modules(list);
        assert_eq!(own.lines().count() + 1, list.lines().count());
        assert!(own.contains("tt_driver_class") && own.contains("bdf_driver_class") && !own.contains("hvf"));
    }
}
