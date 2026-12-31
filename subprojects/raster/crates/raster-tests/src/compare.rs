//! Shapes that nobody drew, on the rasterizer and on a browser's canvas (spec 065 FR2, FR7). Every pixel has to be the
//! same.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};

use crate::random::Random;
use crate::scene::Scene;
use crate::shapes;
use crate::shrink::shrink;
use crate::sides::{Different, Sides};

/// How many shapes are on a browser's page.
const PAGE: usize = 400;

/// The most differences that are made small and kept.
const FINDS: usize = 20;

struct Options {
    sides: Sides,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
}

fn options(mut arguments: impl Iterator<Item = String>) -> Result<Options> {
    let name = arguments.next().context("which browser?")?;
    ensure!(name == "chromium", "no comparison `{name}`: there is `chromium`");
    let (mut runner, mut browser, mut found) = (None, None, None);
    let (mut seed, mut seconds, mut cases) = (0, 30, Vec::new());
    while let Some(argument) = arguments.next() {
        let value = arguments.next().with_context(|| format!("{argument} has no value"))?;
        let number = || value.parse().with_context(|| format!("`{value}` is no number"));
        match argument.as_str() {
            "--runner" => runner = Some(PathBuf::from(value)),
            "--input" => {
                let directory = value.strip_prefix("chromium=").context("--input is chromium=<directory>")?;
                browser = Some(
                    Path::new(directory).join("shell/chrome-headless-shell-linux64/chrome-headless-shell"),
                );
            }
            "--found" => found = Some(PathBuf::from(value)),
            "--seed" => seed = number()?,
            "--seconds" => seconds = number()?,
            "--case" => cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    let found = found.context("no --found <directory>")?;
    // What is in the directory itself are the shapes that differ.
    let pages = found.with_file_name("chromium-pages");
    std::fs::create_dir_all(&found)?;
    std::fs::create_dir_all(&pages)?;
    let sides = Sides {
        runner: runner.context("no --runner <executable>")?,
        browser: browser.context("no --input chromium=<directory>")?,
        pages,
    };
    Ok(Options { sides, found, seed, seconds, cases })
}

/// The comparison, as `cargo xtask differential` calls it: 0 when all are alike, 1 when something is not, 2 when it
/// could not run.
pub fn main(arguments: impl Iterator<Item = String>) -> ExitCode {
    match options(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(options: &Options) -> Result<bool> {
    if options.cases.is_empty() {
        return search(options);
    }
    let mut good = true;
    for path in &options.cases {
        let shown = path.display();
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {shown}"))?;
        let scene = Scene::read(&text).with_context(|| format!("reading {shown}"))?;
        let compared = options.sides.compare("case", vec![scene])?;
        if let Some(different) = compared.different.first() {
            println!("{shown}: {different}");
            good = false;
        } else if let Some(why) = compared.left_out.keys().next() {
            println!("{shown}: not compared, {why}");
        } else {
            println!("{shown}: alike");
        }
    }
    Ok(good)
}

/// Look for differences on every processor until the time is over.
fn search(options: &Options) -> Result<bool> {
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    // What the shapes were: a comparison is worth what it reaches.
    let counts: Mutex<BTreeMap<&str, usize>> = Mutex::default();
    let left_out: Mutex<BTreeMap<String, usize>> = Mutex::default();
    let found: Mutex<Vec<Different>> = Mutex::default();
    let next = AtomicU64::new(0);
    let threads = processors::share();
    let work = || -> Result<()> {
        loop {
            let page = next.fetch_add(1, Ordering::Relaxed);
            // The first page is drawn however short the time is.
            if page > 0 && Instant::now() >= end {
                return Ok(());
            }
            let mut random = Random::new(options.seed.wrapping_add(page));
            let (kinds, scenes): (Vec<_>, Vec<_>) = (0..PAGE).map(|_| shapes::shape(&mut random)).unzip();
            let compared = options.sides.compare(&format!("page-{page}"), scenes)?;
            let mut counts = counts.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            kinds.into_iter().for_each(|kind| *counts.entry(kind).or_default() += 1);
            let mut left_out = left_out.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
            compared.left_out.into_iter().for_each(|(why, count)| *left_out.entry(why).or_default() += count);
            found.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).extend(compared.different);
        }
    };
    std::thread::scope(|scope| -> Result<()> {
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        for worker in workers {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the search ended"))??;
        }
        Ok(())
    })?;
    let counts = counts.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    let shapes: usize = counts.values().sum();
    println!("{shapes} shapes:");
    counts.iter().for_each(|(kind, count)| println!("{count:>9}  {kind}"));
    let left_out = left_out.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    left_out.iter().for_each(|(why, count)| println!("not compared: {count}, for {why}"));
    let mut found = found.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    let count = found.len();
    let cases = shapes - left_out.values().sum::<usize>();
    conformance::Compared::of(Path::new("."), (cases, count), [])?.say()?;
    // The smallest are the quickest to understand.
    found.sort_by_key(|different| different.scene.path.len());
    found.truncate(FINDS);
    let path = |number: usize| options.found.join(format!("{number:02}.json"));
    let write = |number: usize, different: &Different| {
        let path = path(number);
        std::fs::write(&path, format!("{}\n", different.scene))
            .with_context(|| format!("writing {}", path.display()))
    };
    // They are there as they were found before each becomes smaller, which can take long.
    found.iter().enumerate().try_for_each(|(number, different)| write(number, different))?;
    for (number, different) in found.into_iter().enumerate() {
        let different = shrink(&options.sides, different)?;
        write(number, &different)?;
        println!("{}: {different}", path(number).display());
    }
    if count > 0 {
        println!("{count} shapes are drawn differently; the first are in {}", options.found.display());
    }
    Ok(count == 0)
}
