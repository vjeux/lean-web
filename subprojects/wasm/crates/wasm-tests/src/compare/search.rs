//! Looking for a case in which two sides differ: on every processor until the time is over, and a smaller case where one was found.

use std::collections::{BTreeMap, HashSet};
use std::hash::{DefaultHasher, Hash as _, Hasher as _};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};
use serde_json::Value;

use crate::binary::Random;

/// The most differences that a search looks for.
const FINDS: usize = 20;

/// How long a difference may be made smaller.
const SMALLER: Duration = Duration::from_secs(60);

/// What came of a case.
pub enum Compared {
    /// Both ended like this.
    Alike(String),
    /// The engine does otherwise, as this row of the disagreements says.
    Known(&'static str),
    /// One of them took too long or too much memory, so there is nothing to compare.
    NoAnswer(String),
    Different(Difference),
}

pub struct Difference {
    /// What differs: while a case is made smaller, this stays.
    pub what: String,
    pub ours: Value,
    pub theirs: Value,
}

impl std::fmt::Display for Difference {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let short = |value: &Value| value.to_string().chars().take(500).collect::<String>();
        write!(f, "{}\n  here  {}\n  there {}", self.what, short(&self.ours), short(&self.theirs))
    }
}

/// What a search needs of a comparison.
pub trait Comparing {
    /// A case, from the choices of a generator. It says its `kind`.
    fn case(&self, random: &mut Random) -> Value;

    /// What comes of it, once for each engine that is asked.
    fn compare(&mut self, case: &Value) -> Result<Vec<Compared>>;
}

/// How a search goes: where its cases begin, for how many seconds, and where it writes what it finds.
pub struct Search<'a> {
    pub seed: u64,
    pub seconds: u64,
    pub found: &'a Path,
    /// What makes two cases the same one, of which only one counts as another case: a field of theirs.
    pub field: &'static str,
}

/// What one thread of a search has seen: how each case ended, since a comparison is worth what it reaches, and a number for each of them, since a count says nothing when they are the same.
#[derive(Default)]
struct Seen {
    ends: BTreeMap<String, usize>,
    others: HashSet<u64>,
    /// How many both sides have answered.
    answered: usize,
    /// How many each row of the disagreements explains.
    known: BTreeMap<&'static str, usize>,
}

impl Search<'_> {
    /// Look for differences on every processor until the time is over. Whether there is none.
    pub fn run<C: Comparing>(&self, sides: impl Fn() -> C + Sync, left_out: &[&str]) -> Result<bool> {
        println!("seed {}, {} seconds", self.seed, self.seconds);
        std::fs::create_dir_all(self.found).with_context(|| format!("making {}", self.found.display()))?;
        let end = Instant::now() + Duration::from_secs(self.seconds);
        let all: Mutex<Seen> = Mutex::default();
        let finds = AtomicUsize::new(0);
        // Two processes for each: one of them waits for the other.
        let threads = processors::share().div_ceil(2);
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads)
                .map(|thread| {
                    let (all, finds, sides) = (&all, &finds, &sides);
                    scope.spawn(move || -> Result<()> {
                        let own = self.look(thread, end, finds, &mut sides())?;
                        let mut all = all.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                        let Seen { ends, others, answered, known } = own;
                        ends.into_iter()
                            .for_each(|(what, count)| *all.ends.entry(what).or_default() += count);
                        known
                            .into_iter()
                            .for_each(|(row, count)| *all.known.entry(row).or_default() += count);
                        all.others.extend(others);
                        all.answered += answered;
                        Ok(())
                    })
                })
                .collect();
            for worker in workers {
                worker.join().map_err(|_| anyhow::anyhow!("a thread of the search ended"))??;
            }
            Ok::<_, anyhow::Error>(())
        })?;
        let Seen { ends, others, answered, known } =
            all.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
        println!(
            "{} cases, {} of them with other {}:",
            ends.values().sum::<usize>(),
            others.len(),
            self.field
        );
        ends.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
        let finds = finds.into_inner();
        let mut compared = conformance::Compared::of(Path::new("."), (answered, finds), known)?;
        if !left_out.is_empty() {
            compared = compared.without(Path::new("."), left_out.iter().copied())?;
        }
        println!("{answered} answered by both: {}", compared.shown());
        compared.say()?;
        if finds > 0 {
            println!("{finds} differences, in {}", self.found.display());
        }
        Ok(finds == 0)
    }

    fn write(&self, name: String, case: &Value) -> Result<PathBuf> {
        let path = self.found.join(name);
        std::fs::write(&path, serde_json::to_string(case)?)
            .with_context(|| format!("writing {}", path.display()))?;
        Ok(path)
    }

    fn look(
        &self,
        thread: usize,
        end: Instant,
        finds: &AtomicUsize,
        sides: &mut impl Comparing,
    ) -> Result<Seen> {
        let mut own = Seen::default();
        let first = self.seed.wrapping_mul(1 << 40).wrapping_add((thread as u64) << 28);
        for number in 0.. {
            if Instant::now() >= end || finds.load(Ordering::Relaxed) >= FINDS {
                break;
            }
            let mut random = Random::new(first.wrapping_add(number));
            let case = sides.case(&mut random);
            let mut hasher = DefaultHasher::new();
            case[self.field].to_string().hash(&mut hasher);
            own.others.insert(hasher.finish());
            let kind = case["kind"].as_str().unwrap_or_default().to_string();
            let mut is_written = false;
            for compared in sides.compare(&case)? {
                own.answered += 1;
                let ended = match compared {
                    Compared::Alike(what) => what,
                    Compared::Known(row) => {
                        *own.known.entry(row).or_default() += 1;
                        row.to_string()
                    }
                    Compared::NoAnswer(why) => {
                        own.answered -= 1;
                        // One that is too much for a side is worth a look, too.
                        self.write(format!("no-answer-{thread}-{number}.json"), &case)?;
                        format!("no answer, {why}")
                    }
                    Compared::Different(difference) => {
                        // What another engine has of the same case is found again when this one is repaired.
                        if !std::mem::replace(&mut is_written, true) {
                            let number = finds.fetch_add(1, Ordering::Relaxed);
                            let (case, difference) =
                                smaller(sides, random.tape.clone(), case.clone(), difference)?;
                            let path = self.write(format!("{number:02}.json"), &case)?;
                            println!("{}: {difference}", path.display());
                        }
                        "different".to_string()
                    }
                };
                *own.ends.entry(format!("{kind}: {ended}")).or_default() += 1;
            }
        }
        Ok(own)
    }
}

/// The same difference with fewer choices, or with smaller ones.
fn smaller(
    sides: &mut impl Comparing,
    mut tape: Vec<u64>,
    first: Value,
    difference: Difference,
) -> Result<(Value, Difference)> {
    let mut best = (first, difference);
    let end = Instant::now() + SMALLER;
    let mut size = tape.len();
    while size > 0 {
        let mut at = 0;
        while at < tape.len() {
            if Instant::now() >= end {
                return Ok(best);
            }
            let to = (at + size).min(tape.len());
            let without = [&tape[..at], &tape[to..]].concat();
            let zeros = [&tape[..at], &vec![0; to - at][..], &tape[to..]].concat();
            let mut is_shorter = false;
            for next in [without, zeros] {
                if next == tape {
                    continue;
                }
                let case = sides.case(&mut Random::again(next.clone()));
                let same = sides.compare(&case)?.into_iter().find_map(|compared| match compared {
                    Compared::Different(difference) if difference.what == best.1.what => Some(difference),
                    _ => None,
                });
                if let Some(difference) = same {
                    is_shorter = next.len() < tape.len();
                    (tape, best) = (next, (case, difference));
                    break;
                }
            }
            if !is_shorter {
                at = to;
            }
        }
        size /= 2;
    }
    Ok(best)
}

/// Compare the cases in these files again. Whether none differs.
pub fn again(sides: &mut impl Comparing, paths: &[PathBuf]) -> Result<bool> {
    let mut good = true;
    for path in paths {
        let shown = path.display();
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {shown}"))?;
        let case = serde_json::from_str(&text).with_context(|| format!("reading {shown}"))?;
        for compared in sides.compare(&case)? {
            match compared {
                Compared::Alike(what) => println!("{shown}: alike, {what}"),
                Compared::Known(row) => println!("{shown}: known, {row}"),
                Compared::NoAnswer(why) => println!("{shown}: no answer, {why}"),
                Compared::Different(difference) => {
                    println!("{shown}: {difference}");
                    good = false;
                }
            }
        }
    }
    Ok(good)
}
