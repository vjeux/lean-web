//! Fonts that nobody made, with the outlines of TrueType (spec 064 FR2, FR3): glyphs of random points, glyphs made of others in every way that `glyf` has, and the variations of both in every form of `gvar`, with
//! `HVAR`, `avar` and metrics of every glyph. A font is the same for a seed.
//!
//! What a row of `docs/disagreements.md` is about isn't here: components that are placed by phantom points, offsets that are scaled with a matrix that turns, and a glyph with `USE_MY_METRICS` whose advance
//! in `hmtx` isn't that of the component whose metrics it has, or whose component has no variations. And what `docs/open-points.md` is about: deltas without points of their own where no others share any.

use crate::engines::{Random, sfnt, u16s, u32s};
use crate::programs::{FREE, Kind, Programs, program};

/// How many glyphs a font has, and how many of them are points alone; the first one is empty.
const GLYPHS: usize = 18;
const SIMPLE: usize = 9;

pub fn words(numbers: &[i64]) -> Vec<u8> {
    let mut out = Vec::new();
    u16s(&mut out, numbers);
    out
}

pub fn longs(numbers: &[i64]) -> Vec<u8> {
    let mut out = Vec::new();
    u32s(&mut out, numbers);
    out
}

/// What a glyph is for its variations and for others that have it as a component: how many points it has alone and with its components, and how many things its deltas are for before the phantom points.
#[derive(Clone, Copy, Default)]
struct Made {
    points: usize,
    contours: usize,
    varied: usize,
    /// Whether it has a component itself.
    depth: usize,
    /// Which glyph's metrics it has, if it is another one's.
    metrics: Option<usize>,
}

/// A coordinate that is this far from the one before: a byte, two, or none at all. The flag's bits for it stand for the x axis.
fn coordinate(r: &mut Random, d: i64, out: &mut Vec<u8>) -> u8 {
    const SHORT: u8 = 0x02;
    const SAME: u8 = 0x10;
    if d == 0 && r.below(4) > 0 {
        return SAME;
    }
    if d.abs() < 256 && r.below(8) > 0 {
        out.push(d.unsigned_abs() as u8);
        return if d >= 0 { SHORT | SAME } else { SHORT };
    }
    u16s(out, &[d]);
    0
}

/// A glyph of contours, with a program if the font has some.
fn simple(r: &mut Random, programs: Option<&Programs>) -> (Vec<u8>, Made) {
    let contours = 1 + r.below(4);
    let (mut ends, mut points) = (Vec::new(), Vec::new());
    let (mut x, mut y) = (r.signed(500), r.signed(500));
    for _ in 0..contours {
        for _ in 0..[1, 2, 3 + r.below(8)][r.below(8).min(2)] {
            let far = [0, 12, 200, 700][r.below(4)];
            (x, y) = ((x + r.signed(far)).clamp(-4000, 4000), (y + r.signed(far)).clamp(-4000, 4000));
            points.push((x, y, r.below(2) == 0));
        }
        ends.push(points.len() as i64 - 1);
    }
    let (mut flags, mut xs, mut ys) = (Vec::new(), Vec::new(), Vec::new());
    let mut before = (0, 0);
    for &(x, y, is_on) in &points {
        let across = coordinate(r, x - before.0, &mut xs);
        let up = coordinate(r, y - before.1, &mut ys) << 1;
        flags.push(u8::from(is_on) | across | up);
        before = (x, y);
    }
    let bound = |pick: fn(i64, i64) -> i64, of: fn(&(i64, i64, bool)) -> i64| {
        points.iter().map(of).reduce(pick).unwrap_or(0)
    };
    let bounds = [
        bound(i64::min, |p| p.0),
        bound(i64::min, |p| p.1),
        bound(i64::max, |p| p.0),
        bound(i64::max, |p| p.1),
    ];
    let mut out = words(&[contours as i64]);
    u16s(&mut out, &bounds);
    u16s(&mut out, &ends);
    let own = instructions(r, programs, points.len(), contours);
    u16s(&mut out, &[own.len() as i64]);
    out.extend(own);
    // the same flag again and again can be there once, with how often it is there again
    let mut k = 0;
    while k < flags.len() {
        let same = flags[k..].iter().take_while(|flag| **flag == flags[k]).count();
        let again = if same > 1 && r.below(4) > 0 { r.below(same) } else { 0 };
        if again > 0 {
            out.extend([flags[k] | 0x08, again as u8])
        } else {
            out.push(flags[k])
        }
        k += 1 + again;
    }
    out.extend(xs);
    out.extend(ys);
    (out, Made { points: points.len(), contours, varied: points.len(), depth: 0, metrics: None })
}

/// The program of a glyph, and none for one in ten.
fn instructions(r: &mut Random, programs: Option<&Programs>, points: usize, contours: usize) -> Vec<u8> {
    match programs {
        Some(own) if r.below(10) > 0 => program(r, own, Kind::Glyph { points, contours }),
        _ => Vec::new(),
    }
}

/// A glyph of others, which come before it.
fn composite(r: &mut Random, others: &[Made], programs: Option<&Programs>) -> (Vec<u8>, Made) {
    let mut out = words(&[-1]);
    u16s(&mut out, &[r.signed(300), r.signed(300), 300 + r.signed(300), 300 + r.signed(300)]);
    let count = 1 + r.below(3);
    let mut made = Made { points: 0, contours: 0, varied: count, depth: 0, metrics: None };
    let is_instructed = programs.is_some() && r.below(2) == 0;
    for k in 0..count {
        let glyph = r.below(others.len());
        let part = others[glyph];
        let mut flags: i64 = if k + 1 < count { 0x20 } else { 0 };
        flags |= if is_instructed { 0x100 } else { 0 };
        flags |= [0, 0x04, 0x400][r.below(3)];
        let is_matched = made.points > 0 && part.points > 0 && r.below(4) == 0;
        let (a, b) = if is_matched {
            (r.below(made.points) as i64, r.below(part.points) as i64)
        } else {
            flags |= 0x02;
            let far = [0, 100, 600][r.below(3)];
            (r.signed(far), r.signed(far))
        };
        let fits = if is_matched {
            a < 256 && b < 256
        } else {
            (-128..128).contains(&a) && (-128..128).contains(&b)
        };
        let scale = |r: &mut Random| [0x4000, 0x2000, r.signed(0x7FFF)][r.below(3)];
        let (mut matrix, mut is_turned) = (Vec::new(), false);
        match r.below(6) {
            0 => {
                flags |= 0x08;
                matrix.push(scale(r));
                is_turned = matrix[0] < 0;
            }
            1 => {
                flags |= 0x40;
                matrix.extend([scale(r), scale(r)]);
                is_turned = matrix.iter().any(|n| *n < 0);
            }
            2 => {
                flags |= 0x80;
                matrix.extend((0..4).map(|_| r.signed(0x7FFF)));
                is_turned = true;
            }
            _ => {}
        }
        if !is_turned {
            flags |= [0, 0, 0x800, 0x1000, 0x1800][r.below(5)];
            if r.below(3) == 0 {
                flags |= 0x200;
                made.metrics = Some(part.metrics.unwrap_or(glyph));
            }
        }
        if !fits || r.below(3) == 0 {
            flags |= 0x01;
        }
        u16s(&mut out, &[flags, glyph as i64]);
        if flags & 0x01 != 0 {
            u16s(&mut out, &[a, b])
        } else {
            out.extend([a as u8, b as u8])
        }
        u16s(&mut out, &matrix);
        made.points += part.points;
        made.contours += part.contours;
        made.depth = made.depth.max(part.depth + 1);
    }
    if is_instructed {
        let own = instructions(r, programs, made.points, made.contours);
        u16s(&mut out, &[own.len() as i64]);
        out.extend(own);
    }
    (out, made)
}

/// Numbers of points, packed: each run has a byte for its kind and length, and says how far each number is from the one before.
fn packed_points(r: &mut Random, points: &[usize]) -> Vec<u8> {
    let mut out = if points.len() < 128 && r.below(5) > 0 {
        vec![points.len() as u8]
    } else {
        words(&[0x8000 | points.len() as i64])
    };
    let (mut k, mut before) = (0, 0);
    while k < points.len() {
        let count = 1 + r.below((points.len() - k).min(20));
        let steps: Vec<usize> = points[k..k + count]
            .iter()
            .map(|p| {
                let d = p - before;
                before = *p;
                d
            })
            .collect();
        if steps.iter().any(|d| *d > 255) || r.below(5) == 0 {
            out.push(0x80 | (count - 1) as u8);
            steps.iter().for_each(|d| u16s(&mut out, &[*d as i64]));
        } else {
            out.push((count - 1) as u8);
            out.extend(steps.iter().map(|d| *d as u8));
        }
        k += count;
    }
    out
}

/// Deltas, packed: runs of zeros, of bytes and of words.
fn packed_deltas(r: &mut Random, deltas: &[i64]) -> Vec<u8> {
    let (mut out, mut k) = (Vec::new(), 0);
    while k < deltas.len() {
        let zeros = deltas[k..].iter().take_while(|d| **d == 0).count().min(64);
        if zeros > 0 && r.below(4) > 0 {
            out.push(0x80 | (zeros - 1) as u8);
            k += zeros;
            continue;
        }
        let run = &deltas[k..k + 1 + r.below((deltas.len() - k).min(30))];
        if run.iter().all(|d| (-128..128).contains(d)) && r.below(5) > 0 {
            out.push((run.len() - 1) as u8);
            out.extend(run.iter().map(|d| *d as u8));
        } else {
            out.push(0x40 | (run.len() - 1) as u8);
            u16s(&mut out, run);
        }
        k += run.len();
    }
    out
}

/// A peak on each axis that isn't 0 on all of them.
pub fn peak(r: &mut Random, axes: usize) -> Vec<i64> {
    loop {
        let all: Vec<i64> = (0..axes).map(|_| [0, 0x4000, -0x4000, r.signed(0x4000)][r.below(4)]).collect();
        if all.iter().any(|n| *n != 0) {
            return all;
        }
    }
}

/// Some of the numbers below `n`, in order; at least one.
fn some(r: &mut Random, n: usize) -> Vec<usize> {
    let of = 1 + r.below(4);
    let mut all: Vec<usize> = (0..n).filter(|_| r.below(4) < of).collect();
    if all.is_empty() {
        all.push(r.below(n));
    }
    all
}

/// The variations of one glyph, whose deltas are for `n` things, the phantom points among them, in two lists for x and y; or of the control values, in one. `before` is what stands before them.
fn variations(r: &mut Random, axes: usize, shared: usize, n: usize, lists: usize, before: &[i64]) -> Vec<u8> {
    let count = 1 + r.below(4);
    let of_all = if r.below(2) == 0 { Some(some(r, n)) } else { None };
    let (mut heads, mut data) = (Vec::new(), Vec::new());
    if let Some(points) = &of_all {
        data.extend(packed_points(r, points));
    }
    for _ in 0..count {
        let (mut index, mut tuples) = (0, Vec::new());
        let own = if shared > 0 && r.below(2) == 0 {
            index |= r.below(shared) as i64;
            None
        } else {
            index |= 0x8000;
            let own = peak(r, axes);
            u16s(&mut tuples, &own);
            Some(own)
        };
        // a region around the peak, on one side of 0 on each axis
        if let Some(own) = own.filter(|_| r.below(3) == 0) {
            index |= 0x4000;
            let mut ends = (Vec::new(), Vec::new());
            for p in own {
                let (least, most) = match p {
                    0 => (0, 0),
                    p if p > 0 => (r.below(p as usize) as i64, p + r.below((0x4001 - p) as usize) as i64),
                    p => (p - r.below((0x4001 + p) as usize) as i64, -(r.below(-p as usize) as i64)),
                };
                ends.0.push(least);
                ends.1.push(most);
            }
            u16s(&mut tuples, &ends.0);
            u16s(&mut tuples, &ends.1);
        }
        let mut part = Vec::new();
        let points = if of_all.is_some() && r.below(2) == 0 {
            of_all.as_ref().map(Vec::len)
        } else if r.below(3) == 0 {
            // no number at all stands for all points
            index |= 0x2000;
            part.push(0);
            None
        } else {
            index |= 0x2000;
            let own = some(r, n);
            part.extend(packed_points(r, &own));
            Some(own.len())
        };
        let far = [3, 100, 400][r.below(3)];
        for _ in 0..lists {
            let deltas: Vec<i64> =
                (0..points.unwrap_or(n)).map(|_| if r.below(3) == 0 { 0 } else { r.signed(far) }).collect();
            part.extend(packed_deltas(r, &deltas));
        }
        u16s(&mut heads, &[part.len() as i64, index]);
        heads.extend(tuples);
        data.extend(part);
    }
    let flag = if of_all.is_some() { 0x8000 } else { 0 };
    // FreeType refuses a `cvar` with less than four bytes of data for each tuple (`docs/disagreements.md`)
    if lists == 1 {
        data.resize(data.len().max(4 * count), 0);
    }
    let first = (2 * before.len() + 4 + heads.len()) as i64;
    [words(before), words(&[flag | count as i64, first]), heads, data].concat()
}

fn gvar(r: &mut Random, axes: usize, glyphs: &[Made]) -> Vec<u8> {
    let shared: Vec<Vec<i64>> = (0..r.below(4)).map(|_| peak(r, axes)).collect();
    let mut data: Vec<Vec<u8>> = Vec::new();
    let is_plain = glyphs.iter().all(|made| made.metrics.is_none());
    for made in glyphs {
        let mut own = if is_plain && r.below(5) == 0 {
            Vec::new()
        } else {
            variations(r, axes, shared.len(), made.varied + 4, 2, &[])
        };
        own.resize(own.len().div_ceil(2) * 2, 0);
        data.push(own);
    }
    let is_long = r.below(2) == 0;
    let tuples = 20 + (glyphs.len() + 1) * if is_long { 4 } else { 2 };
    let first = tuples + 2 * axes * shared.len();
    let mut out = words(&[1, 0, axes as i64, shared.len() as i64]);
    u32s(&mut out, &[tuples as i64]);
    u16s(&mut out, &[glyphs.len() as i64, i64::from(is_long)]);
    u32s(&mut out, &[first as i64]);
    let mut at = 0;
    for length in data.iter().map(Vec::len).chain([0]) {
        if is_long {
            u32s(&mut out, &[at])
        } else {
            u16s(&mut out, &[at / 2])
        }
        at += length as i64;
    }
    shared.iter().for_each(|tuple| u16s(&mut out, tuple));
    data.iter().for_each(|own| out.extend(own));
    out
}

/// What `HVAR` adds to the advance of each glyph, in regions of its own.
pub fn hvar(r: &mut Random, axes: usize, glyphs: usize) -> Vec<u8> {
    let regions = 1 + r.below(3);
    let mut list = words(&[axes as i64, regions as i64]);
    for _ in 0..regions {
        for p in peak(r, axes) {
            u16s(&mut list, &[p.min(0), p, p.max(0)]);
        }
    }
    let mut part = words(&[glyphs as i64, 1, regions as i64]);
    u16s(&mut part, &(0..regions as i64).collect::<Vec<_>>());
    for _ in 0..glyphs {
        u16s(&mut part, &[r.signed(300)]);
        part.extend((1..regions).map(|_| r.below(256) as u8));
    }
    let store =
        [words(&[1]), longs(&[12]), words(&[1]), longs(&[12 + list.len() as i64]), list, part].concat();
    [words(&[1, 0]), longs(&[20, 0, 0, 0]), store].concat()
}

/// Maps of the normalized places: from -1 to 1, through 0, with some places between.
pub fn avar(r: &mut Random, axes: usize) -> Vec<u8> {
    let mut out = words(&[1, 0, 0, axes as i64]);
    for _ in 0..axes {
        let mut all = vec![(-0x4000, -0x4000), (0, 0), (0x4000, 0x4000)];
        for _ in 0..r.below(3) {
            let (from, to) = (1 + r.below(0x3FFF) as i64, r.below(0x4001) as i64);
            let sign = if r.below(2) == 0 { 1 } else { -1 };
            all.push((sign * from, sign * to));
        }
        all.sort();
        all.dedup_by_key(|pair| pair.0);
        // what is mapped has to be in order too
        let mut to: Vec<i64> = all.iter().map(|pair| pair.1).collect();
        to.sort();
        u16s(&mut out, &[all.len() as i64]);
        all.iter().zip(to).for_each(|(pair, to)| u16s(&mut out, &[pair.0, to]));
    }
    out
}

/// Axes with their ends, in `fvar`.
pub fn axes_of(r: &mut Random, axes: usize) -> Vec<u8> {
    let mut fvar = words(&[1, 0, 16, 2, axes as i64, 20, 0, 4 + 4 * axes as i64]);
    for tag in [b"wght", b"wdth", b"slnt"].iter().take(axes) {
        fvar.extend(*tag);
        let usual = r.signed(300);
        fvar.extend(longs(&[
            (usual - 1 - r.below(900) as i64) << 16,
            usual << 16,
            (usual + 1 + r.below(900) as i64) << 16,
        ]));
        u16s(&mut fvar, &[0, 256]);
    }
    fvar
}

/// A font without programs.
pub fn font(seed: u64) -> Vec<u8> {
    font_of(&mut Random::new(seed), None)
}

/// A font with programs of all three kinds, and the other tables that engines look at for them: `cvt ` and `cvar`, `gasp`, `hdmx`, `OS/2` for the phantom points, `post`, and vertical metrics.
pub fn instructed(seed: u64) -> Vec<u8> {
    let mut r = Random::new(seed);
    let functions: Vec<i64> =
        (0..r.below(5) as i64).map(|k| if r.below(8) == 0 { 20 + 7 * k } else { k }).collect();
    let mut instructions: Vec<u8> = (0..r.below(3)).map(|_| FREE[r.below(FREE.len())]).collect();
    instructions.dedup();
    let programs = Programs {
        values: r.below(20),
        storage: r.below(12),
        twilight: [r.below(12), r.below(12), 20 + r.below(60)][r.below(3)],
        functions,
        instructions,
        axes: 0,
        seldom: [20, 200, 100_000][r.below(3)],
    };
    font_of(&mut r, Some(programs))
}

fn font_of(r: &mut Random, programs: Option<Programs>) -> Vec<u8> {
    // a font with programs has axes less often, and never more than two
    let axes = if programs.is_some() { [0, 0, 1, 2][r.below(4)] } else { 1 + r.below(3) };
    let programs = programs.map(|own| Programs { axes, ..own });
    let programs = programs.as_ref();
    let (mut glyphs, mut all) = (vec![(Vec::new(), Made::default())], vec![Made::default()]);
    for k in 1..GLYPHS {
        let (mut data, made) = if k < SIMPLE { simple(r, programs) } else { composite(r, &all, programs) };
        data.resize(data.len().div_ceil(4) * 4, 0);
        glyphs.push((data, made));
        all.push(made);
    }
    let (mut loca, mut glyf) = (Vec::new(), Vec::new());
    for (data, _) in &glyphs {
        u32s(&mut loca, &[glyf.len() as i64]);
        glyf.extend(data);
    }
    u32s(&mut loca, &[glyf.len() as i64]);
    let fvar = axes_of(r, axes);
    // a glyph whose left side is not where its points begin, and fewer advances than glyphs
    let advances = if all.iter().all(|made| made.metrics.is_none()) { 1 + r.below(GLYPHS) } else { GLYPHS };
    let widths: Vec<i64> = (0..GLYPHS).map(|_| r.below(1500) as i64).collect();
    let mut hmtx = Vec::new();
    for (k, (data, made)) in glyphs.iter().enumerate() {
        if k < advances {
            u16s(&mut hmtx, &[widths[made.metrics.unwrap_or(k)]]);
        }
        let least = data.get(2..4).map_or(0, |b| i64::from(i16::from_be_bytes([b[0], b[1]])));
        u16s(&mut hmtx, &[least + [0, 0, r.signed(50)][r.below(3)]]);
    }
    let units = [1000, 2048, 16 + r.below(4000) as i64][r.below(3)];
    let flags = if programs.is_some() && r.below(3) > 0 { 8 } else { 0 };
    let mut head = words(&[1, 0, 0, 0, 0, 0, 0x5F0F, 0x3CF5, flags, units]);
    u16s(&mut head, &[0, 0, 0, 0, 0, 0, 0, 0, -4000, -4000, 4000, 4000, 0, 8, 2, 1, 0]);
    let hhea = words(&[1, 0, 800, -200, 0, 1500, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, advances as i64]);
    let most = all.iter().map(|made| made.points).max().unwrap_or(0) as i64;
    let depth = all.iter().map(|made| made.depth).max().unwrap_or(0) as i64;
    let [twilight, storage, functions, own] = programs.map_or([0; 4], |own| {
        // seldom it says that there are fewer than it defines
        let less = |r: &mut Random, n: usize| if r.below(20) == 0 { n.saturating_sub(1) } else { n };
        let (functions, others) = (less(r, own.functions.len()), less(r, own.instructions.len()));
        [own.twilight, own.storage, functions, others].map(|n| n as i64)
    });
    let size = if programs.is_some() && r.below(8) > 0 { 1000 } else { 0 };
    let maxp = words(&[
        1,
        0,
        GLYPHS as i64,
        50,
        4,
        most,
        300,
        2,
        twilight,
        storage,
        functions,
        own,
        200,
        size,
        3,
        depth,
    ]);
    let mut tables =
        vec![("glyf", glyf), ("head", head), ("hhea", hhea), ("hmtx", hmtx), ("loca", loca), ("maxp", maxp)];
    if axes > 0 {
        tables.extend([("fvar", fvar), ("gvar", gvar(r, axes, &all))]);
        if r.below(2) == 0 {
            tables.push(("HVAR", hvar(r, axes, GLYPHS)));
        }
        if r.below(2) == 0 {
            tables.push(("avar", avar(r, axes)));
        }
    }
    if let Some(own) = programs {
        beside(r, own, &mut tables);
    }
    sfnt(&mut tables)
}

/// The tables of programs, and those that engines look at for them.
fn beside(r: &mut Random, own: &Programs, tables: &mut Vec<(&'static str, Vec<u8>)>) {
    let far = [100, 2000][r.below(2)];
    let values: Vec<i64> = (0..own.values).map(|_| r.signed(far)).collect();
    tables.push(("fpgm", program(r, own, Kind::Font)));
    tables.push(("prep", program(r, own, Kind::Values)));
    if !values.is_empty() {
        tables.push(("cvt ", words(&values)));
        if own.axes > 0 && r.below(2) == 0 {
            tables.push(("cvar", variations(r, own.axes, 0, values.len(), 1, &[1, 0])));
        }
    }
    if r.below(2) == 0 {
        // the ends of the ranges, and what is wanted in each
        let mut ends: Vec<i64> = (0..r.below(3)).map(|_| 8 + r.below(60) as i64).chain([0xFFFF]).collect();
        ends.sort_unstable();
        ends.dedup();
        let mut gasp = words(&[r.below(2) as i64, ends.len() as i64]);
        ends.iter().for_each(|end| u16s(&mut gasp, &[*end, r.below(16) as i64]));
        tables.push(("gasp", gasp));
    }
    if r.below(3) == 0 {
        // records of 20 bytes for 18 glyphs
        let sizes: Vec<u8> = (8..40).filter(|_| r.below(3) == 0).collect();
        let mut hdmx = [words(&[0, sizes.len() as i64]), longs(&[(GLYPHS as i64 + 5) / 4 * 4])].concat();
        for size in sizes {
            hdmx.extend([size, 255]);
            hdmx.extend((0..(GLYPHS + 5) / 4 * 4 - 2).map(|_| r.below(60) as u8));
        }
        tables.push(("hdmx", hdmx));
    }
    if r.below(4) > 0 {
        let mut os2 = vec![0; 39];
        (os2[34], os2[35]) = (r.signed(1500), r.signed(900));
        tables.push(("OS/2", words(&os2)));
    }
    if r.below(2) == 0 {
        let mut post = longs(&[0x30000, 0, 0, i64::from(r.below(4) == 0)]);
        post.extend(longs(&[0; 4]));
        tables.push(("post", post));
    }
    if r.below(3) == 0 {
        let advances = 1 + r.below(GLYPHS);
        tables.push((
            "vhea",
            words(&[1, 0, 500, -500, 0, 1000, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, advances as i64]),
        ));
        let mut vmtx = Vec::new();
        for k in 0..GLYPHS {
            if k < advances {
                u16s(&mut vmtx, &[r.below(2000) as i64]);
            }
            u16s(&mut vmtx, &[r.signed(400)]);
        }
        tables.push(("vmtx", vmtx));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR2, FR3: a font is the same for a seed, and its numbers are packed as the pages say: 300 points that are 1 apart, and deltas that have a run of zeros.
    #[test]
    fn outlines_of_seeds() {
        assert_eq!(font(3), font(3));
        assert_ne!(font(3), font(4));
        let mut r = Random::new(1);
        let all: Vec<usize> = (0..300).collect();
        let packed = packed_points(&mut r, &all);
        assert_eq!(packed[..2], [0x81, 0x2C]);
        let (mut at, mut read, mut now) = (2, Vec::new(), 0);
        while at < packed.len() {
            let (size, count) = (1 + usize::from(packed[at] >> 7), 1 + usize::from(packed[at] & 0x7F));
            for k in 0..count {
                now += packed[at + 1 + k * size..][..size].iter().fold(0, |n, b| n << 8 | usize::from(*b));
                read.push(now);
            }
            at += 1 + count * size;
        }
        assert_eq!(read, all);
        let deltas = [0, 0, 0, 5, -300, 0, 7];
        let packed = packed_deltas(&mut r, &deltas);
        let (mut at, mut read) = (0, Vec::new());
        while at < packed.len() {
            let (kind, count) = (packed[at] >> 6, 1 + usize::from(packed[at] & 0x3F));
            at += 1;
            for _ in 0..count {
                match kind {
                    2 => read.push(0),
                    1 => {
                        read.push(i64::from(i16::from_be_bytes([packed[at], packed[at + 1]])));
                        at += 2;
                    }
                    _ => {
                        read.push(i64::from(packed[at] as i8));
                        at += 1;
                    }
                }
            }
        }
        assert_eq!(read, deltas);
    }
}
