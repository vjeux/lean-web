//! ASTC in two dimensions (Khronos Data Format Specification, §23), read from the tables of the text and not from the Lean that it is compared with.

use std::collections::BTreeMap;

use super::{Choice, Decoded, Texel, half, linear};

/// The sizes of a block (§23.8).
pub const FOOTPRINTS: [(usize, usize); 14] = [
    (4, 4),
    (5, 4),
    (5, 5),
    (6, 5),
    (6, 6),
    (8, 5),
    (8, 6),
    (10, 5),
    (10, 6),
    (8, 8),
    (10, 8),
    (10, 10),
    (12, 10),
    (12, 12),
];

/// The size of a block of ASTC in the name of its format.
pub fn footprint(format: &str) -> Option<(usize, usize)> {
    let (width, height) = format.strip_prefix("astc-")?.split('-').next()?.split_once('x')?;
    Some((width.parse().ok()?, height.parse().ok()?))
}

/// The bits of a block from `high` down to `low`.
fn slice(block: u128, high: u32, low: u32) -> u32 {
    ((block >> low) & ((1 << (high - low + 1)) - 1)) as u32
}

/// How many trits, quints and bits each value of a range has (§23.12).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Range {
    trits: u32,
    quints: u32,
    bits: u32,
}

const fn range(trits: u32, quints: u32, bits: u32) -> Range {
    Range { trits, quints, bits }
}

/// The ranges of the colors, the largest one first: the first one that fits is taken (§23.21).
const COLORS: [Range; 17] = [
    range(0, 0, 8),
    range(1, 0, 6),
    range(0, 1, 5),
    range(0, 0, 7),
    range(1, 0, 5),
    range(0, 1, 4),
    range(0, 0, 6),
    range(1, 0, 4),
    range(0, 1, 3),
    range(0, 0, 5),
    range(1, 0, 3),
    range(0, 1, 2),
    range(0, 0, 4),
    range(1, 0, 2),
    range(0, 1, 1),
    range(0, 0, 3),
    range(1, 0, 1),
];

/// The ranges of the weights by ρ, with P of 0 and of 1 (table `astc-weight-range-encodings`). ρ is never 0 or 1.
const WEIGHTS: [[Range; 6]; 2] = [
    [range(0, 0, 1), range(1, 0, 0), range(0, 0, 2), range(0, 1, 0), range(1, 0, 1), range(0, 0, 3)],
    [range(0, 1, 1), range(1, 0, 2), range(0, 0, 4), range(0, 1, 2), range(1, 0, 3), range(0, 0, 5)],
];

impl Range {
    /// How many bits so many values take: “8 + 5 × n” for five with trits, “7 + 3 × n” for three with quints, and as many of the last ones as there are values.
    fn size(self, count: u32) -> u32 {
        (count * 8 * self.trits).div_ceil(5) + (count * 7 * self.quints).div_ceil(3) + count * self.bits
    }
}

/// The five trits of the bits `T` (§23.12).
fn trits(t: u32) -> [u32; 5] {
    let bits = |of: u32, high: u32, low: u32| (of >> low) & ((1 << (high - low + 1)) - 1);
    let (c, t4, t3) = match (bits(t, 4, 2), bits(t, 6, 5)) {
        (7, _) => (bits(t, 7, 5) << 2 | bits(t, 1, 0), 2, 2),
        (_, 3) => (bits(t, 4, 0), 2, bits(t, 7, 7)),
        (_, own) => (bits(t, 4, 0), bits(t, 7, 7), own),
    };
    // “t0 = { C[3], C[2]&~C[3] }”: a 1 above a 1 is none.
    let pair = |high: u32, low: u32| bits(c, high, high) << 1 | (bits(c, low, low) & !bits(c, high, high));
    let (t2, t1, t0) = match (bits(c, 1, 0), bits(c, 3, 2)) {
        (3, _) => (2, bits(c, 4, 4), pair(3, 2)),
        (own, 3) => (2, 2, own),
        (_, own) => (bits(c, 4, 4), own, pair(1, 0)),
    };
    [t0, t1, t2, t3, t4]
}

/// The three quints of the bits `Q` (§23.12).
fn quints(q: u32) -> [u32; 3] {
    let bits = |high: u32, low: u32| (q >> low) & ((1 << (high - low + 1)) - 1);
    let (middle, top) = (bits(2, 1), bits(6, 5));
    if middle == 3 && top == 0 {
        let lowest = bits(0, 0);
        let without = |bit: u32| bits(bit, bit) & !lowest;
        return [4, 4, lowest << 2 | without(4) << 1 | without(3)];
    }
    let (q2, c) = match middle {
        3 => (4, bits(4, 3) << 3 | (!top & 3) << 1 | bits(0, 0)),
        _ => (top, bits(4, 0)),
    };
    if c & 7 == 5 { [c >> 3 & 3, 4, q2] } else { [c & 7, c >> 3 & 3, q2] }
}

/// The values of a sequence, each as its trit or quint and its bits (§23.12). `bit` gives the bits of the stream, and “unused (higher-order) bits are assumed to be 0”.
fn sequence(of: Range, count: u32, bit: impl Fn(u32) -> u32) -> Vec<(u32, u32)> {
    let end = of.size(count);
    let mut at = 0;
    let mut take = |width: u32| {
        let own = (0..width).filter(|i| at + i < end).fold(0, |own, i| own | bit(at + i) << i);
        at += width;
        own
    };
    // How many bits of T or Q stand behind the bits of each value of a group.
    let pieces: &[u32] = match (of.trits, of.quints) {
        (1, _) => &[2, 2, 1, 2, 1],
        (_, 1) => &[3, 2, 2],
        _ => &[0],
    };
    let mut out = Vec::new();
    while out.len() < count as usize {
        let (mut low, mut packed, mut place) = (Vec::new(), 0, 0);
        for piece in pieces {
            low.push(take(of.bits));
            packed |= take(*piece) << place;
            place += piece;
        }
        let digits: Vec<u32> = match (of.trits, of.quints) {
            (1, _) => trits(packed).to_vec(),
            (_, 1) => quints(packed).to_vec(),
            _ => vec![0],
        };
        out.extend(digits.into_iter().zip(low));
    }
    out.truncate(count as usize);
    out
}

/// “simple bit replication from the most significant bit of the value”
fn replicated(value: u32, from: u32, to: u32) -> u32 {
    (0..to).fold(0, |own, i| own << 1 | (value >> (from - 1 - i % from) & 1))
}

/// The bits of a value in the order in which a table has their letters: `a` is the lowest one.
fn letters(layout: &str, value: u32) -> u32 {
    layout.bytes().fold(0, |own, letter| match letter {
        b'0' => own << 1,
        letter => own << 1 | (value >> (letter - b'a') & 1),
    })
}

/// A color from 0 to 255 (§23.13, table `astc-color-unquantization-parameters`).
fn color(of: Range, (digit, bits): (u32, u32)) -> i32 {
    let (b, c) = match (of.trits, of.quints, of.bits) {
        (1, _, 1) => ("000000000", 204),
        (1, _, 2) => ("b000b0bb0", 93),
        (1, _, 3) => ("cb000cbcb", 44),
        (1, _, 4) => ("dcb000dcb", 22),
        (1, _, 5) => ("edcb000ed", 11),
        (1, _, _) => ("fedcb000f", 5),
        (_, 1, 1) => ("000000000", 113),
        (_, 1, 2) => ("b0000bb00", 54),
        (_, 1, 3) => ("cb0000cbc", 26),
        (_, 1, 4) => ("dcb0000dc", 13),
        (_, 1, _) => ("edcb0000e", 6),
        _ => return replicated(bits, of.bits, 8) as i32,
    };
    let a = letters("aaaaaaaaa", bits);
    ((a & 0x80) | (((digit * c + letters(b, bits)) ^ a) >> 2)) as i32
}

/// A weight from 0 to 64 (§23.16, tables `astc-weight-unquantization-values` and `-parameters`).
fn weight(of: Range, (digit, bits): (u32, u32)) -> u32 {
    let with = |b: &str, c: u32| {
        let a = letters("aaaaaaa", bits);
        (a & 0x20) | (((digit * c + letters(b, bits)) ^ a) >> 2)
    };
    let own = match (of.trits, of.quints, of.bits) {
        (1, _, 0) => [0, 32, 63][digit as usize],
        (_, 1, 0) => [0, 16, 32, 47, 63][digit as usize],
        (1, _, 1) => with("0000000", 50),
        (1, _, 2) => with("b000b0b", 23),
        (1, _, _) => with("cb000cb", 11),
        (_, 1, 1) => with("0000000", 28),
        (_, 1, _) => with("b0000b0", 13),
        _ => replicated(bits, of.bits, 6),
    };
    if own > 32 { own + 1 } else { own }
}

/// The grid of the weights.
struct Grid {
    width: u32,
    height: u32,
    range: Range,
    is_dual: bool,
}

/// The rows of the table `astc-2d-block-mode-layout`: the bits 10 to 0, and the width and the height with the letter whose bits are added to each. `R` and `r` are ρ.
const MODES: [(&str, u32, char, u32, char); 10] = [
    ("DPWWHHr00RR", 4, 'W', 2, 'H'),
    ("DPWWHHr01RR", 8, 'W', 2, 'H'),
    ("DPHHWWr10RR", 2, 'W', 8, 'H'),
    ("DP0HWWr11RR", 2, 'W', 6, 'H'),
    ("DP1WHHr11RR", 2, 'W', 2, 'H'),
    ("DP00HHrRR00", 12, '-', 2, 'H'),
    ("DP01WWrRR00", 2, 'W', 12, '-'),
    ("DP1100rRR00", 6, '-', 10, '-'),
    ("DP1101rRR00", 10, '-', 6, '-'),
    ("HH10WWrRR00", 6, 'W', 6, 'H'),
];

/// The grid of a block mode, or none if the mode is reserved (§23.10).
fn grid(mode: u32) -> Option<Grid> {
    MODES.iter().find_map(|&(layout, width, across, height, down)| {
        let mut fields = BTreeMap::new();
        for (i, letter) in layout.chars().enumerate() {
            let bit = mode >> (10 - i) & 1;
            match letter {
                '0' | '1' if (letter == '1') != (bit == 1) => return None,
                '0' | '1' => {}
                _ => *fields.entry(letter).or_insert(0) = fields.get(&letter).unwrap_or(&0) << 1 | bit,
            }
        }
        let field = |letter: char| fields.get(&letter).copied().unwrap_or(0);
        // “bits ρ2 and ρ1 cannot both be zero, which disambiguates the first five rows from the rest of the table”
        let rho = field('R') << 1 | field('r');
        let range = *WEIGHTS[field('P') as usize].get(rho.checked_sub(2)? as usize)?;
        Some(Grid {
            width: width + field(across),
            height: height + field(down),
            range,
            is_dual: field('D') == 1,
        })
    })
}

/// The function `hash52` (§23.20).
fn hash52(mut p: u32) -> u32 {
    p ^= p >> 15;
    p = p.wrapping_sub(p << 17);
    p = p.wrapping_add(p << 7);
    p = p.wrapping_add(p << 4);
    p ^= p >> 5;
    p = p.wrapping_add(p << 16);
    p ^= p >> 7;
    p ^= p >> 3;
    p ^= p << 6;
    p ^ (p >> 17)
}

/// The partition of a texel (§23.20, `select_partition`), where z is 0.
fn partition(seed: u32, x: u32, y: u32, count: u32, is_small: bool) -> usize {
    let (x, y) = if is_small { (x * 2, y * 2) } else { (x, y) };
    let seed = seed + (count - 1) * 1024;
    let number = hash52(seed);
    let square = |at: u32| (number.rotate_right(at) & 15).pow(2);
    let (one, other) = (if seed & 2 != 0 { 4 } else { 5 }, if count == 3 { 6 } else { 5 });
    let (first, second) = if seed & 1 != 0 { (one, other) } else { (other, one) };
    let of = |i: u32, offset: u32| {
        (((square(8 * i) >> first) * x + (square(8 * i + 4) >> second) * y + (number >> offset)) & 63) as i32
    };
    let own =
        [of(0, 14), of(1, 10), if count < 3 { 0 } else { of(2, 6) }, if count < 4 { 0 } else { of(3, 2) }];
    // The first one of the largest: “a >= b && a >= c && a >= d”, and so on.
    (0..4).find(|&i| own[i..].iter().all(|other| own[i] >= *other)).unwrap_or(3)
}

/// The two ends of a partition's colors, and for each component whether it is one of a high dynamic range.
type Ends = ([i32; 4], [i32; 4], [bool; 4]);

/// How many values an endpoint mode has.
fn values_of(mode: u32) -> u32 {
    2 * (mode / 4) + 2
}

/// `bit_transfer_signed`: a bit of `v[from]` goes to the value in front of it.
fn transfer(v: &mut [i32], from: usize) {
    v[from - 1] = v[from - 1] >> 1 | v[from] & 0x80;
    v[from] = v[from] >> 1 & 0x3F;
    if v[from] >= 32 {
        v[from] -= 64;
    }
}

fn blue_contract([r, g, b, a]: [i32; 4]) -> [i32; 4] {
    [(r + b) >> 1, (g + b) >> 1, b, a]
}

/// The ends of a partition by its endpoint mode and its values (§23.14).
fn ends(mode: u32, values: &[i32]) -> Ends {
    let mut v = values.to_vec();
    let (low, high) = ([false; 4], [true; 4]);
    let gray = |l: i32, a: i32| [l, l, l, a];
    let clamped = |c: [i32; 4]| c.map(|x| x.clamp(0, 255));
    // The two that are the other way round where the first one is brighter.
    let ordered = |is_right: bool, one: [i32; 4], two: [i32; 4]| {
        if is_right { (one, two) } else { (blue_contract(two), blue_contract(one)) }
    };
    match mode {
        0 => (gray(v[0], 255), gray(v[1], 255), low),
        1 => {
            let l0 = v[0] >> 2 | v[1] & 0xC0;
            (gray(l0, 255), gray((l0 + (v[1] & 0x3F)).min(255), 255), low)
        }
        2 => {
            let (y0, y1) =
                if v[1] >= v[0] { (v[0] << 4, v[1] << 4) } else { ((v[1] << 4) + 8, (v[0] << 4) - 8) };
            (gray(y0, 0x780), gray(y1, 0x780), high)
        }
        3 => {
            // The bits X go to L10 to L7, or with M to L10 to L8 and d4 (table `astc-hdr-mode-3-value-layout`).
            let (l, x, d) = (v[0] & 127, v[1] >> 4, v[1] & 15);
            let (y0, d) = if v[0] >= 128 {
                ((x >> 1) << 9 | l << 2, ((x & 1) << 4 | d) << 2)
            } else {
                (x << 8 | l << 1, d << 1)
            };
            (gray(y0, 0x780), gray((y0 + d).min(0xFFF), 0x780), high)
        }
        4 => (gray(v[0], v[2]), gray(v[1], v[3]), low),
        5 => {
            transfer(&mut v, 1);
            transfer(&mut v, 3);
            (clamped(gray(v[0], v[2])), clamped(gray(v[0] + v[1], v[2] + v[3])), low)
        }
        6 | 10 => {
            let alpha = if mode == 6 { [255; 2] } else { [v[4], v[5]] };
            let scaled = |i: usize| (v[i] * v[3]) >> 8;
            ([scaled(0), scaled(1), scaled(2), alpha[0]], [v[0], v[1], v[2], alpha[1]], low)
        }
        7 => with_alpha(mode_7(&v), 0x780, 0x780, high),
        8 | 12 => {
            let alpha = if mode == 8 { [255; 2] } else { [v[6], v[7]] };
            let is_right = v[1] + v[3] + v[5] >= v[0] + v[2] + v[4];
            let (e0, e1) = ordered(is_right, [v[0], v[2], v[4], alpha[0]], [v[1], v[3], v[5], alpha[1]]);
            (e0, e1, low)
        }
        9 | 13 => {
            (0..v.len() / 2).for_each(|i| transfer(&mut v, 2 * i + 1));
            let alpha = if mode == 9 { [255; 2] } else { [v[6], v[6] + v[7]] };
            let two = [v[0] + v[1], v[2] + v[3], v[4] + v[5], alpha[1]];
            let (e0, e1) = ordered(v[1] + v[3] + v[5] >= 0, [v[0], v[2], v[4], alpha[0]], two);
            (clamped(e0), clamped(e1), low)
        }
        11 => with_alpha(mode_11(&v), 0x780, 0x780, high),
        14 => with_alpha(mode_11(&v), v[6], v[7], [true, true, true, false]),
        _ => {
            let (a0, a1) = alpha_of_15(v[6], v[7]);
            with_alpha(mode_11(&v), a0, a1, high)
        }
    }
}

fn with_alpha((e0, e1): ([i32; 3], [i32; 3]), a0: i32, a1: i32, is_high: [bool; 4]) -> Ends {
    ([e0[0], e0[1], e0[2], a0], [e1[0], e1[1], e1[2], a1], is_high)
}

/// Puts bits into fields: `R9` is bit 9 of the field `R`, whose place is that of its letter in `names`.
fn put(fields: &mut [i32], names: &str, bits: &[i32], to: &[&str]) {
    for (bit, place) in bits.iter().zip(to) {
        let (name, at) = place.split_at(1);
        let i = names.find(name).unwrap_or_default();
        fields[i] |= bit << at.parse::<u32>().unwrap_or_default();
    }
}

/// How many bits red has, and where X0 to X6 go (table `astc-hdr-mode-7-endpoint-bit-mode`).
const MODES_OF_7: [(u32, [&str; 7]); 6] = [
    (11, ["R9", "R8", "R7", "R10", "R6", "S6", "S5"]),
    (11, ["R8", "G5", "R7", "B5", "R6", "R10", "R9"]),
    (10, ["R9", "R8", "R7", "R6", "S7", "S6", "S5"]),
    (9, ["R8", "G5", "R7", "B5", "R6", "S6", "S5"]),
    (8, ["G6", "G5", "B6", "B5", "R6", "R7", "S5"]),
    (7, ["G6", "G5", "B6", "B5", "R6", "S6", "S5"]),
];

fn mode_7(v: &[i32]) -> ([i32; 3], [i32; 3]) {
    let own = v[0] >> 6 | (v[1] >> 7) << 2 | (v[2] >> 7) << 3;
    let (major, mode) = match own {
        15 => (0, 5),
        12.. => (own & 3, 4),
        _ => (own >> 2, own & 3),
    };
    let (width, to) = MODES_OF_7[mode as usize];
    let mut fields = [v[0] & 63, v[1] & 31, v[2] & 31, v[3] & 31];
    let extra =
        [v[1] >> 6 & 1, v[1] >> 5 & 1, v[2] >> 6 & 1, v[2] >> 5 & 1, v[3] >> 7, v[3] >> 6 & 1, v[3] >> 5 & 1];
    put(&mut fields, "RGBS", &extra, &to);
    let [red, green, blue, scale] = fields.map(|n| n << (12 - width));
    // Green and blue are what they are less than red, but for mode 5.
    let mut rgb = if mode == 5 { [red, green, blue] } else { [red, red - green, red - blue] };
    rgb.swap(0, major as usize);
    let clamped = |n: i32| n.clamp(0, 0xFFF);
    (rgb.map(|n| clamped(n - scale)), rgb.map(clamped))
}

/// How many bits `a` and `d` have, and where X0 to X5 go (table `astc-hdr-mode-11-endpoint-bit-mode`). `e` and `f` are b₁ and d₁ here.
const MODES_OF_11: [(u32, u32, [&str; 6]); 8] = [
    (9, 7, ["b6", "e6", "d6", "f6", "d5", "f5"]),
    (9, 6, ["b6", "e6", "b7", "e7", "d5", "f5"]),
    (10, 7, ["a9", "c6", "d6", "f6", "d5", "f5"]),
    (10, 6, ["b6", "e6", "a9", "c6", "d5", "f5"]),
    (11, 5, ["b6", "e6", "b7", "e7", "a9", "a10"]),
    (11, 6, ["a9", "a10", "c7", "c6", "d5", "f5"]),
    (12, 5, ["b6", "e6", "a11", "c6", "a9", "a10"]),
    (12, 6, ["a9", "a10", "a11", "c6", "d5", "f5"]),
];

fn mode_11(v: &[i32]) -> ([i32; 3], [i32; 3]) {
    let major = v[4] >> 7 | (v[5] >> 7) << 1;
    if major == 3 {
        return ([v[0] << 4, v[2] << 4, (v[4] & 127) << 5], [v[1] << 4, v[3] << 4, (v[5] & 127) << 5]);
    }
    let mode = v[1] >> 7 | (v[2] >> 7) << 1 | (v[3] >> 7) << 2;
    let (width, width_of_d, to) = MODES_OF_11[mode as usize];
    let mut fields = [v[0] | (v[1] >> 6 & 1) << 8, v[2] & 63, v[3] & 63, v[1] & 63, v[4] & 31, v[5] & 31];
    let extra = [v[2] >> 6 & 1, v[3] >> 6 & 1, v[4] >> 6 & 1, v[5] >> 6 & 1, v[4] >> 5 & 1, v[5] >> 5 & 1];
    put(&mut fields, "abecdf", &extra, &to);
    for d in &mut fields[4..] {
        if *d >> (width_of_d - 1) == 1 {
            *d -= 1 << width_of_d;
        }
    }
    let [a, b0, b1, c, d0, d1] = fields.map(|n| n << (12 - width));
    let clamped = |c: [i32; 3]| c.map(|n| n.clamp(0, 0xFFF));
    let (mut e0, mut e1) = (clamped([a - c, a - b0 - c - d0, a - b1 - c - d1]), clamped([a, a - b0, a - b1]));
    e0.swap(0, major as usize);
    e1.swap(0, major as usize);
    (e0, e1)
}

/// The alpha of endpoint mode 15 (table `astc-hdr-mode-15-alpha-value-layout`): the first 1, 2 or 3 bits of B stand on top of A, and the others are what the second one is more.
fn alpha_of_15(v6: i32, v7: i32) -> (i32, i32) {
    let mode = v6 >> 7 | (v7 >> 7) << 1;
    let (a, b) = (v6 & 127, v7 & 127);
    if mode == 3 {
        return (a << 5, b << 5);
    }
    let width = 6 - mode;
    let more = b % (1 << width);
    let more = if more >> (width - 1) == 1 { more - (1 << width) } else { more };
    let a = (a | b >> width << 7) << (4 - mode);
    (a, (a + (more << (4 - mode))).clamp(0, 0xFFF))
}

/// What a block says of itself, or none if it is an illegal one (§23.23).
struct Configuration {
    grid: Grid,
    /// The endpoint mode of each partition.
    modes: Vec<u32>,
    seed: u32,
    /// The component with weights of its own, if there is one.
    selector: Option<u32>,
    range: Range,
    /// Where the values of the colors begin, and how many there are.
    first: u32,
    count: u32,
}

fn configuration(block: u128, width: u32, height: u32) -> Option<Configuration> {
    let grid = grid(slice(block, 10, 0))?;
    let partitions = slice(block, 12, 11) + 1;
    let weights = grid.width * grid.height * if grid.is_dual { 2 } else { 1 };
    let taken = grid.range.size(weights);
    let is_legal =
        weights <= 64 && (24..=96).contains(&taken) && grid.width <= width && grid.height <= height;
    if !is_legal || grid.is_dual && partitions == 4 {
        return None;
    }
    let mut top = 128 - taken;
    let (first, seed) = if partitions == 1 { (17, 0) } else { (29, slice(block, 22, 13)) };
    let modes = if partitions == 1 {
        vec![slice(block, 16, 13)]
    } else {
        let own = slice(block, 28, 23);
        if own & 3 == 0 {
            vec![own >> 2; partitions as usize]
        } else {
            // C and M of each partition: four bits here, and the others below the weights.
            let more = 3 * partitions - 4;
            top -= more;
            let all = own >> 2 | slice(block, top + more - 1, top) << 4;
            (0..partitions)
                .map(|i| 4 * ((own & 3) - 1 + (all >> i & 1)) + (all >> (partitions + 2 * i) & 3))
                .collect()
        }
    };
    let selector = grid.is_dual.then(|| {
        top -= 2;
        slice(block, top + 1, top)
    });
    let count: u32 = modes.iter().map(|mode| values_of(*mode)).sum();
    let left = top.checked_sub(first)?;
    // “less than ⌈13C/5⌉ where C is the number of color endpoint integers”
    if count > 18 || left < (13 * count).div_ceil(5) {
        return None;
    }
    let range = COLORS.into_iter().find(|range| range.size(count) <= left)?;
    Some(Configuration { grid, modes, seed, selector, range, first, count })
}

/// “If C = 65535 the final result is 1.0 (0x3C00); otherwise C is divided by 65536 and the infinite-precision result of the division is converted to FP16 with round-to-zero
/// semantics”, or “the top 8 bits”, as the decode mode is (§23.18.1).
fn low_range(c: u32, choice: Choice) -> f64 {
    match choice {
        Choice::Last | Choice::Srgb => f64::from(c >> 8) / 255.0,
        Choice::First if c == 65535 => 1.0,
        Choice::First => {
            let cut = (32 - c.leading_zeros()).saturating_sub(11);
            f64::from(c >> cut << cut) / 65536.0
        }
    }
}

/// A component of a high dynamic range between two (§23.18.2).
fn high_range(c: u32) -> f32 {
    let (e, m) = (c >> 11, c & 0x7FF);
    let own = match m {
        0..512 => 3 * m,
        1536.. => 5 * m - 2048,
        _ => 4 * m - 512,
    };
    half(((e << 10) + (own >> 3)).min(0x7BFF))
}

/// The error color: magenta, or four NaN where the texels have 16 bits (§23.5).
fn error(choice: Choice) -> Texel {
    match choice {
        Choice::First | Choice::Srgb => [1.0, 0.0, 1.0, 1.0].map(Some),
        Choice::Last => [Some(f32::NAN); 4],
    }
}

/// A texel with numbers of 32 bits, whose colors are those of sRGB if the format has them. Its alpha is none of these.
fn finished(texel: [f64; 4], choice: Choice) -> Texel {
    let [r, g, b, a] = texel;
    (if choice == Choice::Srgb { [linear(r), linear(g), linear(b), a] } else { texel })
        .map(|own| Some(own as f32))
}

/// Whether a block has an endpoint mode for each partition: it has more than one color, and is not illegal.
pub fn is_legal(block: u128, (width, height): (usize, usize)) -> bool {
    slice(block, 8, 0) != 0x1FC && configuration(block, width as u32, height as u32).is_some()
}

/// The texels of a block, along its rows. The first choice is a decoder of the LDR profile with the decode mode `decode_float16`; the last one has the numbers of a high dynamic
/// range, eight bits for the others, and NaN for the error color.
pub fn decode(block: u128, (width, height): (usize, usize), choice: Choice) -> Decoded {
    let of = |kind: String, texel: Texel| Decoded { kind, texels: vec![texel; width * height] };
    if slice(block, 8, 0) == 0x1FC {
        // A block of one color (§23.22), whose reserved bits are 1, and each of whose ranges goes up, unless all of its bits are 1.
        let place = |i: u32| slice(block, 13 * i + 24, 13 * i + 12);
        let is_ignored = (0..4).all(|i| place(i) == 0x1FFF);
        if slice(block, 11, 10) != 3 || !(is_ignored || place(0) < place(1) && place(2) < place(3)) {
            return of("a wrong void extent".into(), error(choice));
        }
        let color = [0, 1, 2, 3].map(|i| slice(block, 16 * i + 79, 16 * i + 64));
        return match (slice(block, 9, 9), choice) {
            (0, _) => of("a void extent".into(), finished(color.map(|c| low_range(c, choice)), choice)),
            // “If the color component values are infinity or NaN, this will result in undefined behavior.”
            (_, Choice::Last) => {
                of("a void extent of HDR".into(), color.map(|c| Some(half(c)).filter(|own| own.is_finite())))
            }
            _ => of("a void extent of HDR".into(), error(choice)),
        };
    }
    let Some(own) = configuration(block, width as u32, height as u32) else {
        return of("an illegal block".into(), error(choice));
    };
    let values = sequence(own.range, own.count, |i| slice(block, own.first + i, own.first + i));
    let values: Vec<i32> = values.into_iter().map(|value| color(own.range, value)).collect();
    let Grid { width: across, height: down, range, .. } = own.grid;
    let planes = if own.selector.is_some() { 2 } else { 1 };
    // The weights grow downwards from the highest bit.
    let weights = sequence(range, across * down * planes, |i| slice(block, 127 - i, 127 - i));
    let weights: Vec<u32> = weights.into_iter().map(|value| weight(range, value)).collect();
    let mut at = 0;
    let of_partitions: Vec<Ends> = own
        .modes
        .iter()
        .map(|mode| {
            let first = at;
            at += values_of(*mode) as usize;
            ends(*mode, &values[first..at])
        })
        .collect();
    // A coordinate in the grid with four bits behind the point, and its two parts (§23.17).
    let in_grid = |own: u32, side: u32, count: u32| {
        let scale = (1024 + side / 2) / (side - 1);
        let place = (scale * own * (count - 1) + 32) >> 6;
        (place >> 4, place & 15)
    };
    let texel = |x: u32, y: u32| -> Texel {
        let ((s, right), (t, below)) = (in_grid(x, width as u32, across), in_grid(y, height as u32, down));
        let effective = |plane: u32| {
            let stored = |i: u32, j: u32| {
                let is_there = s + i < across && t + j < down;
                if is_there { weights[(((t + j) * across + s + i) * planes + plane) as usize] } else { 0 }
            };
            let both = (right * below + 8) >> 4;
            let sum = stored(0, 0) * (16 + both - right - below)
                + stored(1, 0) * (right - both)
                + stored(0, 1) * (below - both)
                + stored(1, 1) * both;
            (sum + 8) >> 4
        };
        let count = own.modes.len() as u32;
        let part = if count == 1 { 0 } else { partition(own.seed, x, y, count, width * height < 31) };
        let (e0, e1, is_high) = of_partitions[part];
        // One component of a high dynamic range is enough for the error color.
        if choice != Choice::Last && is_high.contains(&true) {
            return error(choice);
        }
        let own = [0, 1, 2, 3].map(|i| {
            let weight = effective(u32::from(own.selector == Some(i as u32)));
            let between = |c0: i32, c1: i32| (c0 as u32 * (64 - weight) + c1 as u32 * weight + 32) >> 6;
            if is_high[i] {
                high_range(between(e0[i] << 4, e1[i] << 4)).into()
            } else {
                // “(C0 ≪ 8) | C0”, and with sRGB “(C0 ≪ 8) | 0x80”.
                let wide = |c: i32| c << 8 | if choice == Choice::Srgb { 0x80 } else { c };
                low_range(between(wide(e0[i]), wide(e1[i])), choice)
            }
        });
        finished(own, choice)
    };
    let kind = match own.modes[..] {
        [mode] => format!("endpoint mode {mode}"),
        _ => format!("{} partitions", own.modes.len()),
    };
    let texels = (0..height as u32).flat_map(|y| (0..width as u32).map(move |x| (x, y)));
    Decoded { kind, texels: texels.map(|(x, y)| texel(x, y)).collect() }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR8: every number of a range comes out of its sequence, 243 of the trits and 125 of the quints are different, and the ends of the ranges are 0 and 255, and 0 and 64.
    #[test]
    fn sequences_have_every_number() {
        let count = |mut all: Vec<Vec<u32>>| {
            all.sort();
            all.dedup();
            all.len()
        };
        assert_eq!(count((0..256).map(|t| trits(t).to_vec()).collect()), 243);
        assert_eq!(count((0..128).map(|q| quints(q).to_vec()).collect()), 125);
        let all = |of: Range| {
            let digits = if of.trits == 1 {
                3
            } else if of.quints == 1 {
                5
            } else {
                1
            };
            (0..digits).flat_map(move |digit| (0..1 << of.bits).map(move |bits| (digit, bits)))
        };
        for of in COLORS {
            let mut colors: Vec<i32> = all(of).map(|value| color(of, value)).collect();
            colors.sort();
            colors.dedup();
            assert_eq!(
                (colors.len(), colors[0], colors[colors.len() - 1]),
                (all(of).count(), 0, 255),
                "{of:?}"
            );
        }
        for of in WEIGHTS.into_iter().flatten() {
            let weights: Vec<u32> = all(of).map(|value| weight(of, value)).collect();
            assert_eq!((weights.iter().min(), weights.iter().max()), (Some(&0), Some(&64)), "{of:?}");
        }
    }

    /// spec 067 FR8: no field of the two modes with places for more bits is longer than its table says.
    #[test]
    fn fields_have_their_bits() {
        for (width, to) in MODES_OF_7 {
            let mut fields = [63, 31, 31, 31];
            put(&mut fields, "RGBS", &[1; 7], &to);
            assert_eq!(fields[0], (1 << width) - 1);
        }
        for (width, width_of_d, to) in MODES_OF_11 {
            let mut fields = [511, 63, 63, 63, 31, 31];
            put(&mut fields, "abecdf", &[1; 6], &to);
            assert_eq!(
                (fields[0], fields[4], fields[5]),
                ((1 << width) - 1, (1 << width_of_d) - 1, fields[4])
            );
        }
    }
}
