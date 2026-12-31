//! Each operator by itself, on numbers at the edges of its types: a module has a function for each of a few operators, which takes and gives integers. A
//! float is given by its bits, also where it is a NaN.

use std::collections::BTreeMap;

use serde_json::Value;

use crate::binary::{self, Def, Op, Random, Shape, Ty, section, u};
use crate::engines::Engine;
use crate::generate::{Call, Generated};

/// Operators with one result each, but for the bits of a NaN.
pub fn exact(random: &mut Random) -> Generated {
    module(random, &binary::operators())
}

/// The relaxed operators.
pub fn relaxed(random: &mut Random) -> Generated {
    module(random, &binary::relaxed())
}

/// In how many ways an operator of such a module can choose, where it can.
pub fn choices(kind: &str) -> Option<usize> {
    match kind {
        "operators" => Some(1),
        // Each relaxed operator has two results or four. Where there are fewer, the first one is there again.
        "relaxed" => Some(4),
        _ => None,
    }
}

fn module(random: &mut Random, all: &[Op]) -> Generated {
    let ops: Vec<Op> = (0..1 + random.below(12)).map(|_| random.pick(all).clone()).collect();
    let (mut types, mut funcs, mut exports, mut codes, mut calls) = (vec![], vec![], vec![], vec![], vec![]);
    for (i, op) in ops.iter().enumerate() {
        let lane = random.below(usize::from(op.lanes.max(1))) as u8;
        let (params, results, code) = function(op, lane);
        let mut def = Vec::new();
        Def { supertype: None, is_final: true, shape: Shape::Func(params.clone(), results) }.write(&mut def);
        types.push(def);
        let mut index = Vec::new();
        u(i as u64, &mut index);
        funcs.push(index.clone());
        let digits: String = op.code.iter().map(|byte| format!("{byte:02x}")).collect();
        let name = format!("{i}:{digits}:{lane}");
        let mut export = Vec::new();
        u(name.len() as u64, &mut export);
        export.extend(name.bytes());
        export.push(0);
        export.extend(index);
        exports.push(export);
        let mut whole = Vec::new();
        u(code.len() as u64, &mut whole);
        whole.extend(code);
        codes.push(whole);
        for _ in 0..1 + random.below(12) {
            let args = params.iter().map(|t| (*t, bits(random, *t))).collect();
            calls.push(Call { name: name.clone(), args });
        }
    }
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    for (id, parts) in [(1, &types), (3, &funcs), (7, &exports), (10, &codes)] {
        section(id, parts, &mut bytes);
    }
    Generated { modules: vec![bytes], calls }
}

/// The bits of an argument. Those of a vector are often of its lanes.
fn bits(random: &mut Random, t: Ty) -> u64 {
    if t == Ty::I32 {
        return random.bits() & 0xFFFF_FFFF;
    }
    match random.below(5) {
        1 => (random.bits() & 0xFFFF_FFFF) | random.bits() << 32,
        2 => (0..4).fold(0, |all, _| all << 16 | random.bits() & 0xFFFF),
        3 => (0..8).fold(0, |all, _| all << 8 | random.bits() & 0xFF),
        _ => random.bits(),
    }
}

/// The function of an operator: its parameters and results as integers, and its locals with its code.
fn function(op: &Op, lane: u8) -> (Vec<Ty>, Vec<Ty>, Vec<u8>) {
    let mut params = vec![];
    let mut code = vec![];
    let get = |x: usize, out: &mut Vec<u8>| out.extend([0x20, x as u8]);
    for t in op.params {
        get(params.len(), &mut code);
        match t {
            Ty::F32 => {
                params.push(Ty::I32);
                code.push(0xBE);
            }
            Ty::F64 => {
                params.push(Ty::I64);
                code.push(0xBF);
            }
            Ty::V128 => {
                params.extend([Ty::I64, Ty::I64]);
                code.extend([0xFD, 18]);
                get(params.len() - 1, &mut code);
                code.extend([0xFD, 30, 1]);
            }
            t => params.push(*t),
        }
    }
    code.extend(&op.code);
    if op.lanes > 0 {
        code.push(lane);
    }
    // One local for the result, behind the parameters.
    let x = params.len();
    code.extend([0x21, x as u8]);
    get(x, &mut code);
    let results = match op.result {
        Ty::F32 => {
            code.push(0xBC);
            vec![Ty::I32]
        }
        Ty::F64 => {
            code.push(0xBD);
            vec![Ty::I64]
        }
        Ty::V128 => {
            code.extend([0xFD, 29, 0]);
            get(x, &mut code);
            code.extend([0xFD, 29, 1]);
            vec![Ty::I64, Ty::I64]
        }
        t => vec![t],
    };
    code.push(0x0B);
    let mut whole = vec![1, 1];
    op.result.write(&mut whole);
    whole.extend(code);
    (params, results, whole)
}

/// A number with its type, as in `i32:5`.
fn number(value: &Value) -> Option<(&str, u64)> {
    let (t, digits) = value.as_str()?.split_once(':')?;
    Some((t, digits.parse().ok()?))
}

/// The numbers that a call gives.
fn numbers(values: &Value) -> Option<Vec<(&str, u64)>> {
    values.as_array()?.iter().map(number).collect()
}

/// Whether what a call gives is among its results, of which there are the first one and the last one. What the text leaves open is bits: the sign of a
/// NaN and its payload, or all of a number. In these the two differ, so everything is allowed that has the other bits as both have them.
fn fits(engine: &Engine, [first, last]: [&Value; 2], given: &Value) -> bool {
    if let (Some(own), Some(other)) = (first["trap"].as_str(), given["trap"].as_str()) {
        return first == last && engine.is_called(own, other);
    }
    let all = (numbers(&first["values"]), numbers(&last["values"]), numbers(&given["values"]));
    let (Some(first), Some(last), Some(given)) = all else { return false };
    first.len() == last.len()
        && first.len() == given.len()
        && first
            .iter()
            .zip(&last)
            .zip(&given)
            .all(|((a, b), c)| a.0 == c.0 && (a.1 ^ c.1) & !(a.1 ^ b.1) == 0)
}

/// Whether what an engine gives is a result that each call can have, by the same choice in all calls of an operator. `ours` has the answers with each
/// choice, first with the first of all results and then with the last one. Where the text has no such choice, the row of the disagreements that says what the
/// engine does instead.
pub fn is_allowed(
    engine: &Engine,
    case: &Value,
    ours: &[[Value; 2]],
    theirs: &Value,
) -> Result<Option<&'static str>, String> {
    let calls = case["calls"].as_array().ok_or("no calls")?;
    // The calls of each operator, by its code, which stands in the name of the function: the same one can be in a module twice.
    let mut of_operators: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, call) in calls.iter().enumerate() {
        let operator = name_of(call).split(':').nth(1).unwrap_or_default();
        of_operators.entry(operator).or_default().push(i);
    }
    let is_so = |[first, last]: &[Value; 2], i: usize| {
        fits(engine, [&first["calls"][i], &last["calls"][i]], &theirs["calls"][i])
    };
    let mut row = None;
    for (operator, own) in of_operators {
        if ours.iter().any(|choice| own.iter().all(|i| is_so(choice, *i))) {
            continue;
        }
        match selection(engine, operator, own.iter().map(|i| (&calls[*i], &theirs["calls"][*i]))) {
            Some(known) => row = row.max(Some(known)),
            None if own.iter().all(|i| ours.iter().any(|choice| is_so(choice, *i))) => {
                return Err(format!("{operator} has another choice in each call"));
            }
            None => return Err(format!("{operator} cannot give this")),
        }
    }
    Ok(row)
}

fn name_of(call: &Value) -> &str {
    call["name"].as_str().unwrap_or_default()
}

/// The row of the disagreements about an engine that selects by the bytes of the mask, also in lanes that are larger, or about one whose functions do so at first and choose bit by bit once
/// they are compiled. None when these calls of an operator show something else.
fn selection<'a>(
    engine: &Engine,
    operator: &str,
    calls: impl Iterator<Item = (&'a Value, &'a Value)>,
) -> Option<&'static str> {
    if !engine.selects_by_bytes.contains(&operator) {
        return None;
    }
    let mut later: Vec<&str> = vec![];
    for (call, given) in calls {
        if !later.contains(&name_of(call)) && is_chosen(call, given, by_byte) {
            continue;
        }
        if !engine.selects_by_bits_later || !is_chosen(call, given, |mask| mask) {
            return None;
        }
        later.push(name_of(call));
    }
    Some(if later.is_empty() { "wasm/relaxed-laneselect" } else { "wasm/relaxed-laneselect-later" })
}

/// `wasm/relaxed-laneselect` of the disagreements: the highest bit of each byte of the mask chooses that byte, also in lanes that are larger.
fn by_byte(mask: u64) -> u64 {
    (0..8).filter(|i| mask >> (8 * i + 7) & 1 == 1).fold(0, |whole, i| whole | 0xFF << (8 * i))
}

/// Whether each bit is that of the first vector where the mask, as `of` reads it, has a one, and else that of the second.
fn is_chosen(call: &Value, given: &Value, of: impl Fn(u64) -> u64) -> bool {
    let bits =
        |values: &Value| numbers(values).unwrap_or_default().into_iter().map(|(_, n)| n).collect::<Vec<_>>();
    let (args, given) = (bits(&call["args"]), bits(&given["values"]));
    let (&[a, a_1, b, b_1, mask, mask_1], [low, high]) = (&args[..], &given[..]) else { return false };
    let chosen = |a: u64, b: u64, mask: u64| a & of(mask) | b & !of(mask);
    chosen(a, b, mask) == *low && chosen(a_1, b_1, mask_1) == *high
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::{JAVASCRIPTCORE, SPIDERMONKEY, V8};
    use serde_json::json;

    /// spec 016 FR3, FR8: a relaxed operator can have one of several results, the same choice for all calls, and no other result.
    #[test]
    fn relaxed_results_are_choices() {
        let call = |name: &str| json!({ "name": name, "args": [] });
        let case = json!({ "calls": [call("0:fd8202:0"), call("1:fd8202:0"), call("2:fd8302:0")] });
        let answer = |values: [u64; 3]| json!({ "calls": values.map(|value| json!({ "values": [format!("i64:{value}")] })) });
        let ours = [[answer([1, 2, 3]), answer([1, 2, 3])], [answer([10, 20, 3]), answer([10, 20, 3])]];
        for (theirs, is_so) in
            [([1, 2, 3], true), ([10, 20, 3], true), ([1, 20, 3], false), ([1, 2, 4], false)]
        {
            assert_eq!(is_allowed(&V8, &case, &ours, &answer(theirs)).is_ok(), is_so, "{theirs:?}");
        }
        let trap = json!({ "calls": [{ "trap": "x" }, { "trap": "x" }, { "trap": "x" }] });
        assert!(is_allowed(&V8, &case, &[[trap.clone(), trap.clone()]], &trap).is_err());
    }

    /// spec 016 FR8, spec 004 FR26: a selection by the bytes of the mask is known in the lanes in which an engine does so, and a function that chooses bit by bit later stays with that.
    #[test]
    fn selections_are_by_bytes_and_later_by_bits() {
        // Lanes of 32 bits, of which the mask has a one in the highest bit of a byte that is not the last one.
        let args = ["i64:4660", "i64:0", "i64:22136", "i64:0", "i64:128", "i64:0"];
        let (by_bytes, by_bits, by_lanes, none) = (22068, 22136, 22136, 4660);
        let answers = |values: &[u64]| -> Value {
            let calls: Vec<Value> =
                values.iter().map(|value| json!({ "values": [format!("i64:{value}"), "i64:0"] })).collect();
            json!({ "calls": calls })
        };
        // The row that explains what an engine gives, none where the text allows it, and an error where nothing does.
        let row = |engine: &Engine, values: &[u64]| {
            let calls = vec![json!({ "name": "0:fd8b02:0", "args": args }); values.len()];
            let ours = [by_bits, by_lanes].map(|value| {
                let all = answers(&vec![value; values.len()]);
                [all.clone(), all]
            });
            is_allowed(engine, &json!({ "calls": calls }), &ours, &answers(values)).map_err(drop)
        };
        let (bytes, later) = ("wasm/relaxed-laneselect", "wasm/relaxed-laneselect-later");
        assert_eq!(row(&SPIDERMONKEY, &[by_bytes, by_bytes]), Ok(Some(bytes)));
        assert_eq!(row(&SPIDERMONKEY, &[by_bytes, by_bits]), Err(()));
        assert_eq!(row(&V8, &[by_bits]), Ok(None));
        assert_eq!([row(&V8, &[by_bytes]), row(&V8, &[none])], [Err(()), Err(())]);
        assert_eq!(row(&JAVASCRIPTCORE, &[by_bits, by_bits]), Ok(None));
        assert_eq!(row(&JAVASCRIPTCORE, &[by_bytes, by_bytes]), Ok(Some(bytes)));
        assert_eq!(row(&JAVASCRIPTCORE, &[by_bytes, by_bytes, by_bits, by_bits]), Ok(Some(later)));
        assert_eq!(row(&JAVASCRIPTCORE, &[by_bytes, by_bits, by_bytes]), Err(()));
        assert_eq!(row(&JAVASCRIPTCORE, &[none]), Err(()));
    }

    /// spec 016 FR10, FR3, FR8: the bits of a NaN are open where its first and its last result differ, and no others.
    #[test]
    fn only_open_bits_are_free() {
        let of = |n: u32| json!({ "values": [format!("i32:{n}")] });
        let nan = |given: u32| fits(&V8, [&of(0x7FC0_0000), &of(0xFFFF_FFFF)], &of(given));
        assert!(nan(0x7FC0_0000) && nan(0xFFC0_0000) && nan(0x7FC0_1234));
        // A signalling one, an infinity and a number are none of them.
        assert!(!nan(0x7FA0_0000) && !nan(0x7F80_0000) && !nan(0x3F80_0000));
        assert!(!fits(&V8, [&of(5), &of(5)], &of(4)));
        assert!(!fits(&V8, [&of(5), &of(5)], &json!({ "values": ["i64:5"] })));
        assert!(!fits(&V8, [&of(5), &of(5)], &json!({ "trap": "unreachable" })));
    }
}
