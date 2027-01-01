//! Values that a process works out before a table chooses one of them: each case gets those that it asks for, and no others.
//!
//! The text says of a sample between samples how each of its fifteen places comes about, and then which of them is meant (H.264 §8.4.2.2.1). Done as it stands there, each sample would
//! cost fifteen.

use std::collections::BTreeMap;

use anyhow::{Result, bail, ensure};

use crate::tree::{Expr, Stmt};

/// The steps of blocks that stand in each other, one after the other.
fn flat(all: Vec<Stmt>, out: &mut Vec<Stmt>) {
    for own in all {
        match own {
            Stmt::Block(inside) => flat(inside, out),
            own => out.push(own),
        }
    }
}

/// What an expression asks for goes before it, each once and behind what that asks for itself.
fn before(own: &Expr, values: &BTreeMap<String, Stmt>, done: &mut Vec<String>, out: &mut Vec<Stmt>) {
    let mut names = Vec::new();
    own.walk(&mut |one| {
        if let Expr::Name(name) = one {
            names.push(name.clone());
        }
    });
    for name in names {
        let Some(step) = values.get(&name).filter(|_| !done.contains(&name)) else { continue };
        done.push(name);
        if let Stmt::Set(_, _, value) = step {
            before(value, values, done, out);
        }
        out.push(step.clone());
    }
}

/// The cases of the last step, each with the values that it asks for.
fn cases(own: Stmt, values: &BTreeMap<String, Stmt>) -> Result<Stmt> {
    Ok(match own {
        Stmt::If(condition, yes, no) => {
            let no = no.map(|own| cases(*own, values)).transpose()?;
            Stmt::If(condition, Box::new(cases(*yes, values)?), no.map(Box::new))
        }
        Stmt::Set(to, mark, value) => {
            let (mut done, mut out) = (Vec::new(), Vec::new());
            before(&value, values, &mut done, &mut out);
            out.push(Stmt::Set(to, mark, value));
            Stmt::Block(out)
        }
        _ => bail!("a case that gives no value"),
    })
}

/// The steps of a process that ends with a choice. Values that are given once by a name go into the cases that ask for them; all other steps are done before.
pub fn asked(body: Vec<Stmt>) -> Result<Vec<Stmt>> {
    let mut all = Vec::new();
    flat(body, &mut all);
    let Some(last @ Stmt::If(..)) = all.pop() else { bail!("it does not end with a choice") };
    let mut values: BTreeMap<String, Stmt> = BTreeMap::new();
    let mut out = Vec::new();
    for own in all {
        match &own {
            Stmt::Set(Expr::Name(name), mark, _) if mark == "=" => {
                let name = name.clone();
                ensure!(values.insert(name.clone(), own).is_none(), "{name} has two values");
            }
            _ => out.push(own),
        }
    }
    out.push(cases(last, &values)?);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::readings::steps;

    fn of(source: &str) -> Result<String> {
        let mut signs = Vec::new();
        asked(steps(source, 1)?)?.iter().for_each(|own| own.signs(&mut signs));
        Ok(signs.join(" "))
    }

    /// spec 068 FR9, FR21: each case of a choice at the end of a process gets the values that it asks for, once and behind what these need, and no case gets another one's (H.264 §8.4.2.2.1).
    #[test]
    fn values_are_worked_out_where_they_are_asked() {
        let own = "{\n  ewe = f( 1 )\n  doe = f( 2 )\n  Barn[ 0 ] = 7\n}\nwool = ewe + doe + ewe\nhay = f( 3 )\nif ( k == 0 )\n  out = ewe\nelse if ( k == 1 )\n  out = wool\nelse\n  out = 5\n";
        assert_eq!(
            of(own).unwrap(),
            "Barn [ 0 ] = 7 if ( k == 0 ) { ewe = f ( 1 ) out = ewe } else if ( k == 1 ) { ewe = f ( 1 ) doe = f ( 2 ) wool = ewe + doe + ewe out = wool } else { out = 5 }"
        );
        // One that has two values can't be put anywhere, and without a choice at the end there is nobody who asks.
        assert!(of("ewe = 1\newe = 2\nif ( k == 0 )\n  out = ewe\n").is_err());
        assert!(of("ewe = 1\nout = ewe\n").is_err());
    }
}
