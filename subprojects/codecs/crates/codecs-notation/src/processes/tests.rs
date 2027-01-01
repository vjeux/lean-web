//! What is made of a text of our own, in words like those of the texts.

use super::*;
use crate::markdown::section;
use crate::read::own_pieces;
use crate::words::forms::Wording;

/// Read sections, each with its number, its title and its source.
fn read(sections: &[(&str, &str, &str)], readings: &str) -> Processes {
    tried(sections, readings).unwrap()
}

fn tried(sections: &[(&str, &str, &str)], readings: &str) -> Result<Processes> {
    tried_as(&crate::spec::AV1, sections, readings)
}

fn tried_as(
    spec: &'static crate::spec::Spec,
    sections: &[(&str, &str, &str)],
    readings: &str,
) -> Result<Processes> {
    let sections: Vec<Section> =
        sections.iter().map(|&(number, title, source)| section(number, title, source)).collect();
    let pieces = own_pieces(&sections);
    processes(spec, &sections, &pieces, &Readings::parse(readings).unwrap())
}

/// What the function with this name does, a line for each statement.
fn does(all: &Processes, name: &str) -> String {
    let own =
        all.routines.iter().find(|own| own.function.name == name).unwrap_or_else(|| panic!("no {name}"));
    let lines = own.function.body.iter().map(|step| {
        let mut signs = Vec::new();
        step.signs(&mut signs);
        signs.join(" ")
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// What one process does.
fn one(source: &str) -> String {
    let all = read(&[("7.1", "Mill process", source)], "");
    let open: Vec<_> = all.states.values().filter(|own| matches!(own, State::Open(_))).collect();
    assert!(open.is_empty(), "{open:?}");
    does(&all, "process_7_1")
}

/// spec 068 FR21: a function that is called is no process, though the section that specifies it stands behind it or in parentheses, as in AV1 §6.8.2 and §7.21.
#[test]
fn functions_that_are_called_are_no_processes() {
    for (words, means) in [
        ("The function shear( northN ) specified in [section 7.2] is invoked.", "shear ( northN )"),
        (
            "If warm is equal to 1, the function shear( northN ) is invoked (see [section 7.2]).",
            "if ( warm == 1 ) { shear ( northN ) }",
        ),
    ] {
        let all = read(
            &[
                ("7.1", "Mill process", words),
                ("7.2", "Fleece process", "The variable wool is set equal to 1.\n"),
            ],
            "",
        );
        assert_eq!(does(&all, "process_7_1"), means, "{words}");
        assert!(all.states.values().all(|own| !matches!(own, State::Open(_))), "{words}");
    }
}

/// spec 068 FR21: what a sentence sets, adds, exchanges and copies.
#[test]
fn sentences_are_statements() {
    for (words, means) in [
        ("The variable north is set equal to 3 * Sheep[ 1 ].", "north = 3 * Sheep [ 1 ]"),
        ("Set the variable north equal to 3.", "north = 3"),
        ("The variables north and south are both set to 0.", "north = 0\nsouth = 0"),
        ("The arrays north and south are set equal to 0.", "north = every 0\nsouth = every 0"),
        ("north[ i ] is set equal to i for i = 0..4.", "for ( i = 0 ; i <= 4 ; i ++ ) { north [ i ] = i }"),
        ("The variable Sheep is increased by 2 (they come home).", "Sheep += 2"),
        (
            "The contents of North and South are exchanged.",
            "exchanged = North\nNorth = South\nSouth = exchanged",
        ),
        ("Sheep[ 2 ] is set equal to 1, and Goats is set equal to 2.", "Sheep [ 2 ] = 1\nGoats = 2"),
        ("The function shear( Sheep, 1 ) is invoked.", "shear ( Sheep , 1 )"),
        ("Sheep[ i ] = 2 with i = 0..1.", "for ( i = 0 ; i <= 1 ; i ++ ) { Sheep [ i ] = 2 }"),
    ] {
        assert_eq!(one(words), means, "{words}");
    }
}

/// spec 068 FR21: cases belong together, `and` binds closer than `or`, and a comma means what comes in the end.
#[test]
fn cases_are_branches() {
    let own = one("The variable north is derived as follows:\n\n\
        \x20 * If Sheep is equal to 1 or 2, and Goats is less than 3, north is set equal to 1.\n\n\
        \x20 * Otherwise, if Sheep is greater than 4 and less than 9, north is set equal to 2.\n\n\
        \x20 * Otherwise (Sheep has another value), north is set equal to 3.\n");
    assert_eq!(
        own,
        "if ( ( Sheep == 1 || Sheep == 2 ) && Goats < 3 ) { north = 1 } \
        else if ( Sheep > 4 && Sheep < 9 ) { north = 2 } else { north = 3 }"
    );
    let own = one("If Sheep is equal to 1, Goats is equal to 2, or ( Cows > 1 ), Barn is set equal to 1.");
    assert_eq!(own, "if ( ( Sheep == 1 ) || ( Goats == 2 ) || ( ( ( Cows > 1 ) ) ) ) { Barn = 1 }");
}

/// spec 068 FR21: what stands behind a case in one paragraph is done in the same case, and a process that has ended leaves what is said otherwise.
#[test]
fn a_paragraph_goes_on_in_its_case() {
    let own = one(
        "If Sheep is equal to 0, the process exits.\n\nGoats is set equal to 1.\n\nOtherwise, Barn is set equal to Sheep.",
    );
    assert_eq!(own, "if ( Sheep == 0 ) { return }\nGoats = 1\n{ Barn = Sheep }");
    let own = one("If Sheep is equal to 0, Barn is set equal to 2. Goats is set equal to 3.");
    assert_eq!(own, "if ( Sheep == 0 ) { Barn = 2 Goats = 3 }");
}

/// spec 068 FR21: a list is done for each number of a range, a piece of pseudo-code stands where its sentence says, and a list can say to
/// do its steps again.
#[test]
fn lists_are_done_in_order() {
    let own = one("The following applies for i = 0..3:\n\n\
        \x20 1. Sheep[ i ] is set equal to i.\n\n\
        \x20 2. The number is halved:\n\n~~~~~ c\nSheep[ i ] = Sheep[ i ] >> 1\n~~~~~\n\n\
        \x20 3. If i is equal to 2, steps 1 to 2 are repeated for the shepherd.\n");
    assert_eq!(
        own,
        "for ( i = 0 ; i <= 3 ; i ++ ) { Sheep [ i ] = i Sheep [ i ] = Sheep [ i ] >> 1 \
        if ( i == 2 ) { { Sheep [ i ] = i Sheep [ i ] = Sheep [ i ] >> 1 } } }"
    );
}

/// spec 068 FR21: a process is invoked with its inputs in its own order, whatever order the words have, and its outputs are named.
#[test]
fn processes_are_invoked() {
    let shear = (
        "7.2",
        "Fleece process",
        "The inputs to this process are:\n\n  * a variable sheep,\n\n  * a variable blade that says how sharp it is.\n\n\
        The outputs of this process are:\n\n  * a variable wool,\n\n  * a variable noise.\n\nThe variable wool is set equal to sheep * blade.\n\n\
        The variable noise is set equal to 1.\n",
    );
    let mill = |words| {
        let all = read(&[("7.1", "Mill process", words), shear], "");
        assert!(all.states.values().all(|own| !matches!(own, State::Open(_))), "{:?}", all.states);
        (does(&all, "process_7_1"), all.notes)
    };
    let (own, _) = mill(
        "The fleece process specified in [section 7.2][] is invoked with 3 and Knife as the inputs, and the outputs being north and south.",
    );
    assert_eq!(own, "invoke process_7_2 ( 3 , Knife ) -> wool : north -> noise : south");
    let (own, notes) = mill(
        "The variable blade is set equal to 2.\n\n\
        The fleece process specified in [section 7.2][] is invoked with blade and sheep set equal to 5, and the output noise is assigned to Loud.",
    );
    assert_eq!(own, "blade = 2\ninvoke process_7_2 ( 5 , blade ) -> noise : Loud");
    assert_eq!(notes, Vec::<String>::new());
    // One that is not said is taken by its name, and noted.
    let (own, notes) =
        mill("The fleece process specified in [section 7.2][] is invoked with sheep set equal to 5.");
    assert_eq!(own, "invoke process_7_2 ( 5 , blade )");
    assert_eq!(notes, ["7.1: process_7_2 is given blade by its name"]);
    let all = read(&[shear], "");
    let own = &all.routines[0];
    assert_eq!(
        (&own.function.parameters[..], &own.outputs[..]),
        (&["sheep".to_string(), "blade".into()][..], &["wool".to_string(), "noise".into()][..])
    );
}

/// spec 068 FR21: what is written to a reference is written back where the process ends, in the same case.
#[test]
fn references_are_written_back() {
    let own = one("If Sheep is equal to 1, the variable flock is set to a reference to North. \n\n\
        Otherwise, the variable flock is set to a reference to South.\n\nflock[ 0 ] is set equal to 1.\n");
    assert_eq!(
        own,
        "if ( Sheep == 1 ) { flock = North } else { flock = South }\nflock [ 0 ] = 1\n\
        if ( Sheep == 1 ) { North = flock } else { South = flock }"
    );
}

/// spec 068 FR21: a table says what a variable is for the values of others.
#[test]
fn tables_choose() {
    let own = one("The variable wool is given by the following table:\n\n\
        | sheep | goats | wool |\n|:-----:|:-----:|:----:|\n| 0 | 1 | Much |\n| 1 | 0 | 3 |\n| 1 | 1 | N/A |\n");
    assert_eq!(
        own,
        "if ( sheep == 0 && goats == 1 ) wool = Much else if ( sheep == 1 && goats == 0 ) wool = 3"
    );
}

/// spec 068 FR21: a paragraph that is not read stands in its process as a call of a function that nobody has, and is open.
#[test]
fn what_is_not_read_is_open() {
    let all = read(&[("7.1", "Mill process", "Barn is set equal to 1.\n\nThe miller sleeps badly.")], "");
    assert_eq!(does(&all, "process_7_1"), "Barn = 1\nsection 7.1, 2 ( )");
    assert_eq!(all.states[&("7.1".to_string(), 2)], State::Open("`The miller sleeps badly .`".into()));
}

/// spec 068 FR21: what is said by hand stands in the place of its paragraph, and says what the paragraph is.
#[test]
fn readings_have_their_places() {
    let text = "Barn is set equal to 1.\n\nThe miller sleeps badly.\n\nHe counts:\n\n  * Sheep is set equal to 5.\n\n\
        At night, he adds: Goats is set equal to 2.\n\nIt is late:\n\n  * Cows is set equal to Sheeep.\n\nNo sheep is zero.\n";
    let readings = "\
        # a remark, and one that nothing looks after\n\
        remarks 7.1 1\n\
        means 7.1 2\n  if ( is_written( Sheep ) )\n    copy( Barn, Sheep )\n  forget( Sheep )\n\
        case 7.1 3-4 Night == 1\n\
        remark 7.1 5 1-6\n\
        head 7.1 6\n\
        slip 7.1 7 6 Sheeep Sheep a-page\n\
        given Night 1\n\
        first 7.1 8 count\n  Sheep = 0\n";
    let all = read(&[("7.1", "Mill process", text)], readings);
    assert_eq!(
        does(&all, "process_7_1"),
        "if ( there Sheep ) copy Barn = Sheep\nforget Sheep\nif ( Night == 1 ) { Sheep = 5 }\nGoats = 2\nCows = Sheep"
    );
    let own: Vec<State> = all.states.values().cloned().collect();
    use State::{ByHand as Hand, Read as IsRead};
    assert_eq!(own, [State::Remark, Hand, Hand, IsRead, IsRead, Hand, IsRead, Hand]);
    let own = Readings::parse(readings).unwrap();
    assert_eq!((own.given(), own.first("count").unwrap().len()), (&[("Night".to_string(), 1)][..], 1));
    assert_eq!(own.pages().into_iter().collect::<Vec<_>>(), ["a-page"]);
    for (wrong, why) in [
        ("means 7.1", "no reading"),
        ("remarks 7.1 1\nhead 7.1 1", "is read twice"),
        ("remarks 7.1 one", "is no number"),
    ] {
        let error = format!("{:#}", Readings::parse(wrong).unwrap_err());
        assert!(error.contains(why), "{wrong}: {error}");
    }
    let error = tried(&[("7.1", "Mill process", text)], "remarks 7.1 9").unwrap_err().to_string();
    assert_eq!(error, "`readings.txt` has 7.1 9, and no paragraph has this number");
}

/// spec 068 FR21, spec 003 FR14: words that may not stand here are taken from their place in the text. Another sentence at that place is refused.
#[test]
fn phrases_are_those_of_the_text() {
    let rules = "Barn stays as it is.\n\nSheep has a shepherd by night.\n\nNow it is done.\n\nShepherds want that Goats is equal to 1.\n";
    let steps = "If Barn has a shepherd by night, Barn stays as it is.\n\nNow it is done for i = 0..1.\n\n  * Sheep[ i ] is set equal to 1.\n\n\
        Shepherds want that Barn is equal to 2.\n";
    let sections = [("7.1", "Mill rules", rules), ("7.2", "Mill process", steps)];
    let phrases = "phrase nothing 7.1 1 1-5 6\nphrase written 7.1 2 2-6 7\nphrase head 7.1 3 1-4 5\nphrase requires 7.1 4 1-3 9\n";
    let own = does(&read(&sections, phrases), "process_7_2");
    assert_eq!(
        own,
        "if ( there Barn ) { }\nfor ( i = 0 ; i <= 1 ; i ++ ) { Sheep [ i ] = 1 }\nrequire Barn == 2"
    );
    // Without them the three sentences of the process that have such words are open.
    let open = read(&sections, "").states.values().filter(|own| matches!(own, State::Open(_))).count();
    assert_eq!(open, 3);
    for (wrong, why) in [
        ("phrase nothing 7.1 1 1-5 7", "`nothing` of 7.1 1: it has 6 signs, and not 7"),
        ("phrase nothing 7.1 1 5-7 6", "`nothing` of 7.1 1: no such signs"),
        ("phrase nothing 7.1 9 1 1", "`nothing` of 7.1 9: 7.1 has no paragraph 9"),
        ("phrase nothing 7.9 1 1 1", "`nothing` of 7.9 1: no section 7.9"),
    ] {
        assert_eq!(format!("{:#}", tried(&sections, wrong).unwrap_err()), why);
    }
    let error = Readings::parse("phrase sheep 7.1 1 1 6").unwrap_err().to_string();
    assert_eq!(error, "line 1: `phrase sheep 7.1 1 1 6`: nobody looks for `sheep`");
}

/// spec 068 FR21, spec 003 FR14: a process is called by the number of its section, and nothing that is made of it has a word of its title.
#[test]
fn processes_are_called_by_their_sections() {
    let steps = "The variable sheep is set equal to 1.\n";
    let all = read(&[("7.1", "Mill process", steps), ("7.1.11", "Quiet mill process", steps)], "");
    let names: Vec<&str> = all.routines.iter().map(|own| &*own.function.name).collect();
    assert_eq!(names, ["process_7_1", "process_7_1_11"]);
    assert!(!format!("{:?}", all.routines).to_lowercase().contains("mill"));
}

/// spec 068 FR21: a function that no pseudo-code defines is defined by its words, or its call starts a process.
#[test]
fn words_define_functions() {
    let syntax = "| ---- | -- |\n| barn( ) { | **Type**\n|   shear( Sheep )\n|   Wool = weigh( Sheep, 1 )\n|   wash( )\n| }\n{:.syntax }\n";
    let semantics = "**wash( )** is a function call that is for the wool. When this function is invoked, Wool is set equal to 0.\n\n\
        The function weigh( x, y ) is specified as x * y.\n\n\
        The function count( ) counts:\n\n  * Sheep is set equal to 1.\n";
    let steps = "This process is invoked by shear( sheep ).\n\nWool is set equal to sheep.\n";
    let all = read(
        &[
            ("5.1", "Barn syntax", syntax),
            ("6.1", "Barn semantics", semantics),
            ("7.1", "Shear process", steps),
        ],
        "",
    );
    assert_eq!(all.calls, BTreeMap::from([("shear".to_string(), "process_7_1".to_string())]));
    assert_eq!(does(&all, "process_7_1"), "Wool = sheep");
    assert_eq!(does(&all, "wash"), "Wool = 0");
    assert_eq!(does(&all, "weigh"), "return x * y");
    assert_eq!(does(&all, "count"), "Sheep = 1");
    let own = all.routines.iter().find(|own| own.function.name == "process_7_1").unwrap();
    assert_eq!(own.function.parameters, ["sheep"]);
}

/// spec 068 FR9, FR21: a function can be what a variable is behind the code under its sentence (H.264 §8.2.2).
#[test]
fn variables_define_functions() {
    let steps = "After shearing, NextSheep( n ) is what nextSheep is then:\n\n~~~~~ c\nnextSheep = n + 1\n~~~~~\n\nWool is set equal to NextSheep( 3 ).\n";
    let readings = "reads After shearing , ...f is what $a is then : => function ...f gives $a :\n";
    let all = read(&[("7.1", "Shear process", steps)], readings);
    assert_eq!(does(&all, "NextSheep"), "nextSheep = n + 1\nreturn nextSheep");
    assert_eq!(does(&all, "process_7_1"), "Wool = NextSheep ( 3 )");
    // What stands before it in its paragraph is not passed over: nothing is defined then.
    let more = steps.replace("After", "Hay is set equal to 1. After");
    let all = read(&[("7.1", "Shear process", &more)], "");
    assert!(all.routines.iter().all(|own| own.function.name != "NextSheep"));
    assert!(does(&all, "process_7_1").starts_with("Hay = 1"), "{}", does(&all, "process_7_1"));
}

/// spec 068 FR9, FR21: the steps of a list can go in parts, with what stands behind the list between them (H.264 §8.6.1.2). No item may be lost, or done twice.
#[test]
fn lists_go_in_parts() {
    let steps = "For each sheep :\n\n1. Wool is set equal to 1.\n\n2. Wool is set equal to 2.\n\n3. Wool is set equal to 3.\n\nMilk is set equal to 4.\n";
    let of = |parts: &str| tried(&[("7.1", "Shear process", steps)], &format!("means 7.1 1\n{parts}"));
    let all = of("  Hay = 1\n  items( 1, 2 )\n  behind( )\n  items( 3, 3 )\n").unwrap();
    let signs: Vec<char> = does(&all, "process_7_1").chars().filter(char::is_ascii_digit).collect();
    assert_eq!(signs, ['1', '1', '2', '4', '3']);
    for parts in ["  items( 1, 2 )\n", "  items( 1, 2 )\n  items( 2, 3 )\n"] {
        assert!(of(parts).unwrap_err().root_cause().to_string().contains("nowhere, or twice"), "{parts}");
    }
}

/// spec 068 FR9, FR21: what goes through several numbers can leave some of them out (H.264 §8.6.1.2, units 19 and 22).
#[test]
fn loops_leave_places_out() {
    let all = read(
        &[("7.1", "Shear process", "It rains on them.\n\nWool[ i ] is set equal to 1.\n")],
        "each 7.1 1-2 i 0 3 i>0",
    );
    let does = does(&all, "process_7_1");
    assert_eq!(does, "for ( i = 0 ; i <= 3 ; i ++ ) { if ( i > 0 ) { Wool [ i ] = 1 } }");
}

/// spec 068 FR21: a syntax element is read by the array of probabilities that its paragraphs choose, with what they compute before.
#[test]
fn symbols_are_chosen() {
    let text = "**wool**: The cdf for wool is given by WoolCdf[ pen ], where pen is computed as follows:\n\n~~~~~ c\npen = Sheep\n~~~~~\n\n\
        **milk**: The cdf for milk is given by MilkCdf[ pen ], where pen is computed as for wool.\n\n\
        **eggs**: The cdf for eggs is derived as follows:\n\n\
        \x20 * If Hens is equal to 1, the cdf is given by SmallCdf.\n\n  * Otherwise, the cdf is given by LargeCdf.\n";
    let all = read(&[("8.3.2", "Selection process", text)], "other 8.3.2");
    assert_eq!(does(&all, "S wool"), "pen = Sheep\nreturn read_symbol ( WoolCdf [ pen ] )");
    assert_eq!(does(&all, "S milk"), "pen = Sheep\nreturn read_symbol ( MilkCdf [ pen ] )");
    assert_eq!(
        does(&all, "S eggs"),
        "if ( Hens == 1 ) { return read_symbol ( SmallCdf ) } else { return read_symbol ( LargeCdf ) }"
    );
}

/// spec 068 FR7: a range whose last number is 0 goes down to it, and one from 0 to 0 has that number alone.
#[test]
fn ranges_go_down_to_zero() {
    assert_eq!(
        one("Sheep[ i ] is set equal to Sheep[ i + 1 ] for i = ( Goats - 2 )..0."),
        "for ( i = ( Goats - 2 ) ; i >= 0 ; i -- ) { Sheep [ i ] = Sheep [ i + 1 ] }"
    );
    assert_eq!(
        one("Sheep[ i ] is set equal to 1 for i = 0..0."),
        "for ( i = 0 ; i <= 0 ; i ++ ) { Sheep [ i ] = 1 }"
    );
}

/// spec 068 FR7: what stands under `While` is done as long as it holds, and a sentence can add to a variable with the notation's own mark.
#[test]
fn what_holds_is_done_again() {
    let own = one(
        "While Sheep is less than 40 the following applies:\n\n  * Sheep += 2\n\n  * Goats is set equal to Sheep.\n",
    );
    assert_eq!(own, "while ( Sheep < 40 ) { Sheep += 2 Goats = Sheep }");
}

/// spec 068 FR7: an element is read by going through its tree with the probability of each node, and is counted then, as four sections say together.
#[test]
fn symbols_go_through_their_trees() {
    let trees = "wool: the tree is given by wool_tree.\n\nmilk and eggs: the tree depends on Cows:\n\n\
        \x20 * If Cows is equal to 3, the tree is milk_tree.\n\n  * Otherwise, the return value is 5.\n";
    let probabilities = "wool: the probability is given by wool_probs[ pen ][ node ] where pen is computed by:\n\n~~~~~ c\npen = Sheep\n~~~~~\n\n\
        milk and eggs: the probability is given by milk_probs[ Cows ].\n";
    let counts = "| Name | Variable |\n|------|------|\n| wool | counts_wool[ pen ][ syntax ] |\n| milk | NA |\n| eggs | counts_eggs[ syntax ] |\n";
    let sections = [
        ("9.3", "Symbols", "This is said below.\n"),
        ("9.3.1", "Tree selection process", trees),
        ("9.3.2", "Probability process", probabilities),
        ("9.3.3", "Tree decoding process", "A tree is gone through.\n"),
        ("9.3.4", "Counting process", counts),
    ];
    let all = tried_as(&crate::spec::VP9, &sections, "").unwrap();
    let through = |tree: &str, probability: &str| {
        format!(
            "{{ n = 0 do {{ node = n >> 1 n = {tree} [ n + read_bool ( {probability} ) ] }} while ( n > 0 ) syntax = - n }}"
        )
    };
    let wool = through("wool_tree", "wool_probs [ pen ] [ node ]");
    assert_eq!(
        does(&all, "S wool"),
        format!("pen = Sheep\n{wool}\ncounts_wool [ pen ] [ syntax ] += 1\nreturn syntax")
    );
    let milk = through("milk_tree", "milk_probs [ Cows ]");
    let milk = format!("if ( Cows == 3 ) {{ {milk} }} else {{ syntax = 5 }}");
    assert_eq!(does(&all, "S milk"), format!("{milk}\nreturn syntax"));
    assert_eq!(does(&all, "S eggs"), format!("{milk}\ncounts_eggs [ syntax ] += 1\nreturn syntax"));
    // An element of which nothing says whether it is counted.
    let mut less = sections;
    less[4].2 = "| Name | Variable |\n|------|------|\n| wool | NA |\n";
    let error = tried_as(&crate::spec::VP9, &less, "").unwrap_err();
    assert_eq!(format!("{error:#}"), "nothing says whether milk is counted");
}

/// The specification whose units are sentences, for a text of our own.
const COUNTED: crate::spec::Spec = crate::spec::Spec {
    chapters: &["7"],
    modes: &[],
    names: &[],
    choices: &[],
    arrays_in_rows: &[],
    left_out: &[],
    ..crate::spec::H264
};

/// Sections in the form that `laid` gives a text: each paragraph with the numbers of its sentences.
fn counted(sections: &[(&str, &str, &str)], readings: &str) -> Processes {
    tried_counted(sections, readings).unwrap()
}

fn tried_counted(sections: &[(&str, &str, &str)], readings: &str) -> Result<Processes> {
    let mut all: Vec<Section> =
        sections.iter().map(|&(number, title, source)| section(number, title, source)).collect();
    for own in &mut all {
        let mut first = 1;
        for block in own.blocks.iter_mut().filter(|block| block.kind == Kind::Prose) {
            let parts: Vec<String> = block.source.trim().split_inclusive(". ").map(str::to_string).collect();
            let count = parts.len();
            block.units = Some(crate::markdown::Units::of(first, parts));
            first += count;
        }
    }
    let pieces = own_pieces(&all);
    let mut readings = Readings::parse(readings).unwrap();
    readings.take_wordings(&all).unwrap();
    processes(&COUNTED, &all, &pieces, &readings)
}

/// spec 068 FR9, FR21: arrays that are written out where a process is started are filled before it, places of an array are the array, and `a = b` gives an input as `a set equal to b` does
/// (H.264 §8.7, §8.7.1, §8.7.2).
#[test]
fn processes_are_given_whole_arrays() {
    let shear =
        ("7.2", "Fleece process", "The variable wool is set equal to farN[ 0 ] + nearN[ 0 ] * bladeN.\n");
    let of = |words: &str| {
        let all = counted(&[("7.1", "Mill process", words), shear], "takes 7.2 bladeN farN nearN -> wool\n");
        let open = all.states.values().any(|own| matches!(own, State::Open(_)));
        (does(&all, "process_7_1"), open)
    };
    for (words, means) in [
        (
            "The process in [section 7.2] is invoked with bladeN = 1 and ( farN[ k ], nearN[ k ] ) = ( 4, k ) with k = 0..3 as the inputs and northN as the output.",
            "{ for ( k = 0 ; k <= 3 ; k ++ ) { farN [ k ] = 4 nearN [ k ] = k } invoke process_7_2 ( 1 , farN , nearN ) -> wool : northN }",
        ),
        (
            "The process in [section 7.2] is invoked with farN[ i ] and nearN[ i ] ( i = 0..3 ) and bladeN as the inputs and northN as the output.",
            "invoke process_7_2 ( bladeN , farN , nearN ) -> wool : northN",
        ),
        (
            "The process in [section 7.2] is invoked with farN[ 0 ], nearN[ 0 ], farN[ 1 ], nearN[ 1 ], and bladeN as the inputs and northN as the output.",
            "invoke process_7_2 ( bladeN , farN , nearN ) -> wool : northN",
        ),
    ] {
        assert_eq!(of(words), (means.to_string(), false), "{words}");
    }
    // A place of an array that the process does not take is no array.
    let words = "The process in [section 7.2] is invoked with lambN[ 0 ], lambN[ 1 ], and lambN[ 2 ], and lambN[ 3 ] as the inputs and northN as the output.";
    assert!(of(words).1, "{}", of(words).0);
}

/// spec 068 FR9, FR21: a case can end with a list of conditions, and a condition of a list with one of its own; one alone can be the formula below (H.264 §8.7.2.1, §8.7.2.4). What stands
/// under a condition and is none is not lost.
#[test]
fn conditions_have_lists_below() {
    let one = |source: &str| {
        let all = counted(&[("7.1", "Mill process", source)], "reads the barn is wet => Wet is equal to 1\n");
        let open = all.states.values().any(|own| matches!(own, State::Open(_)));
        (does(&all, "process_7_1"), open)
    };
    assert_eq!(
        one("If Sheep is equal to 1 and any of the following conditions are true, Barn is set equal to 4:\n\n\
            \x20 * Goats is equal to 1,\n\n\
            \x20 * Cows is equal to 2 and both of the following conditions are true:\n\n\
            \x20     * Hens is equal to 3,\n\n\
            \x20     * Hay is equal to 4.\n\n\
            Otherwise, Barn is set equal to 0.\n"),
        (
            "if ( Sheep == 1 && ( Goats == 1 || ( Cows == 2 && ( Hens == 3 && Hay == 4 ) ) ) ) { Barn = 4 } else { Barn = 0 }".into(),
            false
        )
    );
    assert_eq!(
        one("If the barn is wet and the following condition holds,\n\n~~~~~ c\nGoats < 5 && Cows < 6\n~~~~~\n\nBarn is set equal to 1.\n").0,
        "if ( Wet == 1 && ( Goats < 5 && Cows < 6 ) ) { }\nBarn = 1"
    );
    // `or` before a list would leave open what belongs together, and a step is no condition.
    for source in [
        "If Sheep > 1 or any of the following conditions are true, Barn is set equal to 4:\n\n  * Goats is equal to 1.\n",
        "If any of the following conditions are true, Barn is set equal to 4:\n\n  * Goats is equal to 1:\n\n      * Cows is set equal to 2.\n",
    ] {
        assert!(one(source).1, "{source}: {}", one(source).0);
    }
}

/// spec 068 FR21: whoever defines a function at a sentence says nothing of what that does, so one that does something is refused there: its steps would go by unseen.
#[test]
fn functions_are_defined_where_nothing_is_done() {
    let source = "The wool is that of the sheep.\n\nThe variable Barn is set equal to 1.\n";
    let of = |number: usize| {
        tried_counted(
            &[("7.1", "Mill process", source)],
            &format!(
                "remarks 7.1 {}\ndefines 7.1 {number}\n  shear( x ) {{\n    return x\n  }}\n",
                3 - number
            ),
        )
    };
    assert_eq!(of(1).unwrap().states[&("7.1".to_string(), 1)], State::ByHand);
    assert_eq!(
        of(2).unwrap_err().to_string(),
        "7.1 2: a function is defined at a sentence that does something"
    );
}

/// spec 068 FR21: a sentence that only introduces what stands under it has no condition of its own: called one, it would have its steps done always, so it is refused.
#[test]
fn heads_have_no_condition() {
    let of = |head: &str| {
        let source = format!("{head}\n\n- The variable Wool is set equal to 1.\n");
        tried_counted(&[("7.1", "Mill process", &source)], "head 7.1 1\n")
    };
    assert!(of("The following applies:").is_ok());
    let why = of("When Barn is 7, the following applies:").unwrap_err().to_string();
    assert_eq!(why, "7.1 1: a head with a condition, and steps under it");
    // One that a mark calls so has lost its words by then, and only whether there was a condition in them is left.
    let marked = |under: &str| {
        let mut all = section("7.1", "Mill process", &format!("as follows:\n\n- {under}\n"));
        for (at, block) in all.blocks.iter_mut().filter(|own| own.kind == Kind::Prose).enumerate() {
            let mut units = crate::markdown::Units::of(at + 1, vec![block.source.trim().to_string()]);
            units.cases.extend((at == 0).then_some(1));
            block.units = Some(units);
        }
        processes(&COUNTED, &[all], &[], &Readings::default()).map(|_| ())
    };
    let why = marked("The variable Wool is set equal to 1.").unwrap_err().to_string();
    assert_eq!(why, "7.1 1: a mark calls it a head, and it has a condition and steps under it");
    assert!(marked("Sheep eat grass in the north.").is_ok());
}

/// spec 068 FR9, FR21: what is equal to one or equal to another is one of them, and what is not equal to several is none; and the rest of a condition that isn't read is no part of the process that
/// follows it (H.264 §8.2.4.3, §8.4).
#[test]
fn conditions_have_several_values() {
    let shear = ("7.2", "Fleece process", "The variable wool is set equal to 1.\n");
    let of = |condition: &str| {
        let source = format!(
            "If Barn is {condition}, the process in [section 7.2] is invoked with Barn give northN.\n"
        );
        let all = counted(&[("7.1", "Mill process", &source), shear], "takes 7.2 sheepN -> wool\n");
        let open = all.states.values().any(|own| matches!(own, State::Open(_)));
        (does(&all, "process_7_1").split(" ) {").next().unwrap().to_string(), open)
    };
    assert_eq!(of("equal to 0 or equal to 1"), ("if ( ( Barn == 0 || Barn == 1 )".into(), false));
    assert_eq!(of("not equal to 2, 3, or 4"), ("if ( ( Barn != 2 && Barn != 3 && Barn != 4 )".into(), false));
    assert!(of("equal to 0 or as large as the sheep").1);
    assert!(of("equal to 0 and as large as the sheep").1);
}

/// spec 068 FR9, FR21: a process is started in whatever words, by its section: `a set equal to b`, two variables at once, `a give b` in short, and a name that is not said is
/// the same here. What it is given too many of is refused, and a condition among the words is not passed over.
#[test]
fn processes_start_in_other_words() {
    let shear = ("7.2", "Fleece process", "The variable wool is set equal to sheepN * bladeN.\n");
    let takes = "takes 7.2 sheepN bladeN -> wool\n";
    let of = |words: &str| {
        let all = counted(&[("7.1", "Mill process", words), shear], takes);
        let open = all.states.values().any(|own| matches!(own, State::Open(_)));
        (does(&all, "process_7_1"), open)
    };
    for (words, means) in [
        (
            "The process in [section 7.2] is invoked with sheepN set equal to 3 and bladeN set equal to 5 as the inputs and northN as the output.",
            "invoke process_7_2 ( 3 , 5 ) -> wool : northN",
        ),
        (
            "The process in [section 7.2] is invoked with ( sheepN, bladeN ) set equal to ( 3, 5 ) as the inputs and northN as the output.",
            "invoke process_7_2 ( 3 , 5 ) -> wool : northN",
        ),
        (
            "The process in [section 7.2] is invoked with bladeN set equal to 5 give northN.",
            "invoke process_7_2 ( sheepN , 5 ) -> wool : northN",
        ),
        (
            "run [section 7.2] on sheepN , bladeN give northN .",
            "invoke process_7_2 ( sheepN , bladeN ) -> wool : northN",
        ),
    ] {
        assert_eq!(of(words), (means.to_string(), false), "{words}");
    }
    for words in [
        "The process in [section 7.2] is invoked when needed with sheepN set equal to 3 give northN.",
        "run [section 7.2] when needed on sheepN give northN .",
        "The process in [section 7.2] is invoked with lambN set equal to 3 give northN.",
        // One of its two inputs, and nobody says which: the first one is a guess.
        "The process in [section 7.2] is invoked with lambN as the input and northN as the output.",
        "The process in [section 7.2] is invoked with ( 1, 2 ) and catN as the inputs and northN as the output.",
    ] {
        assert!(of(words).1, "{words}: {}", of(words).0);
    }
}

/// spec 068 FR9, FR21: what is said of the first component holds for the one that is decoded, where a line says so, and nowhere else.
#[test]
fn processes_are_of_each_component() {
    let source =
        "Sprime[ 0 ][ 1 ] is set equal to BitDepth_Y. Sprime[ 1 ][ 1 ] is set equal to Clip1_Y( 3 ).\n";
    let all = counted(&[("7.1", "Mill process", source)], "components 7.1\n");
    assert_eq!(
        does(&all, "process_7_1"),
        "Sprime [ Component ] [ 1 ] = ( Component == 0 ? BitDepth_Y : BitDepth_C )\n\
        Sprime [ 1 ] [ 1 ] = ( Component == 0 ? Clip1_Y ( 3 ) : Clip1_C ( 3 ) )"
    );
    let all = counted(&[("7.1", "Mill process", source)], "");
    assert_eq!(
        does(&all, "process_7_1"),
        "Sprime [ 0 ] [ 1 ] = BitDepth_Y\nSprime [ 1 ] [ 1 ] = Clip1_Y ( 3 )"
    );
}

/// spec 068 FR9, FR21: what a step needs is done before it, when the text says it behind that: `… is a + b, where b is …`; what hangs on a number of a loop is done for each.
#[test]
fn definitions_come_before_their_use() {
    let one = |source: &str| does(&counted(&[("7.1", "Mill process", source)], ""), "process_7_1");
    assert_eq!(
        one("The variable Barn is set equal to northN + 1.\n\nThe variable northN is set equal to 2.\n"),
        "northN = 2\nBarn = northN + 1"
    );
    // One that has a value already stays where it is.
    assert_eq!(
        one(
            "The variable northN is set equal to 1.\n\nThe variable Barn is set equal to northN.\n\nThe variable northN is set equal to 2.\n"
        ),
        "northN = 1\nBarn = northN\nnorthN = 2"
    );
    assert_eq!(
        one("The variable zN is set equal to 2 * x.\n\nWool[ x ] is set equal to zN with x = 0..3.\n"),
        "for ( x = 0 ; x <= 3 ; x ++ ) { zN = 2 * x Wool [ x ] = zN }"
    );
}

/// spec 068 FR9, FR21: samples are there or not, all of them or one of some, for each number of their ranges; and what is marked as not there is forgotten.
#[test]
fn samples_are_available_or_not() {
    let one = |source: &str| does(&counted(&[("7.1", "Mill process", source)], ""), "process_7_1");
    assert_eq!(
        one("If all samples p[ x ] with x = -1..1 are marked as available, Barn is set equal to 1.\n"),
        "if ( ( there p [ - 1 ] && there p [ 0 ] && there p [ 1 ] ) ) { Barn = 1 }"
    );
    assert_eq!(
        one("If any samples p[ x ] with x = 0..1 are marked as not available, Barn is set equal to 1.\n"),
        "if ( ( ! there p [ 0 ] || ! there p [ 1 ] ) ) { Barn = 1 }"
    );
    assert_eq!(
        one("If Barn is equal to 1, the sample p[ 3 ] is marked as not available.\n"),
        "if ( Barn == 1 ) { forget p [ 3 ] }"
    );
}

/// spec 068 FR21: a line that says by places what words mean has none of them, takes them from the text, and is refused when the paragraph has another count of signs.
#[test]
fn wordings_are_said_by_places() {
    let source = "The current sheep is shorn when it rains.\n\nThe variable Barn is set equal to the wool of the current sheep.\n";
    let of = |line: &str| {
        let all = [section("7.1", "Mill process", source)];
        let mut own = Readings::parse(line).unwrap();
        own.take_wordings(&all).map(|()| {
            let read = crate::words::Paragraph::cut(
                "The variable Barn is set equal to the wool of the current sheep.",
                1,
            )
            .unwrap();
            let own = own.reworded(read.signs());
            own.iter().map(|sign| &*sign.text).collect::<Vec<_>>().join(" ")
        })
    };
    assert_eq!(
        of("reads-at 7.1 2 14 #8-13 => Wool[ Sheep ]").unwrap(),
        "The variable Barn is set equal to Wool [ Sheep ] ."
    );
    assert!(of("reads-at 7.1 2 13 #8-13 => Wool[ Sheep ]").unwrap_err().to_string().contains("14 signs"));
    // The tool that makes such a line finds the first place of the words.
    let own = Wording::at_its_place(
        "the wool of the current sheep => Wool[ Sheep ]",
        &[section("7.1", "Mill process", source)],
    );
    assert_eq!(own.unwrap().as_deref(), Some("reads-at 7.1 2 14 #8-13 => Wool[ Sheep ]"));
}

/// spec 006 FR16, spec 068 FR21: each step has the sentence that it is made of, also where a paragraph has several and where a case goes on in the next one; without places it is the same.
#[test]
fn steps_have_their_sentences() {
    let source = "The variable Barn is set equal to Sheep. Wool is set equal to 2.\n\n\
        The following applies:\n\n\
        \x20 * If Barn is equal to 1, Hay is set equal to 1.\n\n\
        \x20 * Otherwise, Hay is set equal to 2.\n";
    let all = counted(&[("7.1", "Mill process", source)], "");
    let own = &all.placed.0.iter().find(|own| own.function.name == "process_7_1").unwrap().function.body;
    let mut places = Vec::new();
    own.iter().for_each(|step| {
        step.walk(&mut |own| {
            places.extend(own.place().into_iter().chain(own.place_of_others()).map(str::to_string))
        });
    });
    assert_eq!(places, ["7.1/1", "7.1/2", "7.1/4", "7.1/5", "7.1/4", "7.1/5"]);
    let mut plain = own.clone();
    plain.iter_mut().for_each(Stmt::plain);
    assert_eq!(
        plain,
        all.routines.iter().find(|own| own.function.name == "process_7_1").unwrap().function.body
    );
}

/// spec 068 FR21: a variable that is made from what it was needs that value, as a range that becomes smaller by a part of itself (H.264 §9.3.3.2.1): the steps stay in their order. And
/// steps of which each needs another one have none: that is an error, and nothing is written.
#[test]
fn what_changes_itself_is_no_definition() {
    let source = "The variable partN is set equal to PartOf[ sheepN ].\n\nThe variable sheepN is set equal to sheepN - partN.\n";
    assert_eq!(
        does(&counted(&[("7.1", "Mill process", source)], ""), "process_7_1"),
        "partN = PartOf [ sheepN ]\nsheepN = sheepN - partN"
    );
    let known = BTreeSet::new();
    let set = |to: &str, from: &str| {
        let from = crate::columns::expression(from, 1).unwrap();
        Stmt::Set(Expr::Name(to.into()), "=".into(), from)
    };
    let mut round = vec![set("a", "b"), set("b", "c"), set("c", "b")];
    let why = steps::definitions_first(&mut round, &known).unwrap_err().to_string();
    assert!(why.contains("no order"), "{why}");
    // A case that asks for what it sets is no definition either, and a loop can need one.
    let case = |is: &str| {
        let is = crate::columns::expression(is, 1).unwrap();
        Stmt::If(is, Box::new(set("a", "1")), Some(Box::new(set("a", "2"))))
    };
    let mut all = vec![set("b", "a"), case("a == 0")];
    steps::definitions_first(&mut all, &known).unwrap();
    assert!(matches!(all[0], Stmt::Set(..)));
    let mut all = vec![set("b", "a"), case("wet == 0")];
    steps::definitions_first(&mut all, &known).unwrap();
    assert!(matches!(all[1], Stmt::Set(..)));
}

/// spec 068 FR9, FR21: which of several processes is run hangs on a value, whose names a table has (`modes` of the `Spec`): without one that sentence stays open, and so does one that names no last section.
#[test]
fn one_of_several_processes_waits_for_its_table() {
    let shear = ("7.2", "Shear process", "The variable wool is set equal to 1.\n");
    let wash = ("7.3", "Wash process", "The variable wool is set equal to 2.\n");
    for words in [
        "Depending on the kind, one of the processes in clauses 7.2 to 7.3 is invoked.",
        "One of the processes in clauses 7.2 and further ones is invoked.",
    ] {
        let all = counted(&[("7.1", "Mill process", words), shear, wash], "");
        assert!(all.states.values().any(|own| matches!(own, State::Open(_))), "{words}");
        assert!(!does(&all, "process_7_1").contains("invoke"), "{words}");
    }
}

/// spec 068 FR9, FR21: a list of what goes into a process does nothing. One with a formula in it says what is done, also where its head is only that (H.264 §9.3.3.2.1).
#[test]
fn lists_with_formulas_are_no_inputs() {
    let of = |source: &str| {
        let all = counted(
            &[("7.1", "Mill process", source)],
            "takes 7.1 hay ->\nreads the barn is found as => as\n",
        );
        let open = all.states.values().filter(|own| matches!(own, State::Open(_))).count();
        (does(&all, "process_7_1"), open)
    };
    let list = "Input to this process is as follows:\n\n  * hay, the food.\n\nBarn is set equal to 1.\n";
    assert_eq!(of(list), ("Barn = 1".into(), 0));
    let steps = "The barn is found as follows:\n\n  * Given hay, Goats is derived by\n\n    ~~~~~ c\n    Goats = hay >> 6\n    ~~~~~\n\n  * Barn is set equal to 1.\n";
    assert_eq!(of(steps).0, "Goats = hay >> 6\nBarn = 1");
}
