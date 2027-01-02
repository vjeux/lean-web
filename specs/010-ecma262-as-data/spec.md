**ID**: `010-ecma262-as-data` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: notation, ecma-language · **Builds on**: spec 001, spec 003, spec 005

# ECMA-262 as data

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The JavaScript semantics is the text of ECMA-262, transcribed into a formal notation that a program can read and that prints back to the standard's own words. Every algorithm step the machine runs (spec 011) traces to a step of the standard, an auditor can check any line against the spec text, and moving to a newer edition is a diff of the transcription.

## Terms

- **Edition**: a published edition of ECMA-262; the version set picks one, the latest published by default (spec 003 FR7, FR12). Each edition has its own transcription and generated Lean.
- **Notation**: the formal language the transcription is written in: grammar productions, algorithm steps, syntax-directed operations, early error rules, tables, records and the realm's intrinsics (FR1).
- **Transcription**: `spec-data/ecma262/<edition>/`, an edition written in the notation, one file per clause.
- **Round trip**: printing the transcription back to the standard's text and comparing it with `spec.html` (FR3).
- **Layout sidecar**: name-keyed data (`spec-data/ecma262/<edition>/layout/`) that holds what the notation does not need but the text has: headings, notes, line breaks and editorial wording, with a hole where each transcribed piece goes, so the round trip can be byte-for-byte. It is per edition because that text changes between editions (FR9).
- **Phrasebook**: the table (`spec-data/ecma262/<edition>/phrasebook.txt`) that gives every construct of the notation its words in the standard; printing applies it (FR3). It is the only place where English gets a meaning.
- **Generated Lean**: `lean/Ecma/Gen/<Edition>/`, produced from the transcription by `cargo xtask gen` (spec 003 FR8).
- **Spec issue**: a place where an edition is ambiguous, contradictory or wrong, found while transcribing or testing (FR7).

## Requirements

- **FR1 — The notation.** The notation MUST express, as data: the lexical and syntactic grammars with parameters and lookahead restrictions (§5.1); algorithm steps with their conventions (§5.2): `Let`, `Set`, `If`, `Repeat`, `For each`, `Return`, `Assert`, `?` and `!` shorthands, `Perform`, records and lists; syntax-directed operations as rules per production, including chain productions; static semantics and early errors; abstract closures; tables (well-known intrinsics, well-known symbols, internal methods and slots); the realm's intrinsics and their property attributes; and algorithms declared without steps, which are host-defined (spec 011 FR12). Its definition lives in `crates/notation/` with a reference document `docs/notation.md`.
- **FR2 — Complete transcription.** Every algorithm, syntax-directed operation, early error rule, grammar production, table and intrinsic of an edition MUST be in its transcription, Annex B included (the web and Node profiles turn it on, spec 012 FR9). `cargo xtask gen --coverage` MUST list every clause id of `spec.html` and whether it is transcribed; the list MUST be complete for M2 (spec 006). Until then `spec-data/ecma262/<edition>/missing.txt` MUST list the clauses with a gap, and `gen --check` MUST fail when that is not what the transcription lacks, so that a loss shows in a diff.
- **FR3 — Round trip.** `cargo xtask gen --check` MUST print every transcribed clause back to text and compare it with the edition's published `spec.html` (its tag in `tc39/ecma262`), after applying the layout sidecar, byte for byte, and MUST fail on any difference. It MUST also check that parsing the printed notation gives back the same data, and that the standard's words have exactly one reading by the phrasebook and that it is the transcription, because two constructs can have the same words.
- **FR4 — Generation.** `cargo xtask gen` MUST produce `lean/Ecma/Gen/<Edition>/` for every edition deterministically: the grammar as data, every algorithm as data (`Ecma.Gen.Alg`), the syntax-directed operations, early errors, tables and the realm. Ids (clauses, algorithms, productions, nonterminals, fields, property keys) MUST be natural numbers that do not move when other declarations are added: each is the name's bytes read as one number, which prints without a table and is the same in every edition and standard. Tables keyed by them are search trees written out balanced, so the kernel compares ids as numbers (spec 011 FR14).
- **FR5 — No hand-written semantics in the language.** *(review)* The behavior of the language and its built-ins MUST come from the generated data. Hand-written Lean in `lean/Ecma/` MAY only define the notation's primitives (spec 011 FR2) and the machine; a hand-written special case for one algorithm is a bug unless it is an L1 shortcut with its theorem (spec 030).
- **FR6 — Assertions.** Every `Assert` step of the spec MUST be checked when the machine runs (a failed assertion stops the run with the assertion's clause id and is reported as a spec issue or a bug) and SHOULD, where cheap, be proved to hold for every run (spec 011 FR9).
- **FR7 — Spec issues are written up.** Every spec issue found MUST get a page in `docs/spec-issues/` with the clause, the steps, the observed problem, a minimal program, what the transcription does, and what engines do. The same holds for every other text of the project (spec 002 DEC-5). None is raised on its own: they go out as one batch at the end of the port, each with vjeux's approval (spec 002 FR8).
- **FR8 — Coverage of steps.** The machine MUST be able to record which steps of which algorithms a run reached, and `cargo xtask conformance test262 --step-coverage` MUST report, per algorithm, the steps that no test262 test reaches. The differential generators (spec 004 FR6) use this to aim at unreached steps.
- **FR9 — Editions side by side (spec 003 FR13).** A new edition MUST be added as a new transcription directory, started as a copy of the previous edition's and edited until its round trip passes, so the difference between the two directories is exactly what the edition changed. Its generated Lean lives in its own namespace, the machine runs it unchanged (spec 011 FR1), and the previous edition stays until a decision removes it.
- **FR10 — Proposals, and what engines ship.** *(review)* A proposal that no published edition includes MUST NOT be transcribed for the `strict-spec` profile. The `test262` profile has every proposal that the pinned test262 has tests of, whatever its stage (spec 015 FR16 does so for `using`; DEC-6). An engine profile has what its engine ships turned on at its pinned version, beyond the pinned edition (syntax, built-ins such as `Temporal` and `DisposableStack`, changed steps), since each engine profile does what its engine does (DIFFERENCES.md's rule; DEC-3). There is one program with all of them, and one parser: a profile whose engine lacks a proposal refuses its syntax with an early error, or leaves out its property, by a correction that names it (FR7). Such a proposal MUST be transcribed from the standard's draft where it is merged (the pinned draft commit, db75a09a of Dec 23 2026, an input of its own that is read for the clauses of such features and no other), else from the proposal's own text at its latest published version, pinned like every input (spec 003 FR7), its words read from there and not kept here where spec 003 FR14 says so (Temporal; "Intl era and monthCode", which has the steps of the calendars that Temporal leaves open; Import Text, whose repository names no license), and turned on only for those profiles; `docs/disagreements.md` lists each one under the engines that ship it, and the edition's text replaces the transcription when an edition includes it. What an engine has with no proposal behind it (SpiderMonkey's `InternalError`) has no text to transcribe: it is a correction with its page (FR7) for that engine's profile. `Error.captureStackTrace` has one, at stage 2 on TC39's list (`tc39-error-capturestacktrace`, pinned at its repository's head), and `Function.prototype.caller` and `Function.prototype.arguments` have one at stage 1 ("Legacy reflection features for functions in JavaScript", `tc39-legacy-function-reflection`, pinned at its repository's head), so they are transcribed from those texts for the profiles of the engines that ship them. So are the proposals that the inventory of Dec 30 2026 found running in a pinned browser with no text pinned (DEC-5): Import Text, Deferred Imports Evaluation, Source Phase Imports, Regular Expression Buffer Boundaries, Await Dictionary (`Promise.allKeyed`), the Error Stack Accessor and RegExp Legacy Features (`RegExp.lastMatch` and its companions); and where an engine differs from its proposal's text, that difference is a correction with its page for that engine's profile. Such a text MUST be transcribed as one that adds to an edition and changes it (`docs/notation.md`, "Later texts"): each of its clauses says which one of the edition it takes the place of or adds to, `gen` MUST refuse a change of something that is not there, two texts that change the same when neither is written for the other, and a correction that would get lost, and `gen --check` MUST compare what a changed clause was before with what the edition has. Of a text whose words are not kept here, the repository has the numbers of its sections and steps and our notation (DEC-4), and `gen` MUST refuse a line that it can not read. Which texts go together MUST be data (`layers.txt`): each layer is a program of its own, with the texts of the layer that it is in and its own, and the programs without a text MUST be the same whether it is there or not. So ECMA-402 (spec 017) and Temporal are each there without the other, and together. A text MAY be written for a later text, as Temporal's chapter 15 is for ECMA-402: it can then change what that one has, and take a clause of it away when it says so.
- **FR11 — Linking programs.** Programs from several standards MUST combine by one function, `Program.link`, which gives host-defined declarations (FR1) the steps another standard defines (HTML defines several of ECMA-262's host hooks) and refuses a link where a declaration gets two definitions or a definition has no declaration to fill.
- **FR12 — Every sentence outside a list is tied to what makes it true.** A paragraph, definition or requirement that is no algorithm, table, grammar or fact MUST have a mark in its layout, `<p>{{= <mark>}}words`, that says which definitions and theorems of our Lean are what it says (by their whole names), which steps or data of the text do it (by the ids of their clauses and tables), which words of the phrasebook have that meaning, which section of another input says it, which entry of `docs/open-points.md` has what it leaves open, which page of `docs/spec-issues/` says that the text contradicts it elsewhere, that it only explains something to whoever reads it and asks for nothing, or that it is not to be done, for a reason from a fixed list. A cell of a table that is data MUST have one too when it has words of its own that are not data: “This field must not change after the module is parsed” stands beside a field's type. So does a sentence that says something beside data that stands in it, as “(when the method is present)” does. A sentence that means the same wherever it stands MAY have its mark once, in the phrasebook. The texts of the web have the same marks in a file beside their transcription (spec 020 FR1). Every word of a clause is in a sentence or in data, but for headings, notes and examples, and `cargo xtask gen --check` MUST fail when one is not: a kind of element that nobody reads would hide what is in it. It MUST fail as well when a mark names something that is not there: Lean that nothing declares, a clause without the steps or data it names (steps are no data), nothing under a sentence that is said to introduce something, a section that no row of `docs/open-points.md` begins with, a page that `docs/spec-issues/` doesn't have, a section that another input doesn't have. A mark MUST NOT count as done before a second agent has read it with what it names; `readings.txt` keeps who did, with a number made of the words, the mark and the Lean, and the sentence is open again when that number changes.
- **FR13 — Tables bind the steps.** What a table says about Records, objects, properties, execution contexts and interfaces MUST be data, and `cargo xtask gen` MUST fail when the rest of the transcription says something else: a step that makes a Record with a field that its schema doesn't have, with one twice, without one that it has (but for those with a default or that only some have), or of a schema whose fields nothing says, a step that reads, asks for or sets a field or slot that no table, list of slots, fact, Record or sentence of the phrasebook gives to anything (the notation has no types for aliases, so nobody asks whose field it is, nor whether the value that a step gives a field is of the type that its table has), a step that uses a state component that no execution context has, a method or internal method that takes less than its abstract one or returns something else, or that is one of a schema that nothing names, a schema without steps for one of its abstract methods, a numeric operation with another result than its table or that the table doesn't have, a well-known intrinsic object that the realm doesn't have or that is another global than its table says, a Proxy that asks its handler for another method. The same holds for a sentence that says what the Records or the Abstract Closures of a kind have, take and return: a closure that steps make, pass, apply or return as one of a kind (a Matcher, a MatcherContinuation, a read-modify-write modification function) MUST take that many arguments, of those types, and return what the sentence says, on every way through its steps. So MUST one that a header says this of (“an Abstract Closure with two parameters”). What the grammars' abbreviations stand for (`<TAB>`, `<USP>`) MUST come from the tables that define them (§12.2, §12.3).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `notation_parses_every_construct` (one case per construct of §5.1–5.2); `theorem EcmaEngine.AliasTest.aliases_are_declared` and `theorem EcmaEngine.AliasTest.uses_that_are_too_early` (every alias is declared before a step uses it, §5.2), `theorem EcmaEngine.CallTest.calls_find_their_operations` and `theorem EcmaEngine.CallTest.wrong_calls_are_refused` (every algorithm has its steps, and every call finds an operation that takes its arguments) | unit |
| FR2 | `what_is_lost_is_seen`; `what_a_loop_writes_over_is_not_used_after_it`, `every_kind_of_steps_is_checked_for_loops`; `TODO` a complete transcription (`xtask gen --coverage` lists every clause, and which are missing) | unit, integration |
| FR3 | `xtask gen --check`; `a_clause_goes_around`, `check_fails_on_a_changed_step`, `ambiguous_phrases_are_refused`, `a_mark_needs_a_header` | integration, unit |
| FR4 | `xtask gen --check` (twice, identical output); `lean_is_generated_the_same_twice`, `no_step_is_lost_in_the_lean` | integration, unit |
| FR5 | `review: lean/Ecma outside Gen/ holds primitives and the machine only` | review |
| FR6 | `TODO machine_stops_on_failed_assert`; `suite test262` | unit, conformance |
| FR7 | `review: docs/spec-issues/ entries have a minimal program that runs` ; `TODO xtask spec-issues --run`; `theorem EcmaEngine.CompletionTest.returned_completion_records`, `theorem EcmaEngine.CompletionTest.what_is_found` (which steps are the ones of `returned-completion-records.md`) | review, integration |
| FR8 | `theorem Run.Reached.noting_is_the_run`, `theorem Run.notedPiece_is_the_piece`; `TODO xtask conformance test262 --step-coverage` | proof, unit, integration |
| FR9 | `TODO xtask gen --check` for every edition in `external.toml`; `xtask versions --check` | integration |
| FR10 | `a_chapter_can_be_a_text_of_its_own` | unit, conformance, review, integration |
| FR10 | `a_clause_takes_the_place_of_one_or_adds_to_it` | unit, conformance, review, integration |
| FR10 | `a_correction_is_not_lost` | unit, conformance, review, integration |
| FR10 | `a_grammar_that_refines_defines` | unit, conformance, review, integration |
| FR10 | `a_header_is_corrected` | unit, conformance, review, integration |
| FR10 | `a_heading_without_types_has_a_header` | unit, conformance, review, integration |
| FR10 | `a_layer_has_a_grammar_of_modules` | unit, conformance, review, integration |
| FR10 | `a_layer_has_the_corrections_of_its_texts` | unit, conformance, review, integration |
| FR10 | `a_layer_has_the_texts_around_it` | unit, conformance, review, integration |
| FR10 | `a_layer_is_around_another_one` | unit, conformance, review, integration |
| FR10 | `a_layer_is_there_once` | unit, conformance, review, integration |
| FR10 | `a_line_of_spaces_is_empty` | unit, conformance, review, integration |
| FR10 | `a_method_that_nothing_has` | unit, conformance, review, integration |
| FR10 | `a_name_of_a_type_means_what_its_text_says` | unit, conformance, review, integration |
| FR10 | `a_text_can_be_in_markdown` | unit, conformance, review, integration |
| FR10 | `a_text_can_be_older_than_what_it_changes` | unit, conformance, review, integration |
| FR10 | `a_text_can_show_a_part_of_a_clause` | unit, conformance, review, integration |
| FR10 | `a_text_changes_a_later_text` | unit, conformance, review, integration |
| FR10 | `a_text_takes_a_clause_away` | unit, conformance, review, integration |
| FR10 | `a_text_that_is_not_fetched_is_asked_for` | unit, conformance, review, integration |
| FR10 | `a_whole_standard_is_read_for_some_clauses` | unit, conformance, review, integration |
| FR10 | `an_operation_that_is_gone_is_not_called` | unit, conformance, review, integration |
| FR10 | `changes_are_made` | unit, conformance, review, integration |
| FR10 | `EcmaEngine.Calendars.Rule.Lawful.dateOf_dayOf` | unit, conformance, review, integration |
| FR10 | `EcmaEngine.Calendars.Rule.Lawful.dayOf_dateOf` | unit, conformance, review, integration |
| FR10 | `EcmaEngine.Calendars.Rule.Lawful.partsOf_spec` | unit, conformance, review, integration |
| FR10 | `every_line_of_a_later_text_is_read` | unit, conformance, review, integration |
| FR10 | `ids_that_a_clause_had_before` | unit, conformance, review, integration |
| FR10 | `later_texts_have_a_program_of_their_own` | unit, conformance, review, integration |
| FR10 | `methods_without_types_have_headers` | unit, conformance, review, integration |
| FR10 | `other_words_at_a_place_are_refused` | unit, conformance, review, integration |
| FR10 | `review` | unit, conformance, review, integration |
| FR10 | `some_clauses_of_a_text_are_a_text` | unit, conformance, review, integration |
| FR10 | `suite test262/built-ins/Temporal` | unit, conformance, review, integration |
| FR10 | `suite test262/intl402/Temporal` | unit, conformance, review, integration |
| FR10 | `the_lines_of_an_imported_file_are_its_own` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.Calendars.ruleOf_lawful` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.CallerTest.callers_by_the_text` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ExtensionsTest.caller_by_proposal` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.NextTest.accessors_without_a_setter` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.NextTest.constructors` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.NextTest.environments_have_a_stack` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.NextTest.error_data_only_identifies` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.NextTest.errors_are_known` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.NextTest.profiles_have_what_their_engines_ship` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.NextTest.prototypes_are_no_instances` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.NextTest.records_have_their_fields` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.captured_stacks` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.classes_and_fields` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.contexts_have_their_arguments` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.exports_of_a_namespace` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.legacy_features_are_of_annex_b` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.namespaces_say_whether_they_are_deferred` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.profiles_have_what_their_engines_ship` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.properties_of_the_last_match` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.requests_have_a_phase` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.slots_of_the_last_match` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.stack_of_the_prototype` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.the_last_match_is_written_by_a_match` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.unmapped_arguments_say_their_callee` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.ProposalsTest.who_makes_unmapped_arguments` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.SourcePhaseTest.abstract_module_source` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.SourcePhaseTest.entries_for_a_source` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.SourcePhaseTest.kind_of_a_source` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.SourcePhaseTest.modules_have_no_source` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.SourcePhaseTest.no_object_is_a_source_by_default` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.SourcePhaseTest.sources_are_loaded_alone` | unit, conformance, review, integration |
| FR10 | `theorem EcmaEngine.SourcePhaseTest.sources_are_not_linked` | unit, conformance, review, integration |
| FR10 | `theorem Run.LaterTest.later_texts_by_profile` | unit, conformance, review, integration |
| FR10 | `TODO a_shipped_proposal_is_on_for_its_engine_only` (the `strict-spec` profile refuses such a program) | unit, conformance, review, integration |
| FR10 | `two_later_texts_change_different_things` | unit, conformance, review, integration |
| FR10 | `two_texts_can_add_rows_to_one_table` | unit, conformance, review, integration |
| FR10 | `two_texts_can_have_the_same_operation` | unit, conformance, review, integration |
| FR10 | `what_a_later_text_changes_is_there` | unit, conformance, review, integration |
| FR10 | `what_a_text_does_not_show_stays` | unit, conformance, review, integration |
| FR10 | `what_a_text_was_written_for_is_what_the_edition_has` | unit, conformance, review, integration |
| FR10 | `what_an_older_clause_changes_is_somewhere` | unit, conformance, review, integration |
| FR10 | `what_an_older_clause_shows_is_not_new` | unit, conformance, review, integration |
| FR10 | `what_nothing_defines_is_named` | unit, conformance, review, integration |
| FR10 | `words_are_named_by_their_place` | unit, conformance, review, integration |
| FR10 | `xtask profiles` | unit, conformance, review, integration |
| FR11 | `theorem Ecma.Notation.Test.link_fills`, `theorem Ecma.Notation.Test.link_alone`, `theorem Ecma.Notation.Test.link_refuses_double_definition`, `theorem Ecma.Notation.Test.link_refuses_undeclared` | proof |
| FR12 | `a_declaration_goes_on_at_the_start_of_a_line` | unit, integration, proof |
| FR12 | `a_text_without_layouts_has_its_marks_in_a_file` | unit, integration, proof |
| FR12 | `comments_and_strings_are_no_code` | unit, integration, proof |
| FR12 | `declarations_have_their_whole_names` | unit, integration, proof |
| FR12 | `every_word_is_in_a_unit` | unit, integration, proof |
| FR12 | `how_something_is_compiled_is_not_what_it_says` | unit, integration, proof |
| FR12 | `hypotheses_of_a_section_are_said` | unit, integration, proof |
| FR12 | `marks_are_read` | unit, integration, proof |
| FR12 | `marks_name_what_there_is` | unit, integration, proof |
| FR12 | `marks_stay_when_a_clause_is_drafted_again` | unit, integration, proof |
| FR12 | `sentences_have_marks_in_a_file` | unit, integration, proof |
| FR12 | `sentences_of_the_phrasebook_are_whole` | unit, integration, proof |
| FR12 | `statements_and_heads_are_whole` | unit, integration, proof |
| FR12 | `steps_and_data_of_a_mark_are_there` | unit, integration, proof |
| FR12 | `theorem Ecma.MemoryModel.Execution.admits_readsBytesFrom` | unit, integration, proof |
| FR12 | `theorem Ecma.MemoryModel.Execution.happensBefore_isLeast` | unit, integration, proof |
| FR12 | `theorem Ecma.MemoryModel.Execution.synchronizesWith_isLeast` | unit, integration, proof |
| FR12 | `theorem Ecma.Relation.IsLeast.unique` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ArrayObjectTest.arrays_keep` (and so do arrays, §10.4.2; of a value for `length` that is no Number only the other attributes are compared) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ArrayObjectTest.refuses_other_writers` (who may write to a descriptor that another activation has) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.BuiltinFunctionTest.functions_are_created` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.BuiltinFunctionTest.others_are_not` (each is what CreateBuiltinFunction creates) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ExtensionsTest.extensions_are_found` (extensions that are forbidden) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ExtensionsTest.identity_escapes` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ExtensionsTest.no_caller` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ExtensionsTest.no_colon_after_a_binding` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ExtensionsTest.not_in_strict_code` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ExtensionsTest.refused_in_strict_code` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ExtensionsTest.templates_and_import_calls` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.FieldTest.fields_that_no_step_sets` (what the text says of fields that stay as they are) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.FunctionsTest.constructors_without_new` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.FunctionsTest.lengths` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.FunctionsTest.methods_of_strings` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.FunctionsTest.methods_that_are_not_generic` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.FunctionsTest.names` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.FunctionsTest.other_steps_are_refused` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.FunctionsTest.parameters_and_names` (built-in functions) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.FunctionsTest.reserved_parameters` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.HeaderTest.completions_of_functions` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.HeaderTest.conversions_take_language_values` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.HeaderTest.date_operations_keep_nan` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.HeaderTest.normal_return_types` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.HeaderTest.other_headers_are_refused` (what headers say) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.InvariantsTest.every_rule_is_needed` (the invariants of §6.1.7.3) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.MemoryModelTest.atomics_synchronize` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.MemoryModelTest.chosen_reads` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.MemoryModelTest.coherent_reads` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.MemoryModelTest.races` (Relations and §29) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.MemoryModelTest.reads_what_was_written` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ObjectsTest.dotted_names` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ObjectsTest.essential_methods` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ObjectsTest.numeric_operations` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ObjectsTest.other_names_are_refused` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ObjectsTest.slots_are_given` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.ObjectsTest.wrong_data_is_refused` (internal methods and slots) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.OrdinaryTest.ordinary_objects_keep` (ordinary objects keep the invariants of §6.1.7.3 in every run) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.accessors_without_a_setter` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.constructors_are_global` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.extensible` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.iterator_prototypes` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.never_reached` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.not_functions` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.objects_are_their_entries` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.other_functions_are_refused` (a realm has the objects of the data, and what the data says of them) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.other_objects_are_refused` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.other_values_are_refused` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.prototype_properties` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.prototypes_are_no_instances` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.subclasses` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.RealmTest.typed_array_constructors` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.SchemaTest.classes` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.SchemaTest.environments_have_their_fields` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.SchemaTest.methods_have_steps` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.SchemaTest.other_records_are_refused` (Records, their fields, classes and methods) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.SchemaTest.records_have_their_fields` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.SchemaTest.shared_methods` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.StringObjectTest.string_objects_keep` (and so do String objects, §10.4.3, with a parser that gives no early error for a key that is a numeric string and reads decimal digits as their number) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.TypedArrayObjectTest.typed_arrays_keep` (and so do TypedArrays, §10.4.5, whatever happens to their buffers, but for those on a SharedArrayBuffer that can grow) | unit, integration, proof |
| FR12 | `theorem EcmaEngine.UnicodePatternsTest.algorithms_are_the_same` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.UnicodePatternsTest.grammar_is_the_same` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.UnicodePatternsTest.other_grammars_are_others` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.UnicodePatternsTest.other_rules_are_others` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.UnicodePatternsTest.rules_are_the_same` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.UsesTest.errors_are_native_errors` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.UsesTest.uses_are_listed` | unit, integration, proof |
| FR12 | `theorem EcmaEngine.UsesTest.uses_are_seen` (which algorithms use what) | unit, integration, proof |
| FR12 | `theorem Host.Test.functions_of_the_host` | unit, integration, proof |
| FR12 | `theorem Run.NumericKeysTest.arrays_keep` (the same of the parser that runs) | unit, integration, proof |
| FR12 | `theorem Run.NumericKeysTest.others_are_refused` (grammars and early errors that would be wrong there) | unit, integration, proof |
| FR12 | `theorem Run.NumericKeysTest.our_parser_reads_literals` (what it asks of a parser, proved of the one that runs) | unit, integration, proof |
| FR12 | `theorem Run.NumericKeysTest.string_objects_keep` (the same of the parser that runs, for ES2026 and with Annex B) | unit, integration, proof |
| FR12 | `theorem Run.NumericKeysTest.typed_arrays_keep` (the same of the parser that runs) | unit, integration, proof |
| FR12 | `TODO theorem arguments_objects_keep` | proof |
| FR12 | `TODO theorem module_namespaces_keep` | proof |
| FR12 | `TODO theorem proxies_keep` (so do the other kinds of objects, §10.4 and §10.5, as §6.1.7.3 says of all standard ones) | proof |
| FR12 | `units_are_named_by_numbers_too` | unit, integration, proof |
| FR12 | `what_a_sentence_introduces_is_there` | unit, integration, proof |
| FR12 | `what_stands_in_front_is_said` | unit, integration, proof |
| FR12 | `words_beside_data_are_told` | unit, integration, proof |
| FR12 | `words_of_a_table_are_units_of_their_own` | unit, integration, proof |
| FR12 | `xtask gen --check` | unit, integration, proof |
| FR13 | `tables_of_members_are_read`, `steps_against_a_table_are_refused`, `what_a_step_uses_is_something_that_exists`, `a_step_uses_components_of_the_tables`, `closures_are_what_their_kind_says`, `a_proxy_asks_for_what_its_table_has`, `the_realm_has_what_its_tables_list`, `abbreviations_come_from_their_table`; `xtask gen` | unit, integration |

## Decision log

### DEC-1 — A notation in the SpecTec family

The notation follows SpecTec, the language the WebAssembly specification uses to mechanize itself and that ecma-formal adapted for ECMA-262: algorithms stay readable as the standard writes them, and a printer can reproduce prose. Writing the semantics directly as Lean definitions was rejected: nothing would tie a definition to the text it comes from, and moving to a new edition would be a rewrite. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Transcribe, don't extract

The transcription is written by agents and checked by the round trip, rather than extracted automatically from `spec.html` (the approach of ESMeta, which compiles the spec's prose into an intermediate language). Extraction depends on heuristics about prose and still needs hand fixes; a transcription checked byte for byte has no unchecked step between the text and the data. ESMeta stays useful as an independent oracle for the differential tests. Accepted by vjeux, Dec 28 2026.

### DEC-3 — What engines ship, for their profiles

vjeux, Dec 28 2026, 08:49 Paris, approving the first corrections: "Let's build what is live for these cases instead of the literal spec. Keep it in differences.md": each engine profile does what its live engine does (DIFFERENCES.md). The machine lane found on Dec 29 2026 that every engine's realm has properties beyond ES2026 (explicit resource management, RegExp's statics, `Temporal`, the iterator helpers that came later), and that 6,843 files of test262 name `Temporal`. FR10 therefore transcribes what an engine ships turned on, from the proposal's latest published text, for that engine's profile only, as spec 015 already does for `using`; the `test262` profile has the finished proposals that the pinned test262 tests, and the `strict-spec` profile keeps the published edition. A finished proposal is transcribed from the standard's draft where it is merged, and what an engine has with no proposal is a correction (FR7). Coordinator's decision within vjeux's rule, Dec 29 2026, after notation's reading.

### DEC-4 — A text whose words are not here

Temporal's proposal is one of the texts whose words are not in the repository (spec 003 FR14, DEC-9; vjeux, Dec 29 2026: "You can reference them with their numbers but not write down the original text"). For a transcription this means: no notation of its steps, no layouts, no quotations, and a phrasebook that names the place of a wording, with a number made of its words, instead of the wording. `gen` has the pinned source at hand and makes the rest from it, so the round trip holds as for an edition. How that is written is parser's design, approved by the coordinator on Dec 29 2026. What is generated of the edition and of such a text together is in a program of its own, `AnnexB.Next.Later`, and no module of the other programs has any of it, so that a release can leave it out whole (tooling's finding of the same day, agreed on by the coordinator).

### DEC-5 — Proposals that the inventory found

The three pinned browsers were asked on Dec 30 2026 for 25 pieces of syntax that TC39 has proposals for, and for every property of ECMA-262's objects (spec 020 DEC-10). Beyond the edition, the pinned draft and the proposals that FR10 already names, they run: Import Text (all three), Deferred Imports Evaluation (WebKit), the syntax of Source Phase Imports, Regular Expression Buffer Boundaries, Await Dictionary and the Error Stack Accessor (Firefox), and the properties of RegExp Legacy Features (all three, each with differences from what the proposal says of them). Node 26.15.1 reads `import source` too, which the V8 of Chromium 159 does not, so that one is Node's and not the profile `v8`'s; it refuses the file of an Import Text. Each is transcribed from its proposal for the engines that ship it (FR10, DEC-3). V8's `Intl.v8BreakIterator` has no text; it gets its line in `docs/disagreements.md` with Intl (spec 017). Coordinator's decision by the rule of DEC-3, Dec 30 2026.

### DEC-6 — One program with every proposal, and what the profile of test262 has

Agreed on by the coordinator and notation, Dec 30 2026. A layer is a program and a parser of its own, and seven proposals that three engines ship in five combinations would have needed one for each. So the program has all of them, and a profile takes away what its engine lacks: an early error refuses the new syntax, and a built-in is left out. Both are corrections, with a page and a line in `DIFFERENCES.md`. The `test262` profile has a proposal exactly when the pinned test262 has tests of it, for nothing else says which behaviour test262 stands for; DEC-3 had said "finished", which no proposal is before it is in the draft. By that it has no `Error.captureStackTrace`. In spec 012's terms these are choices of the profile, not of the program.
