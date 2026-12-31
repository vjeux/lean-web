import Run.LaterPrograms

/-!
# `lean-web-run`

The program `lean-web-run` answers as `Run.Test262` says, and has the texts that came after ES2026, such as Temporal, and with `--locales` Intl (`Run.LaterPrograms`).
-/

def main (args : List String) : IO UInt32 := Run.Test262.answerAll Run.Later.readLocales Run.Later.what args
