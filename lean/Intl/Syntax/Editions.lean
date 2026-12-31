import Intl.Syntax.Texts

/-!
# Which grammars the locale data of a version are read by

A version of UTS #35 comes with each version of the locale data, and its productions change from one to the next.
-/

namespace Intl.Syntax

/-- The versions of the locale data that are known here, each with the grammars of its UTS #35. With data of another one nothing says how it is to be read. -/
def textsOf? (version : String) : Option Texts := [("48", before), ("48-1", before), ("48-2", before), ("49-1", latest)].lookup version

end Intl.Syntax
