import Wasm.Limits.Modules
import Wasm.Machine.Config

/-!
# The limits of the JavaScript API

“An implementation must reject a module that exceeds one of the following limits with a `CompileError`” (WebAssembly JavaScript Interface, 9), and “must throw a `RuntimeError` if one of the following limits is
exceeded during runtime”. The numbers are the text's.
-/

namespace Web.Assembly

open Wasm

/-- How far each type is from one that has no supertype: “where a type defined with no supertype has depth 0”. -/
def depths (sts : List SubType) : Array Nat := sts.foldl (init := #[]) fun depths st => depths.push (match st with
  | .SUB _ supers _ => supers.foldl (init := 0) fun most x => match x with
    | .IDX x => max most (depths[x.toNat]?.getD 0 + 1)
    | _ => max most 1)

/-- How much a module has of what the text limits, and the most that it may have. -/
def limitsOf (bytes : ByteArray) (m : Module) : List (Nat × Nat) :=
  let types := Limit.subtypes m
  let imported (is : ExternType → Bool) : Nat := Limit.importsOf m is
  let functions : List (Nat × Nat) := types.map fun | .SUB _ _ (.FUNC ts us) => (ts.length, us.length) | _ => (0, 0)
  let parameters : Array Nat := (functions.map (·.1)).toArray
  let memories := m.mems.map (·.memtype) ++ m.imports.filterMap fun i => match i.externtype with | .MEM mt => some mt | _ => none
  let pages (at_ : AddrType) : Nat := Limit.most (memories.map fun mt =>
    if mt.addrtype = at_ then max mt.limits.u64.toNat ((mt.limits.u64?.map (·.toNat)).getD 0) else 0)
  let instructions : List Instr := (m.funcs.map (·.expr) ++ Limit.constants m).flatMap Limit.instrsOfEach
  [-- “The maximum size of a module is 1,073,741,824 bytes (1 GiB).”
   (bytes.size, 1073741824),
   -- “The maximum number of types defined in the types section is 1,000,000.”
   (types.length, 1000000),
   -- “The maximum number of recursion groups defined in the types sections is 1,000,000.”
   (m.types.length, 1000000),
   -- “The maximum number of types defined in a recursion group is 1,000,000.”
   (Limit.most (m.types.map fun t => match t.rectype with | .REC sts => sts.length), 1000000),
   -- “The maximum depth of a defined subtype hierarchy is 63”
   ((depths types).foldl max 0, 63),
   -- “The maximum number of functions defined in a module is 1,000,000.”
   (m.funcs.length, 1000000),
   -- “The maximum number of imports declared in a module is 1,000,000.”
   (m.imports.length, 1000000),
   -- “The maximum number of exports declared in a module is 1,000,000.”
   (m.exports.length, 1000000),
   -- “The maximum number of globals defined in a module is 1,000,000.”
   (m.globals.length, 1000000),
   -- “The maximum number of tags defined in a module is 1,000,000.”
   (m.tags.length, 1000000),
   -- “The maximum number of data segments defined in a module is 100,000.”
   (m.datas.length, 100000),
   -- “The maximum number of tables, including declared or imported tables, is 100,000.”
   (m.tables.length + imported (fun | .TABLE _ => true | _ => false), 100000),
   -- “The maximum size of a table is 10,000,000.”
   (Limit.most (m.tables.map fun t => t.tabletype.limits.u64.toNat), 10000000),
   -- “The maximum number of table entries in any table initialization is 10,000,000.”
   (Limit.most (m.elems.map fun e => e.exprs.length), 10000000),
   -- “The maximum number of memories, including defined and imported memories, is 100.”
   (m.mems.length + imported (fun | .MEM _ => true | _ => false), 100),
   -- “The maximum `min` or `max` field of a 32-bit memory is 65,536 pages (4 GiB).”
   (pages .I32, 65536),
   -- “The maximum `min` or `max` field of a 64-bit memory is 2^37-1 pages (2^53 - 2^16 bytes).”
   (pages .I64, 137438953471),
   -- “The maximum number of parameters to any function or block is 1,000.” A block has a type of the module.
   (Limit.most (functions.map (·.1)), 1000),
   -- “The maximum number of return values for any function or block is 1,000.”
   (Limit.most (functions.map (·.2)), 1000),
   -- “The maximum size of a function body, including locals declarations, is 7,654,321 bytes.”
   (Limit.Binary.of bytes .code, 7654321),
   -- “The maximum number of locals declared in a function, including implicitly declared as parameters, is 50,000.”
   (Limit.most (m.funcs.map fun f => f.locals.length + (parameters[f.typeidx.toNat]?).getD 0), 50000),
   -- “The maximum number of fields in a struct is 10,000.”
   (Limit.Structure.of m .fields, 10000),
   -- “The maximum number of operands to `array.new_fixed` is 10,000.”
   (Limit.most (instructions.map fun | .ARRAY_NEW_FIXED _ n => n.toNat | _ => 0), 10000)]

/-- Whether a module keeps to every limit. -/
def isWithinTheLimits (bytes : ByteArray) (m : Module) : Bool := (limitsOf bytes m).all fun (much, most) => much ≤ most

/-- The limits of a running program, and how many frames there is room for: “The maximum size of a table is 10,000,000.”, “The maximum size of a 32-bit memory is 65,536 pages (4 GiB).”, “The maximum size of a 64-bit
memory is 262,144 pages (16 GiB).” A memory with addresses of 32 bits never has more than 65,536 pages (`exec/instructions.rst`), so one number is enough for both. -/
def profile (frames : Nat) : Machine.Profile := { Machine.Profile.deterministic with frames := some frames, pages := some 262144, entries := some 10000000 }

end Web.Assembly
