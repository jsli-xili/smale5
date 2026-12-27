import Lean

/-!
Report syntactic dependencies of selected declarations in compiled proof terms.
Trace the local and proof B libraries, stopping at Lean and Mathlib imports.
A shorter list does not imply that the other source imports can be removed.
-/
open Lean

def selected (mod : Name) : Bool :=
  ["Smale5", "P", "Q", "Statements"].any
    (fun s => s.toName.isPrefixOf mod)

def report (env : Environment) (root : Name) : IO Unit := do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut mods : NameSet := {}
  let mut total := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n
      | throw <| IO.userError s!"Cannot locate declaration {n}"
    let m := env.header.moduleNames[idx.toNat]!
    if !selected m then continue
    let some ci := env.checked.get.find? n
      | throw <| IO.userError s!"Missing constant {n}"
    mods := mods.insert m
    total := total + 1
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  if total == 0 then throw <| IO.userError s!"No matching dependencies for {root}"
  let names := (mods.toList.map Name.toString).mergeSort
  let external := names.filter (fun m => !m.startsWith "Smale5")
  IO.println <| Json.compress <| Json.mkObj [
    ("declaration", toJson root.toString), ("projectAndVendorConstants", toJson total),
    ("vendorModules", toJson external.length), ("modules", toJson names)]

def main (args : List String) : IO Unit := do
  let mod :: first :: rest := args
    | throw <| IO.userError "Expected a compiled module and at least one declaration"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {}
  for name in first :: rest do report env name.toName
