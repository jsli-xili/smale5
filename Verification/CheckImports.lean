import Lean.Elab.Import

/- Read a list of source paths from stdin and report the actual imports of each file. -/
open Lean

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let path := (← input.getLine).trimAscii.toString
    if path.isEmpty then break
    let (deps, _, msgs) ← Elab.parseImports (← IO.FS.readFile path) (some path)
    if msgs.hasErrors then throw <| IO.userError s!"Malformed header in {path}"
    IO.println <| String.intercalate " " (deps.toList.map (·.module.toString))
