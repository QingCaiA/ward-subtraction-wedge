import Lean
open Lean

-- Offline only. Use trusted local build objects matching the Lean version.
-- Read proof values only. Follow auxiliaries owned by the caller, never other lemmas.
def main (args : List String) : IO Unit := do
  for file in args do
    let (mod, _) ← readModuleData file
    let mut bodies : Std.HashMap Name Expr := {}
    for c in mod.constants do
      if let some v := c.value? (allowOpaque := true) then
        bodies := bodies.insert c.name v
    for c in mod.constants do
      let .thmInfo thm := c | continue
      let mut seen : NameSet := {}
      let mut todo := thm.value.getUsedConstants.toList
      let mut refs := #[]
      while !todo.isEmpty do
        let n := todo.head!
        todo := todo.tail!
        if seen.contains n then continue
        seen := seen.insert n
        refs := refs.push n.toString
        if thm.name.isPrefixOf n then
          if let some v := bodies[n]? then
            todo := v.getUsedConstants.toList ++ todo
      IO.println (toJson (file, thm.name.toString, refs)).compress
