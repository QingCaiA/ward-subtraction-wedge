import Lean
import Lean.Replay
open Lean

def requireIO (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

def axSet (env : Environment) (start : Name) : IO (Array Name) := do
  let mut done : NameSet := {}
  let mut todo := [start]
  let mut axioms := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if done.contains c then continue
    done := done.insert c
    let some ci := env.find? c | throw <| IO.userError s!"unknown dependency {c}"
    requireIO (!ci.isUnsafe && !ci.isPartial) s!"unsafe dependency {c} via {start}"
    if let .axiomInfo _ := ci then
      requireIO ([`propext,`Classical.choice,`Quot.sound].contains c) s!"axiom {c} via {start}"
      axioms := axioms.push c
    for n in ci.getUsedConstantsAsSet do
      if !done.contains n then todo := n :: todo
  return axioms.qsort Name.quickLt

def verifyCopy (base : Environment) (project : Std.HashMap Name ConstantInfo)
    (ci : ConstantInfo) : IO Unit := do
  let mut haveMap : Std.HashMap Name ConstantInfo := {}
  let mut pending := [ci.name]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if haveMap.contains n || (base.find? n).isSome then continue
    let some x := project[n]? | throw <| IO.userError s!"dependency absent {n}"
    let y := if n == ci.name then ci else x
    haveMap := haveMap.insert n y
    for a in y.getUsedConstantsAsSet do
      pending := a :: pending
  let checked ← base.toKernelEnv.replay haveMap
  let some copy := checked.find? ci.name | throw <| IO.userError s!"copy absent {ci.name}"
  requireIO (copy == ci && copy.type == ci.type && copy.value? (allowOpaque := true) == ci.value? (allowOpaque := true)) s!"copy mismatch {ci.name}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some entry := args.head? | throw <| IO.userError "missing entry"
  let mods := args.tail!.map String.toName
  requireIO (entry == "OriginMain" && mods.getLast? == some entry.toName) "root name"
  let mainEnv ← importModules #[{module := entry.toName}] {} 0
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut extra : Array (Name × ConstantInfo) := #[]
  let mut counts := 0
  let mut found := 0
  for name in mainEnv.header.moduleNames, data in mainEnv.header.moduleData do
    if base.header.moduleNames.contains name then continue
    requireIO (mods.contains name) s!"unexpected module {name}"
    found := found + 1
    requireIO (data.constNames.size == data.constants.size) s!"table length {name}"
    IO.println s!"MODULE {name} {data.constants.size}"
    for n in data.constNames, ci in data.constants, idx in [:data.constants.size] do
      IO.println s!"SLOT {name} {idx} {n}"
      requireIO (n == ci.name) s!"name mismatch {n}"
      requireIO (!ci.isUnsafe && !ci.isPartial) s!"replay exclusion {n}"
      requireIO ((base.find? n).isNone) s!"shadowing {n}"
      requireIO ((mainEnv.find? n) == some ci) s!"module data mismatch {n}"
      if project.contains n then
        requireIO (project[n]? == some ci && (project[n]!).type == ci.type) s!"inconsistent copies {n}"
        requireIO (ci.value? (allowOpaque := true) == (project[n]!).value? (allowOpaque := true))
          s!"different proof bodies {n}"
        extra := extra.push (name,ci)
      else
        project := project.insert n ci
      let ax ← axSet mainEnv n
      IO.println s!"AX {name} {n} {ax}"
      if let .thmInfo _ := ci then IO.println s!"THM {name} {n} {ax}"
      counts := counts+1
  requireIO (found == mods.length && project.size + extra.size == counts) "module count mismatch"
  let mut delta := 0
  for (n,_) in mainEnv.constants do
    if (base.find? n).isNone then
      requireIO (project.contains n) s!"unlisted {n}"
      delta := delta + 1
  requireIO (delta == project.size) s!"delta mismatch {delta} {counts}"
  IO.println s!"DELTA {delta}"
  let mut checked := base.toKernelEnv
  let mut matchedCount := 0
  for name in mods do
    let some idx := mainEnv.header.moduleNames.idxOf? name | throw <| IO.userError "missing batch"
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in mainEnv.header.moduleData[idx]!.constants do
      let n := ci.name
      if let some prev := checked.find? n then
        requireIO (prev == ci && prev.type == ci.type && prev.value? (allowOpaque := true) == ci.value? (allowOpaque := true)) s!"duplicate {n}"
        verifyCopy base project ci
        IO.println s!"RECHECK {name} {n}"
      else
        requireIO (!batch.contains n) s!"duplicate within {name}"
        batch := batch.insert n ci
    checked ← checked.replay batch
    for (n,ci) in batch do
      let some got := checked.find? n | throw <| IO.userError "missing result"
      requireIO (got == ci && got.type == ci.type && got.value? (allowOpaque := true) == ci.value? (allowOpaque := true)) s!"proof mismatch {n}"
      matchedCount := matchedCount + 1
      IO.println s!"REPLAY {n}"
    IO.println s!"BATCH {name} {batch.size}"
  for (n,ci) in project do
    let some got := checked.find? n | throw <| IO.userError "missing result"
    requireIO (got == ci && got.type == ci.type && got.value? (allowOpaque := true) == ci.value? (allowOpaque := true)) s!"final mismatch {n}"
  requireIO (matchedCount == project.size && matchedCount + extra.size == counts) "not all checked"
  for n in [`Wedge.Ripple.givenFamily,`Wedge.Ripple.scaled,`Wedge.Residue.reduction,`Wedge.Residue.half,`Wedge.Residue.order,`Wedge.Residue.allInputs,`Wedge.Circuit.withPhases,`Wedge.Strands.commonSlope,`Wedge.Strands.game,`Wedge.Strands.ordinary,`Wedge.Strands.excludeHalf,`Wedge.Tiling.mass,
    `Wedge.Circuit.decomposition,
    `Wedge.Circuit.fourTurns,
    `Wedge.Circuit.color_iff,
    `Wedge.Circuit.margins,
    `Wedge.Circuit.uniform,
    `Wedge.Circuit.least,
    `Wedge.Circuit.oddLower,
    `Wedge.Circuit.oddOuter,
    `Wedge.Circuit.excludeB,
    `Wedge.Circuit.evenWidth,
    `Wedge.Circuit.wholeZone,
    `Wedge.Circuit.scaledZone,
    `Wedge.Circuit.noHalf,
    `Wedge.Circuit.half,
    `Wedge.Circuit.game,
    `Wedge.Circuit.checked53,
    `Wedge.Circuit.checked65,
    `Wedge.Circuit.checked75,
    `Wedge.Circuit.noAnchor] do
    requireIO ((checked.find? n).isSome) s!"missing root theorem {n}"
  IO.println s!"PASS kernel replay: {found} modules, {counts} entries, {matchedCount} unique"
