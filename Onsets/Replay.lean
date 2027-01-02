import Lean
import Lean.Replay
open Lean

-- The checker is not imported by proofs.
def sameEntity (a b : ConstantInfo) : Bool :=
  a == b && a.type == b.type && a.levelParams == b.levelParams &&
  a.value? (allowOpaque := true) == b.value? (allowOpaque := true)

def checkEntity (o : Option ConstantInfo) (c : ConstantInfo) : Bool :=
  match o with
  | some d => sameEntity d c
  | none => false

def requireIO (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

abbrev Table := Std.HashMap Name ConstantInfo
abbrev Reach := Std.HashMap Name (Array Name)

def allow : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Build the entire used-constant graph directly from types and bodies, including
   proof terms. Then propagate each axiom back to exactly the reachable roots.
   The visited set per axiom also handles cycles in inductive declarations. -/
def directAxioms (env : Kernel.Environment) (project : Table) : IO Reach := do
  let mut users : Reach := {}
  let mut done : NameSet := {}
  let mut todo := project.keys
  let mut roots : List Name := []
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if done.contains c then continue
    done := done.insert c
    let some ci := env.find? c | throw <| IO.userError s!"unknown dependency {c}"
    if let .axiomInfo _ := ci then
      requireIO (allow.contains c) s!"forbidden dependency {c}"
      roots := c :: roots
    for n in ci.getUsedConstantsAsSet do
      users := users.insert n ((users.getD n #[]).push c)
      if !done.contains n then todo := n :: todo
  let mut reach : Reach := {}
  for a in roots do
    let mut seen : NameSet := {}
    let mut work := [a]
    while !work.isEmpty do
      let c := work.head!
      work := work.tail!
      if seen.contains c then continue
      seen := seen.insert c
      if project.contains c then
        reach := reach.insert c ((reach.getD c #[]).push a)
      for u in users.getD c #[] do
        if !seen.contains u then work := u :: work
  IO.println s!"GRAPH nodes={done.size} axioms={roots.toArray.qsort Name.lt}"
  return reach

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
  requireIO (checkEntity (checked.find? ci.name) ci) s!"copy mismatch {ci.name}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some entry := args.head? | throw <| IO.userError "missing entry"
  let mods := args.tail!.map String.toName
  let mainEnv ← importModules #[{module := entry.toName}] {} 0
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  for name in base.header.moduleNames do
    IO.println s!"BASE {name}"
  requireIO (mods.contains entry.toName && mods.length == mods.eraseDups.length) "entry or module list"
  for m in mods do
    requireIO (!base.header.moduleNames.contains m) s!"module shadow {m}"
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut extra : Array (Name × ConstantInfo) := #[]
  let mut records : Array (Name × ConstantInfo) := #[]
  let mut counts := 0
  let mut found := 0
  for name in mainEnv.header.moduleNames, data in mainEnv.header.moduleData do
    if base.header.moduleNames.contains name then continue
    requireIO (mods.contains name) s!"unexpected module {name}"
    found := found + 1
    requireIO (data.constNames.size == data.constants.size) s!"table length {name}"
    IO.println s!"MODULE {name} {data.constants.size}"
    for n in data.constNames, ci in data.constants do
      requireIO (n == ci.name) s!"name mismatch {n}"
      requireIO (!ci.isUnsafe && !ci.isPartial) s!"replay exclusion {n}"
      requireIO ((base.find? n).isNone) s!"shadowing {n}"
      requireIO (checkEntity (mainEnv.find? n) ci) s!"module data mismatch {n}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {n}"
      if let .opaqueInfo _ := ci then throw <| IO.userError s!"project opaque {n}"
      if let .quotInfo _ := ci then throw <| IO.userError s!"project quotient primitive {n}"
      if project.contains n then
        requireIO (project[n]? == some ci) s!"inconsistent copies {n}"
        requireIO (ci.value? (allowOpaque := true) == (project[n]!).value? (allowOpaque := true))
          s!"different proof bodies {n}"
        extra := extra.push (name,ci)
      else
        project := project.insert n ci
      records := records.push (name,ci)
      counts := counts+1
  requireIO (found == mods.length && project.size + extra.size == counts) "module count mismatch"
  let mut delta := 0
  for (n,_) in mainEnv.constants do
    if (base.find? n).isNone then
      requireIO (project.contains n) s!"unlisted {n}"
      delta := delta + 1
  requireIO (delta == project.size) s!"delta mismatch {delta} {counts}"
  IO.println s!"DELTA {delta}"
  for (n,ci) in project do
    for a in ci.getUsedConstantsAsSet do
      if project.contains a then
        IO.println s!"EDGE {n} {a}"
      else
        requireIO ((base.find? a).isSome) s!"not in base {a}"
  let checked ← base.toKernelEnv.replay project
  let roots ← directAxioms checked project
  for (name,ci) in records do
    let n := ci.name
    let ax := (roots.getD n #[]).qsort Name.lt
    IO.println s!"AX {name} {n} {ax}"
    if let .thmInfo _ := ci then IO.println s!"THM {name} {n} {ax}"
  let mut matchedCount := 0
  for (n,ci) in project do
    requireIO (checkEntity (checked.find? n) ci) s!"post-replay mismatch {n}"
    matchedCount := matchedCount+1
    IO.println s!"REPLAY {n}"
  for (m,ci) in extra do
    verifyCopy base project ci
    IO.println s!"RECHECK {m} {ci.name}"
    matchedCount := matchedCount + 1
  requireIO (matchedCount == counts) "replay count mismatch"
  IO.println s!"PASS modules={found} entries={counts} replayed={matchedCount}"
