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
  requireIO (checked.find? ci.name == some ci) s!"copy mismatch {ci.name}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some entry := args.head? | throw <| IO.userError "missing entry"
  let mods := args.tail!.map String.toName
  requireIO (entry == "FiveCheck" && mods.getLast? == some entry.toName) "root name"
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
        requireIO (project[n]? == some ci) s!"inconsistent copies {n}"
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
  let checked ← base.toKernelEnv.replay project
  let mut matchedCount := 0
  for (n,ci) in project do
    requireIO (checked.find? n == some ci) s!"post-replay mismatch {n}"
    matchedCount := matchedCount+1
    IO.println s!"REPLAY {n}"
  for (m,ci) in extra do
    verifyCopy base project ci
    IO.println s!"RECHECK {m} {ci.name}"
    matchedCount := matchedCount + 1
  requireIO (matchedCount == counts) "replay count mismatch"
  for n in [`Wedge.normalSG,
      `Wedge.allInputs,
      `Wedge.Play.noRect,
      `Wedge.Lift.X.phase,
      `Wedge.Lift.X.live,
      `Wedge.Lift.Solid.period,
      `Wedge.Lift.Solid.allTail,
      `Wedge.Lift.Merge.Dir.pos,
      `Wedge.Lift.Merge.Dir.edge,
      `Wedge.Lift.Merge.Dir.step,
      `Wedge.Lift.Merge.wt_unit,
      `Wedge.Lift.Merge.fromEdge,
      `Wedge.Lift.Merge.remaining,
      `Wedge.Lift.Merge.Trio.swap,
      `Wedge.Lift.Merge.Trio.rot,
      `Wedge.Lift.Merge.Trio.all,
      `Wedge.Lift.Merge.Trio.force,
      `Wedge.Lift.Merge.Dir.ex,
      `Wedge.Lift.Merge.stepByLoss,
      `Wedge.Lift.Merge.lossByStep,
      `Wedge.Lift.Merge.crossPair,
      `Wedge.Lift.Merge.twoParents,
      `Wedge.Lift.Merge.straight,
      `Wedge.Lift.Merge.Good.back,
      `Wedge.Lift.Merge.Good.next,
      `Wedge.Lift.Merge.Good.anyNext,
      `Wedge.Lift.Merge.Leads.tail,
      `Wedge.Lift.Merge.extendToRoot,
      `Wedge.Lift.Merge.fromLive,
      `Wedge.Lift.Merge.lateUntil,
      `Wedge.Lift.Merge.Good.turnAlong,
      `Wedge.Lift.Merge.stopCase,
      `Wedge.Lift.Merge.parallel,
      `Wedge.Lift.Merge.detour,
      `Wedge.Lift.Merge.direct,
      `Wedge.Lift.Merge.converge,
      `Wedge.Lift.Merge.forcedDirection,
      `Wedge.Lift.Merge.joinGood,
      `Wedge.Lift.Merge.inductionStep,
      `Wedge.Lift.Merge.noSplit,
      `Wedge.Lift.Merge.connected,
      `Wedge.Lift.Merge.alwaysFollow,
      `Wedge.Lift.twoSolid,
      `Wedge.Lift.doubleHit,
      `Wedge.Lift.branches,
      `Wedge.Lift.multipleGcd,
      `Wedge.Lift.ordinary,
      `Wedge.Lift.Merge.forwardPair,
      `Wedge.Lift.Merge.followStep,
      `Wedge.Lift.Merge.anyCut,
      `Wedge.Lift.Merge.anyAhead,
      `Wedge.Lift.Merge.earlyStraight,
      `Wedge.Lift.Merge.Dir.le,
      `Wedge.Lift.Merge.Near.flip,
      `Wedge.Lift.Merge.Hit.good,
      `Wedge.Lift.Merge.Hit.limit,
      `Wedge.Lift.Merge.Good.bounded,
      `Wedge.Lift.Merge.Hit.root,
      `Wedge.Lift.Merge.ofSlice,
      `Wedge.Lift.Merge.narrowGeom,
      `Wedge.Lift.Merge.twoWide,
      `Wedge.Lift.Merge.width,
      `Wedge.Lift.Merge.radMin,
      `Wedge.Lift.Merge.bendDist,
      `Wedge.Lift.Merge.directWindow,
      `Wedge.Lift.Merge.finishWindow,
      `Wedge.Lift.Merge.parallelWindow,
      `Wedge.Lift.Merge.earlyWindow,
      `Wedge.Lift.Merge.oneLate,
      `Wedge.Lift.Merge.prefer,
      `Wedge.Lift.Merge.closeChildren,
      `Wedge.Lift.Merge.Hit.inSlice,
      `Wedge.Lift.Merge.Hit.late,
      `Wedge.Lift.Merge.monoWindow,
      `Wedge.Lift.Merge.atRoot,
      `Wedge.Lift.Merge.allWindows,
      `Wedge.Lift.Merge.allPairSizes,
      `Wedge.Lift.Merge.crossedTurn,
      `Wedge.Lift.Merge.parallelLast,
      `Wedge.Lift.Merge.finishTwo,
      `Wedge.Lift.Merge.parallelTwo,
      `Wedge.Lift.Merge.earlyTwo,
      `Wedge.Lift.Merge.closeTwo,
      `Wedge.Lift.Merge.Hit.lateTwo,
      `Wedge.Lift.Merge.monoTwo,
      `Wedge.Lift.Merge.localTwo,
      `Wedge.Lift.windowUniform,
      `Wedge.Lift.windowsF,
      `Wedge.Lift.periodByWindow,
      `Wedge.Lift.X.counts,
      `Wedge.Lift.zeroAB,
      `Wedge.Lift.firstAB,
      `Wedge.Lift.retainedUnique,
      `Wedge.Lift.mainResult,
      `Wedge.branchCoverage,
      `Wedge.gcdSieve,
      `Wedge.finiteClassification,
      `Wedge.dividesAB,
      `Wedge.Lift.Merge.View.DirMin,
      `Wedge.Lift.Merge.View.diffZ,
      `Wedge.Lift.Merge.View.side.symm,
      `Wedge.Lift.Merge.View.side.compare,
      `Wedge.Lift.Merge.View.diff.winner,
      `Wedge.Lift.Merge.View.exclude,
      `Wedge.Lift.Merge.View.changeSide,
      `Wedge.Lift.Merge.View.child,
      `Wedge.Lift.Merge.View.sideZ,
      `Wedge.Lift.Merge.View.predecessor,
      `Wedge.Lift.Merge.flipEdge,
      `Wedge.Lift.Merge.fillCross,
      `Wedge.Lift.Merge.fillFork,
      `Wedge.Lift.Merge.onlyMiddle,
      `Wedge.Lift.Merge.ToGoal.nextStep,
      `Wedge.Lift.Merge.toOrigin,
      `Wedge.Lift.Merge.throughSide,
      `Wedge.Lift.Merge.acrossSide,
      `Wedge.Lift.Merge.carrySide,
      `Wedge.Lift.Merge.goalBase,
      `Wedge.Lift.Merge.sideBase,
      `Wedge.Lift.Merge.carry,
      `Wedge.Lift.Merge.turnOrMiddle,
      `Wedge.Lift.Merge.sharedStep,
      `Wedge.Lift.Merge.sharedLate,
      `Wedge.Lift.Merge.commonGoal,
      `Wedge.Lift.Merge.pullGoal,
      `Wedge.Lift.Merge.forwardLock,
      `Wedge.Lift.Merge.forwardFork,
      `Wedge.Lift.Merge.previousStep,
      `Wedge.Lift.Merge.spreadThird,
      `Wedge.Lift.Merge.spreadAll,
      `Wedge.Lift.Merge.tailResidue,
      `Wedge.Lift.Merge.plusMod,
      `Wedge.Lift.Merge.pcPer,
      `Wedge.Lift.Merge.pcFirst,
      `Wedge.Lift.Merge.pcSecond,
      `Wedge.Lift.Merge.pcGoal,
      `Wedge.Lift.Merge.uniquePair,
      `Wedge.Lift.Merge.translatePair,
      `Wedge.Lift.Merge.forceShift,
      `Wedge.Lift.Merge.shiftGroup,
      `Wedge.Lift.Merge.singleValue,
      `Wedge.Lift.Merge.noOutlet,
      `Wedge.Single.setup,
      `Wedge.Single.three,
      `Wedge.Lift.Merge.cap,
      `Wedge.Lift.Merge.residueOrigin,
      `Wedge.Lift.Merge.translateTrap,
      `Wedge.Lift.Merge.boundTrap,
      `Wedge.Lift.Merge.lagPeriod,
      `Wedge.Lift.Merge.delayBound,
      `Wedge.Single.Only.per,
      `Wedge.Single.Only.swap,
      `Wedge.Single.Only.noColumn,
      `Wedge.Single.Red.gap,
      `Wedge.Single.Blue.gap,
      `Wedge.Single.Only.both,
      `Wedge.Single.meeting,
      `Wedge.Stretch.ScaleMap.mono,
      `Wedge.Stretch.ScaleMap.locate,
      `Wedge.Stretch.lastChange,
      `Wedge.Stretch.optionValue,
      `Wedge.Stretch.sgBlocks,
      `Wedge.Stretch.lossBlocks,
      `Wedge.Stretch.lossFit,
      `Wedge.Stretch.Blocks.atBase,
      `Wedge.Stretch.Blocks.prev,
      `Wedge.Stretch.Blocks.atChange,
      `Wedge.Stretch.Blocks.only,
      `Wedge.Stretch.Blocks.transport,
      `Wedge.Stretch.exactFrom,
      `Wedge.Stretch.Seed.certify,
      `Wedge.Stretch.Riser.per,
      `Wedge.Stretch.Riser.mono,
      `Wedge.Stretch.Riser.fit,
      `Wedge.Stretch.expand,
      `Wedge.Stretch.Seed.edgeSpec,
      `Wedge.Stretch.Seed.lockSpec,
      `Wedge.Stretch.Seed.arrowSpec,
      `Wedge.Stretch.Seed.soloSpec,
      `Wedge.Stretch.carryLock,
      `Wedge.Stretch.carryArrow,
      `Wedge.Stretch.arrowShift,
      `Wedge.Stretch.soloMinimum,
      `Wedge.Stretch.carrySolo,
      `Wedge.Stretch.lockMinimum,
      `Wedge.Stretch.lifted,
      `Wedge.Stretch.zoneTest,
      `Wedge.Stretch.underTwo,
      `Wedge.Stretch.named,
      `Wedge.Stretch.AreaA.checks,
      `Wedge.Stretch.AreaA.localSign,
      `Wedge.Stretch.AreaA.family,
      `Wedge.Stretch.AreaH.checks,
      `Wedge.Stretch.AreaH.localSign,
      `Wedge.Stretch.AreaH.family,
      `Wedge.Stretch.AreaB.checks,
      `Wedge.Stretch.AreaB.localSign,
      `Wedge.Stretch.AreaB.family,
      `Wedge.Stretch.StripA.checks,
      `Wedge.Stretch.StripA.localSign,
      `Wedge.Stretch.StripA.family,
      `Wedge.Stretch.StripH.checks,
      `Wedge.Stretch.StripH.localSign,
      `Wedge.Stretch.StripH.family,
      `Wedge.Stretch.StripB.checks,
      `Wedge.Stretch.StripB.localSign,
      `Wedge.Stretch.StripB.family,
      `Wedge.Stretch.AreaH2.checks,
      `Wedge.Stretch.AreaH2.localSign,
      `Wedge.Stretch.AreaH2.family,
      `Wedge.Stretch.concrete,
      `Wedge.Single.Only.existsContact,
      `Wedge.Single.contactPer,
      `Wedge.Single.isolate,
      `Wedge.Single.getOnly,
      `Wedge.Single.quantitative,
      `Wedge.Single.ratio,
      `Wedge.Single.singleHit,
      `Wedge.Single.gcdOnDomain,
      `Wedge.Single.main,
      `Wedge.Single.ordinary,
      `Wedge.Single.redLink,
      `Wedge.Single.moveRed,
      `Wedge.Single.turnAtSum,
      `Wedge.Single.residuesDistinct,
      `Wedge.Single.redMod,
      `Wedge.Single.residualContacts,
      `Wedge.Single.SoloCase.swap,
      `Wedge.Single.dirDiv,
      `Wedge.Single.SoloCase.contactSize,
      `Wedge.Single.SoloCase.margin,
      `Wedge.Single.SoloCase.strictSize,
      `Wedge.Single.basicSize,
      `Wedge.Single.toSolo,
      `Wedge.Play.middleInt,
      `Wedge.Play.middleBack,
      `Wedge.Play.middlePhase,
      `Wedge.Play.middleHole,
      `Wedge.Play.tailFour,
      `Wedge.Play.nextFour,
      `Wedge.Play.shortArc,
      `Wedge.Play.forcesH,
      `Wedge.Lift.Merge.Refine.crossedTurn,
      `Wedge.Lift.Merge.Refine.parallelLast,
      `Wedge.Lift.Merge.Refine.parallelTwo,
      `Wedge.Lift.Merge.Refine.earlyTwo,
      `Wedge.Lift.Merge.Refine.closeTwo,
      `Wedge.Lift.Merge.Refine.monoTwo,
      `Wedge.Lift.Merge.Refine.localTwo,
      `Wedge.Lift.Merge.Refine.obstructed,
      `Wedge.Lift.Merge.Refine.pairLoss,
      `Wedge.Lift.Merge.Refine.sameLoss,
      `Wedge.Lift.Merge.Refine.twin,
      `Wedge.Lift.Merge.Refine.stripe,
      `Wedge.Lift.Merge.Refine.thirdFault,
      `Wedge.Lift.Merge.Refine.localize,
      `Wedge.Lift.Merge.Refine.windows,
      `Wedge.Param.baseLarge,
      `Wedge.Param.atStart,
      `Wedge.Param.repeats,
      `Wedge.Param.lastStrip,
      `Wedge.Param.stripA,
      `Wedge.Param.stripB,
      `Wedge.Param.stripC,
      `Wedge.Param.beforeBase,
      `Wedge.Param.notchLinks,
      `Wedge.Param.blinkSpec,
      `Wedge.Param.afterStart,
      `Wedge.Param.firstBlink,
      `Wedge.Param.secondBlink,
      `Wedge.Param.thirdBlink,
      `Wedge.Param.cutStep,
      `Wedge.Param.cutSource,
      `Wedge.Param.scales,
      `Wedge.Param.slotSpec,
      `Wedge.Param.slotUnique,
      `Wedge.Param.lateCapacity,
      `Wedge.Single.offsetTrap,
      `Wedge.Single.shortWidth,
      `Wedge.Single.necessary,
      `Wedge.Single.onBranch,
      `Wedge.Five.byTriple,
      `Wedge.Five.onSafe,
      `Wedge.Five.onNarrow,
      `Wedge.Five.atWindow,
      `Wedge.Five.main,
      `Wedge.Five.ordinary,
      `Wedge.Five.clearWindows,
      `Wedge.Five.scaledOne,
      `Wedge.Five.sizeChecked,
      `Wedge.Five.checked] do
    requireIO ((checked.find? n).isSome) s!"missing root theorem {n}"
  IO.println s!"ROOT PASS {entry}"
  IO.println s!"PASS modules={found} entries={counts} replayed={matchedCount}"

