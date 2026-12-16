import Lean.CoreM
import Lean.Replay

/-! Replay all local constants against a kernel environment containing
the imported projects. Adapted from lean_v40/Replay.lean. -/

open Lean

def localModule (name : Name) : IO ModuleData := do
  let file ← findOLean name
  let parts ← readModuleDataParts #[file]
  if h : parts.size = 0 then throw <| IO.userError s!"Empty module {name}" else
  let data := parts[0].1
  if data.isModule then throw <| IO.userError s!"Expected a single-part object for {name}"
  return data

def isProofModule (n : Name) : Bool :=
  (`MultiWalk).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← localModule `MultiWalk
  let names := (root.imports.map (·.module)).filter isProofModule
  unless names.contains `MultiWalk.PaperCut && names.contains `MultiWalk.Spread do
    throw <| IO.userError "Missing protection proof"
  let mut other : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut generated := 0
  for name in names.push `MultiWalk do
    let m ← localModule name
    for i in m.imports do
      if isProofModule i.module then
        unless names.contains i.module do throw <| IO.userError s!"Missing {i.module}"
      else if !other.any (fun j => j.module == i.module) then
        other := other.push i
    for c in m.constants do
      if c.isAxiom then throw <| IO.userError s!"Local axiom {c.name}"
      if c.isUnsafe || c.isPartial then
        generated := generated + 1
        IO.println s!"Excluded non-theorem {c.name} from {name}. Unsafe {c.isUnsafe}, partial {c.isPartial}."
        if c.isTheorem then throw <| IO.userError s!"Unsafe theorem {c.name}"
      if let some prev := cs[c.name]? then
        unless prev.isTheorem && c.isTheorem && prev.type == c.type do
          throw <| IO.userError s!"Duplicate {c.name}"
      else
        if c.isTheorem then theorems := theorems + 1
        cs := cs.insert c.name c
  IO.println s!"{names.size} local modules plus root. {other.size} direct external imports."
  IO.println s!"{cs.size} local constants. {theorems} theorems. {generated} partial or unsafe non-theorems."
  let base ← importModules other {} 0
  for name in base.header.moduleNames do
    if isProofModule name then throw <| IO.userError s!"Unexpected import {name}"
  let env ← base.toKernelEnv.replay cs
  for (n, ci) in cs.toList do
    if !ci.isUnsafe && !ci.isPartial then
      let some result := env.find? n | throw <| IO.userError s!"Missing {n}"
      unless result.type == ci.type do throw <| IO.userError s!"Different type for {n}"
  for n in #[`MultiTotal.Walk.shortcut_round,
      `MultiTotal.Walk.actual_cut,
      `MultiTotal.Walk.first_transfer,
      `MultiTotal.Walk.CutData.no_small,
      `MultiTotal.Walk.paper_cut,
      `MultiTotal.Walk.level,
      `MultiTotal.Walk.paper_level,
      `MultiTotal.Walk.light,
      `MultiTotal.Walk.paper_return,
      `MultiTotal.Walk.return_of_cut_data,
      `MultiTotal.Walk.flow_lemma,
      `MultiTotal.Walk.thin_flow_lemma,
      `MultiTotal.Walk.paper_flow,
      `MultiTotal.Walk.balance_test,
      `MultiTotal.Walk.missed_energy,
      `MultiTotal.Walk.missed_count,
      `MultiTotal.Walk.one_step,
      `MultiTotal.Stage.spread_early,
      `MultiTotal.Walk.namedStep_sum,
      `MultiTotal.Walk.route_product,
      `MultiTotal.Walk.namedWeight_sum,
      `MultiTotal.Walk.refine_alloc,
      `MultiTotal.Walk.named_flow] do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay complete."
