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
  (`MultiTransfer).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← localModule `MultiTransfer
  let names := (root.imports.map (·.module)).filter isProofModule
  unless names.contains `MultiTransfer.Result && names.contains `MultiTransfer.Theorem do
    throw <| IO.userError "Missing transfer proof"
  let mut other : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut generated := 0
  for name in names.push `MultiTransfer do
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
  for n in #[`MultiTotal.Walk.Routed.project,
      `MultiTotal.Walk.SingleLaw.insert,
      `MultiTotal.Walk.Mixed.visits,
      `MultiTotal.Walk.Mixed.inserts,
      `MultiTotal.Walk.mix,
      `MultiTotal.Walk.Mixed.select,
      `MultiTotal.Walk.SwitchData.change,
      `MultiTotal.Walk.Mixed.realize,
      `MultiTotal.Walk.transfers,
      `MultiTotal.Walk.Targets.prices,
      `MultiTotal.Stage.Common.start_totals,
      `MultiTotal.Stage.Common.transfers,
      `MultiTotal.Stage.Paths.transfers,
      `MultiTotal.Graph.transfer_choices,
      `MultiTotal.Walk.PathEstimates.row_support,
      `MultiTotal.Holder.roots_incidence,
      `MultiTotal.Holder.path_incidence,
      `MultiTotal.Holder.incidence_checks,
      `MultiTotal.Holder.overlap_checks,
      `MultiTotal.Stage.PathTransfers.local_tests,
      `MultiTotal.Graph.theorem_5_4] do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay complete."
