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
  (`MultiRestore).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← localModule `MultiRestore
  let names := (root.imports.map (·.module)).filter isProofModule
  unless names.contains `MultiRestore.Levels && names.contains `MultiRestore.Full do
    throw <| IO.userError "Missing restoration proof"
  let mut other : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut generated := 0
  for name in names.push `MultiRestore do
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
  for n in #[`MultiTotal.Restore.directed,
      `MultiTotal.Restore.can_choose,
      `MultiTotal.Restore.level_sum,
      `MultiTotal.Restore.level_total,
      `MultiTotal.Restore.chunks_bound,
      `MultiTotal.Restore.pieces_bound,
      `MultiTotal.Restore.tests_load,
      `MultiTotal.Restore.tests_mean,
      `MultiTotal.Restore.rate_limit,
      `MultiTotal.Restore.scalar_threshold,
      `MultiTotal.Restore.family,
      `MultiTotal.Restore.eligible,
      `MultiTotal.Restore.group_volume,
      `MultiTotal.Restore.group_card,
      `MultiTotal.Restore.residual,
      `MultiTotal.Restore.need_sum,
      `MultiTotal.Restore.selection_demand,
      `MultiTotal.Restore.regular_mean,
      `MultiTotal.Restore.aggregate_mean,
      `MultiTotal.Restore.point_mean,
      `MultiTotal.Restore.common_cap,
      `MultiTotal.Restore.install,
      `MultiTotal.Restore.erased_regular,
      `MultiTotal.Restore.erased_total,
      `MultiTotal.Restore.choose,
      `MultiTotal.Restore.Chosen.incoming_bound,
      `MultiTotal.Restore.delete_after_stage,
      `MultiTotal.Restore.full_stage] do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay complete."
