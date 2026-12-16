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
  (`MultiSplit).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← localModule `MultiSplit
  let names := (root.imports.map (·.module)).filter isProofModule
  unless names.contains `MultiSplit.Orientation && names.contains `MultiSplit.Theorem do
    throw <| IO.userError "Missing splitting proof"
  let mut other : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut generated := 0
  for name in names.push `MultiSplit do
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
  for n in #[`MultiTotal.Division.signs,
      `MultiTotal.Division.integral,
      `MultiTotal.Division.integral_rows,
      `MultiTotal.Division.dyadic,
      `MultiTotal.Division.weighted_half,
      `MultiTotal.Division.orient_full,
      `MultiTotal.Division.labels_on,
      `MultiTotal.Division.control,
      `MultiTotal.Division.maximal_even,
      `MultiTotal.Division.scales,
      `MultiTotal.Division.internal,
      `MultiTotal.Division.reserve,
      `MultiTotal.Division.halve,
      `MultiTotal.Division.fraction,
      `MultiTotal.Division.ordinary,
      `MultiTotal.Division.vertex_bound,
      `MultiTotal.Division.cell_sparse,
      `MultiTotal.Division.cell_reserve,
      `MultiTotal.Division.repair,
      `MultiTotal.Division.Plan.initial,
      `MultiTotal.Division.Plan.demands,
      `MultiTotal.Division.Plan.choose,
      `MultiTotal.Division.Plan.signed_conclusion,
      `MultiTotal.Division.Plan.joined,
      `MultiTotal.Division.Plan.complement,
      `MultiTotal.Division.Plan.divide,
      `MultiTotal.Division.lemma_14_2] do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay complete."
