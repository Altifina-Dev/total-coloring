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
  (`MultiComparison).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← localModule `MultiComparison
  let names := (root.imports.map (·.module)).filter isProofModule
  unless names.contains `MultiComparison.Trace && names.contains `MultiComparison.Theorem do
    throw <| IO.userError "Missing original comparison proof"
  let mut other : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut generated := 0
  for name in names.push `MultiComparison do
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
  for n in #[`MultiTotal.Division.Frame.Trace.used_boundary,
      `MultiTotal.Division.Frame.Trace.cut_le,
      `MultiTotal.Division.Frame.Trace.card,
      `MultiTotal.Division.Frame.Trace.odd,
      `MultiTotal.Division.Frame.Trace.odd_cut,
      `MultiTotal.Division.Frame.Trace.density_cut,
      `MultiTotal.Division.Frame.Trace.Parts.complete,
      `MultiTotal.Division.Frame.Trace.Parts.density,
      `MultiTotal.Division.Frame.Trace.outer_edges,
      `MultiTotal.Division.Frame.Trace.outer_gap,
      `MultiTotal.Division.Frame.outer_union,
      `MultiTotal.Division.Frame.regular_gap,
      `MultiTotal.Division.Frame.padding_sparse,
      `MultiTotal.Division.Frame.Ground.assigned_bound,
      `MultiTotal.Division.Frame.Ground.original_cap,
      `MultiTotal.Division.Frame.Ground.low_links,
      `MultiTotal.Division.Frame.Geometry.original,
      `MultiTotal.Division.Frame.Geometry.of_index,
      `MultiTotal.Division.Frame.Layout.ground,
      `MultiTotal.Division.Frame.Layout.inputs,
      `MultiTotal.Division.Frame.budget_threshold,
      `MultiTotal.Division.Frame.basic_threshold,
      `MultiTotal.Division.Frame.Parameters.scale,
      `MultiTotal.Division.Frame.Layout.preliminary,
      `MultiTotal.Division.Frame.Layout.stage] do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay complete."
