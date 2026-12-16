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
  (`MultiType).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← localModule `MultiType
  let names := (root.imports.map (·.module)).filter isProofModule
  unless names.contains `MultiType.Designate && names.contains `MultiType.Theorem do
    throw <| IO.userError "Missing type construction"
  let mut other : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut generated := 0
  for name in names.push `MultiType do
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
  for n in #[`MultiTotal.Ordinary.cycle_plan,
      `MultiTotal.Slots.short_apply,
      `MultiTotal.Slots.short_order,
      `MultiTotal.Slots.paired_pairs,
      `MultiTotal.Slots.ordinary_pairs,
      `MultiTotal.Slots.short,
      `MultiTotal.Typed.large_pairs,
      `MultiTotal.Typed.rich,
      `MultiTotal.Typed.large_labels,
      `MultiTotal.Typed.large,
      `MultiTotal.Typed.ordinary,
      `MultiTotal.Typed.designate,
      `MultiTotal.Typed.Designation.unused_totals,
      `MultiTotal.Typed.Designation.balance,
      `MultiTotal.Typed.pair_labels,
      `MultiTotal.Typed.pair_unused,
      `MultiTotal.Typed.trade_limit,
      `MultiTotal.Typed.price,
      `MultiTotal.Typed.fit,
      `MultiTotal.Typed.bipartite,
      `MultiTotal.Typed.coefficients,
      `MultiTotal.Typed.size_eventually,
      `MultiTotal.Typed.step,
      `MultiTotal.Typed.sequence,
      `MultiTotal.Graph.Extraction.typed_geometry,
      `MultiTotal.Graph.Extraction.typed_degree,
      `MultiTotal.Graph.Extraction.area_step,
      `MultiTotal.Graph.Extraction.all_colors,
      `MultiTotal.Graph.theorem_5_8] do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay complete."
