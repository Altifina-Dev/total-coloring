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
  (`MultiFixedColor).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← localModule `MultiFixedColor
  let names := (root.imports.map (·.module)).filter isProofModule
  unless names.contains `MultiFixedColor.Paper && names.contains `MultiFixedColor.Theorem do
    throw <| IO.userError "Missing fixed coloring proof"
  let mut other : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut generated := 0
  for name in names.push `MultiFixedColor do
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
  for n in #[`MultiTotal.FixedColor.typed,
      `MultiTotal.FixedColor.typed_scales,
      `MultiTotal.FixedColor.ordinary,
      `MultiTotal.FixedColor.paired,
      `MultiTotal.FixedColor.bipartite,
      `MultiTotal.FixedColor.place,
      `MultiTotal.FixedColor.rows,
      `MultiTotal.FixedColor.restrict,
      `MultiTotal.FixedColor.row_scales,
      `MultiTotal.FixedColor.coefficients,
      `MultiTotal.FixedColor.choices,
      `MultiTotal.FixedColor.inputs,
      `MultiTotal.FixedColor.terms,
      `MultiTotal.Graph.Extraction.fixed_exclusions,
      `MultiTotal.Graph.Extraction.fixed_colors,
      `MultiTotal.Graph.Extraction.fixed_ordinary_plan,
      `MultiTotal.Graph.Extraction.fixed_paired_plan,
      `MultiTotal.Graph.Extraction.fixed_placed_rows,
      `MultiTotal.Graph.Extraction.fixed_choose_vertices,
      `MultiTotal.Graph.Extraction.fixed_fill_targets,
      `MultiTotal.Graph.Extraction.fixed_target_colors,
      `MultiTotal.Graph.Extraction.fixed_area_step,
      `MultiTotal.Graph.Extraction.fixed_all_colors,
      `MultiTotal.Graph.Extraction.fixed_assembly,
      `MultiTotal.Graph.Extraction.fixed_assemble,
      `MultiTotal.Graph.Extraction.finish_fixed,
      `MultiTotal.Linked.Data.pattern_iff,
      `MultiTotal.Linked.Data.all_patterns_iff,
      `MultiTotal.fixed_regular,
      `MultiTotal.theorem_1_6,
      `MultiTotal.main_results] do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay complete."
