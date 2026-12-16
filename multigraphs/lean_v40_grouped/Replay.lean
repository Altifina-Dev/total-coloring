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
  (`MultiGrouped).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← localModule `MultiGrouped
  let names := (root.imports.map (·.module)).filter isProofModule
  unless names.contains `MultiGrouped.Pack && names.contains `MultiGrouped.Theorem do
    throw <| IO.userError "Missing grouped proof"
  let mut other : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut generated := 0
  for name in names.push `MultiGrouped do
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
  for n in #[`MultiTotal.Graph.pack_names,
      `MultiTotal.Graph.labels,
      `MultiTotal.Graph.padHost_mult,
      `MultiTotal.Graph.fixed_padHost,
      `MultiTotal.Graph.activePad_card,
      `MultiTotal.Graph.activePad_full,
      `MultiTotal.Graph.Grouping.signed,
      `MultiTotal.Graph.Grouping.packing,
      `MultiTotal.Graph.Packing.distinct,
      `MultiTotal.Graph.push_deg,
      `MultiTotal.Graph.push_bundle_le,
      `MultiTotal.Graph.Support.no_loop,
      `MultiTotal.Graph.Support.regular,
      `MultiTotal.Graph.Support.mult,
      `MultiTotal.Graph.Support.rep_degree,
      `MultiTotal.Graph.Support.total,
      `MultiTotal.Graph.Support.signed,
      `MultiTotal.Graph.Grouping.prepare,
      `MultiTotal.Graph.Grouping.padding,
      `MultiTotal.Graph.classes,
      `MultiTotal.Graph.Setup.legal,
      `MultiTotal.Graph.Setup.original_body,
      `MultiTotal.Graph.Setup.cover,
      `MultiTotal.Graph.Setup.layout,
      `MultiTotal.Graph.build_layout,
      `MultiTotal.Graph.Extraction.group_body,
      `MultiTotal.Graph.Extraction.group_size,
      `MultiTotal.Graph.Extraction.group_weight,
      `MultiTotal.Graph.Extraction.pad_point,
      `MultiTotal.Graph.Extraction.grouped_host,
      `MultiTotal.Division.Sites.plan] do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay complete."
