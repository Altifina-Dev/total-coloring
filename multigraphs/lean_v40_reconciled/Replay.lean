import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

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
  (`MultiReconcile).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← localModule `MultiReconcile
  let names := (root.imports.map (·.module)).filter isProofModule
  unless names.contains `MultiReconcile.Paper && names.contains `MultiReconcile.Two do
    throw <| IO.userError "Missing reconciled proof"
  let mut other : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut generated := 0
  for name in names.push `MultiReconcile do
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
  for n in #[`MultiTotal.Linked.Data.lemma_2_8,
      `MultiTotal.Graph.protected_options,
      `MultiTotal.Graph.shore_host,
      `MultiTotal.Stage.ShoreSplit.initial,
      `MultiTotal.Stage.Remaining.outside_ten,
      `MultiTotal.Stage.Joint.lemma_11_1_ten,
      `MultiTotal.Graph.lemma_11_1_reconciled,
      `MultiTotal.Graph.theorem_5_6_reconciled,
      `MultiTotal.Graph.theorem_5_7_reconciled,
      `MultiTotal.Graph.theorem_5_8_reconciled,
      `MultiTotal.theorem_1_3_reconciled,
      `MultiTotal.Graph.Extraction.proposition_14_3_printed,
      `MultiTotal.Graph.Extraction.proposition_14_3_active,
      `MultiTotal.Graph.Extraction.proposition_14_7_printed,
      `MultiTotal.FixedTrade.parameters_printed,
      `MultiTotal.FixedColor.inputs_reconciled,
      `MultiTotal.fixed_regular_reconciled,
      `MultiTotal.theorem16_of_larger_reconciled,
      `MultiTotal.theorem_1_6_reconciled,
      `MultiTotal.reconciled_results,
      `MultiTotal.Graph.Extraction.proposition_14_3_exact,
      `TotalColoring.Selection.VacancyData.printed_terminal_tail,
      `TotalColoring.Oriented.System.printed_open_bounds] do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
  -- Follow the actual constants of the new package, stopping at imports.
  let mut reached : NameSet := {}
  let mut todo : List Name := [`MultiTotal.reconciled_results]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if reached.contains n then continue
    reached := reached.insert n
    if let some ci := cs[n]? then
      for dep in ci.getUsedConstantsAsSet do
        if !reached.contains dep then todo := dep :: todo
  for n in #[`MultiTotal.Graph.shore_host,
      `MultiTotal.Stage.ShoreSplit.initial,
      `MultiTotal.Stage.Remaining.outside_ten,
      `MultiTotal.Stage.Joint.lemma_11_1_ten,
      `MultiTotal.Graph.lemma_11_1_reconciled,
      `MultiTotal.Graph.theorem_5_6_reconciled,
      `MultiTotal.Graph.theorem_5_7_reconciled,
      `MultiTotal.Graph.theorem_5_8_reconciled,
      `MultiTotal.theorem_1_3_reconciled,
      `MultiTotal.Graph.Extraction.proposition_14_3_printed,
      `MultiTotal.Graph.Extraction.proposition_14_3_active,
      `MultiTotal.Graph.Extraction.proposition_14_7_printed,
      `MultiTotal.FixedTrade.parameters_printed,
      `MultiTotal.FixedColor.inputs_reconciled,
      `MultiTotal.fixed_regular_reconciled,
      `MultiTotal.theorem16_of_larger_reconciled,
      `MultiTotal.theorem_1_6_reconciled,
      `MultiTotal.reconciled_results,
      `TotalColoring.Oriented.System.printed_open_bounds,
      `MultiTotal.theorem_1_4,
      `MultiTotal.theorem_1_5] do
    unless reached.contains n do throw <| IO.userError s!"Proof does not reach {n}"
    IO.println s!"Reached {n}"
  for n in #[`MultiTotal.main_results, `MultiTotal.theorem_1_3, `MultiTotal.theorem_1_6,
      `MultiTotal.Graph.Extraction.proposition_14_3, `MultiTotal.Graph.Extraction.proposition_14_7,
      `MultiTotal.FixedTrade.parameters, `MultiTotal.Stage.Joint.lemma_11_1] do
    if reached.contains n then throw <| IO.userError s!"Unexpected direct dependency {n}"
  IO.println "Proof dependencies checked."
  IO.println "Kernel replay complete."
