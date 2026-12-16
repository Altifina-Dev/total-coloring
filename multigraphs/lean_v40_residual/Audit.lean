import MultiResidual
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Residual.allowed
#print axioms MultiTotal.Residual.live_degree
#print axioms MultiTotal.Residual.grouped_actual
#print axioms MultiTotal.Residual.classify
#print axioms MultiTotal.Residual.virtual_degree
#print axioms MultiTotal.Residual.paired_nonvirtual
#print axioms MultiTotal.Residual.charge
#print axioms MultiTotal.Residual.old_union
#print axioms MultiTotal.Residual.paired_start
#print axioms MultiTotal.Residual.paired_degree
#print axioms MultiTotal.Residual.trace_live
#print axioms MultiTotal.Residual.trace_paired
#print axioms MultiTotal.Residual.gap
#print axioms MultiTotal.Residual.Remaining.restrict
#print axioms MultiTotal.Residual.after_early
#print axioms MultiTotal.Residual.from_early
#print axioms MultiTotal.Residual.CostBounds.dyadic
#print axioms MultiTotal.Residual.Prepared.threshold
#print axioms MultiTotal.Residual.Prepared.late
#print axioms MultiTotal.Residual.CutoffBounds.prepare
#print axioms MultiTotal.Residual.uniform
#print axioms MultiTotal.Residual.early_parameters

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiResidual).isPrefixOf mod do continue
    for ci in env.header.moduleData[i]!.constants do
      if ci.isAxiom then throwError "Unexpected axiom {ci.name}"
      unless ci.isTheorem do continue
      if seen.contains ci.name then continue
      seen := seen.insert ci.name
      let some owner := env.getModuleIdxFor? ci.name | throwError "Missing {ci.name}"
      let other := env.header.moduleNames[owner]!
      let some thm := env.find? ci.name | throwError "Unresolved {ci.name}"
      unless thm.isTheorem && thm.type == ci.type do throwError "Type mismatch for {ci.name}"
      let axs ← collectAxioms ci.name
      for axName in axs do
        unless allowed.contains axName do throwError "{ci.name} uses {axName}"
      unless (`MultiResidual).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
