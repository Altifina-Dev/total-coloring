import MultiSplit
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Division.signs
#print axioms MultiTotal.Division.integral
#print axioms MultiTotal.Division.integral_rows
#print axioms MultiTotal.Division.dyadic
#print axioms MultiTotal.Division.weighted_half
#print axioms MultiTotal.Division.orient_full
#print axioms MultiTotal.Division.labels_on
#print axioms MultiTotal.Division.control
#print axioms MultiTotal.Division.maximal_even
#print axioms MultiTotal.Division.scales
#print axioms MultiTotal.Division.internal
#print axioms MultiTotal.Division.reserve
#print axioms MultiTotal.Division.halve
#print axioms MultiTotal.Division.fraction
#print axioms MultiTotal.Division.ordinary
#print axioms MultiTotal.Division.vertex_bound
#print axioms MultiTotal.Division.cell_sparse
#print axioms MultiTotal.Division.cell_reserve
#print axioms MultiTotal.Division.repair
#print axioms MultiTotal.Division.Plan.initial
#print axioms MultiTotal.Division.Plan.demands
#print axioms MultiTotal.Division.Plan.choose
#print axioms MultiTotal.Division.Plan.signed_conclusion
#print axioms MultiTotal.Division.Plan.joined
#print axioms MultiTotal.Division.Plan.complement
#print axioms MultiTotal.Division.Plan.divide
#print axioms MultiTotal.Division.lemma_14_2

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiSplit).isPrefixOf mod do continue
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
      unless (`MultiSplit).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
