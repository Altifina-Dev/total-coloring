import MultiTransition
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Transition.usage_card
#print axioms MultiTotal.Transition.local_selection
#print axioms MultiTotal.Transition.local_bound
#print axioms MultiTotal.Transition.signed_mean
#print axioms MultiTotal.Transition.signed_bound
#print axioms MultiTotal.Transition.inside_selection
#print axioms MultiTotal.Transition.wall_sub
#print axioms MultiTotal.Transition.components
#print axioms MultiTotal.Transition.cut_cap
#print axioms MultiTotal.Transition.cut_mean
#print axioms MultiTotal.Transition.cut_bound
#print axioms MultiTotal.Transition.selection
#print axioms MultiTotal.Transition.copy_approx
#print axioms MultiTotal.Transition.local_tests
#print axioms MultiTotal.Transition.cutTests_bounds
#print axioms MultiTotal.Transition.cell_tests
#print axioms MultiTotal.Transition.cell_charge
#print axioms MultiTotal.Transition.cell_change
#print axioms MultiTotal.Transition.amend
#print axioms MultiTotal.Transition.repaired
#print axioms MultiTotal.Transition.transition
#print axioms MultiTotal.Transition.begin_full
#print axioms MultiTotal.Transition.next_full
#print axioms MultiTotal.Transition.charges
#print axioms MultiTotal.Transition.payment
#print axioms MultiTotal.Transition.next_fees
#print axioms MultiTotal.Transition.fees_fit
#print axioms MultiTotal.Transition.past_limit
#print axioms MultiTotal.Transition.limits

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiTransition).isPrefixOf mod do continue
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
      unless (`MultiTransition).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
