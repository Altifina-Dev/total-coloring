import MultiWalk
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Walk.shortcut_round
#print axioms MultiTotal.Walk.actual_cut
#print axioms MultiTotal.Walk.first_transfer
#print axioms MultiTotal.Walk.CutData.no_small
#print axioms MultiTotal.Walk.paper_cut
#print axioms MultiTotal.Walk.level
#print axioms MultiTotal.Walk.paper_level
#print axioms MultiTotal.Walk.light
#print axioms MultiTotal.Walk.paper_return
#print axioms MultiTotal.Walk.return_of_cut_data
#print axioms MultiTotal.Walk.flow_lemma
#print axioms MultiTotal.Walk.thin_flow_lemma
#print axioms MultiTotal.Walk.paper_flow
#print axioms MultiTotal.Walk.balance_test
#print axioms MultiTotal.Walk.missed_energy
#print axioms MultiTotal.Walk.missed_count
#print axioms MultiTotal.Walk.one_step
#print axioms MultiTotal.Stage.spread_early
#print axioms MultiTotal.Walk.namedStep_sum
#print axioms MultiTotal.Walk.route_product
#print axioms MultiTotal.Walk.namedWeight_sum
#print axioms MultiTotal.Walk.refine_alloc
#print axioms MultiTotal.Walk.named_flow

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiWalk).isPrefixOf mod do continue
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
      unless (`MultiWalk).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
