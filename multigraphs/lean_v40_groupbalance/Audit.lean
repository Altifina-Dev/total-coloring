import MultiGroupBalance
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.GroupBalance.count_total
#print axioms MultiTotal.GroupBalance.count_all
#print axioms MultiTotal.GroupBalance.count_even
#print axioms MultiTotal.GroupBalance.count_pair
#print axioms MultiTotal.GroupBalance.score_total
#print axioms MultiTotal.GroupBalance.miss_total
#print axioms MultiTotal.GroupBalance.balanced_score
#print axioms MultiTotal.GroupBalance.score_sum
#print axioms MultiTotal.GroupBalance.parity
#print axioms MultiTotal.GroupBalance.grouped_pair
#print axioms MultiTotal.GroupBalance.within_average
#print axioms MultiTotal.GroupBalance.ordinary
#print axioms MultiTotal.GroupBalance.watch_extra
#print axioms MultiTotal.GroupBalance.regional
#print axioms MultiTotal.GroupBalance.scale
#print axioms MultiTotal.GroupBalance.lemma_14_6
#print axioms MultiTotal.GroupBalance.from_matchings

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiGroupBalance).isPrefixOf mod do continue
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
      unless (`MultiGroupBalance).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
