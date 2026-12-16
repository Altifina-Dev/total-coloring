import MultiPrepare
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Prepare.sample
#print axioms MultiTotal.Prepare.second_matching
#print axioms MultiTotal.Prepare.first
#print axioms MultiTotal.Prepare.quota
#print axioms MultiTotal.Prepare.nbr_degree
#print axioms MultiTotal.Prepare.regular_count
#print axioms MultiTotal.Prepare.second
#print axioms MultiTotal.Prepare.allocate
#print axioms MultiTotal.Prepare.Repair.regular
#print axioms MultiTotal.Prepare.Repair.rep
#print axioms MultiTotal.Prepare.Repair.core
#print axioms MultiTotal.Prepare.Repair.even_start
#print axioms MultiTotal.Prepare.double_regular
#print axioms MultiTotal.Prepare.double_mult
#print axioms MultiTotal.Prepare.can_sample
#print axioms MultiTotal.Prepare.orig_bound
#print axioms MultiTotal.Prepare.orig_readers
#print axioms MultiTotal.Prepare.padMap_separate
#print axioms MultiTotal.Prepare.padTests_size
#print axioms MultiTotal.Prepare.padTests_few
#print axioms MultiTotal.Prepare.preTests_frame
#print axioms MultiTotal.Prepare.preTests_sample
#print axioms MultiTotal.Graph.Setup.tests
#print axioms MultiTotal.Graph.Setup.repair
#print axioms MultiTotal.Graph.Extraction.Host.prepare

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiPrepare).isPrefixOf mod do continue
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
      unless (`MultiPrepare).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
