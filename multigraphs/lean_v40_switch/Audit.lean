import MultiSwitch
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Switch.slots_mono
#print axioms MultiTotal.Switch.realize
#print axioms MultiTotal.Switch.exchange
#print axioms MultiTotal.Switch.activate_cost
#print axioms MultiTotal.Switch.activate_degree
#print axioms MultiTotal.Switch.Stock.cover
#print axioms MultiTotal.Switch.Stock.issue
#print axioms MultiTotal.Switch.virtual_entry
#print axioms MultiTotal.Switch.virtual_remain
#print axioms MultiTotal.Switch.total_le
#print axioms MultiTotal.Switch.difference
#print axioms MultiTotal.Switch.Pads.estimates
#print axioms MultiTotal.Switch.Switched.test
#print axioms MultiTotal.Switch.swaps
#print axioms MultiTotal.Switch.perform
#print axioms MultiTotal.Switch.artificial_degree
#print axioms MultiTotal.Switch.restore
#print axioms MultiTotal.Switch.Stock.copy
#print axioms MultiTotal.Switch.past_charge
#print axioms MultiTotal.Switch.full_mult
#print axioms MultiTotal.Switch.Switched.next
#print axioms MultiTotal.Switch.initial_stock
#print axioms MultiTotal.Switch.initial_mult
#print axioms MultiTotal.Switch.copy_cross
#print axioms MultiTotal.Switch.copy_simple
#print axioms MultiTotal.Switch.copy_opposite
#print axioms MultiTotal.Switch.copy_volume
#print axioms MultiTotal.Switch.carry_virtual
#print axioms MultiTotal.Switch.virtual_add
#print axioms MultiTotal.Switch.allocate
#print axioms MultiTotal.Switch.begin_slots
#print axioms MultiTotal.Switch.after_selection

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiSwitch).isPrefixOf mod do continue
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
      unless (`MultiSwitch).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
