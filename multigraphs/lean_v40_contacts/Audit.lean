import MultiContacts
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Contacts.toward_star
#print axioms MultiTotal.Contacts.toward_all
#print axioms MultiTotal.Contacts.toward_split
#print axioms MultiTotal.Contacts.built_labels
#print axioms MultiTotal.Contacts.survive
#print axioms MultiTotal.Contacts.dominant
#print axioms MultiTotal.Contacts.discard_star
#print axioms MultiTotal.Contacts.discard_aux
#print axioms MultiTotal.Contacts.virtual_away
#print axioms MultiTotal.Contacts.paired_signed
#print axioms MultiTotal.Contacts.paired_balance
#print axioms MultiTotal.Contacts.family
#print axioms MultiTotal.Contacts.family_boundary
#print axioms MultiTotal.Contacts.family_exterior
#print axioms MultiTotal.Contacts.selected_old
#print axioms MultiTotal.Contacts.selected_branch
#print axioms MultiTotal.Contacts.free
#print axioms MultiTotal.Contacts.applicable
#print axioms MultiTotal.Contacts.costs
#print axioms MultiTotal.Contacts.inputs
#print axioms MultiTotal.Contacts.assemble
#print axioms MultiTotal.Graph.Extraction.fixed_small_bounds
#print axioms MultiTotal.Replacement.prepare

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiContacts).isPrefixOf mod do continue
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
      unless (`MultiContacts).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
