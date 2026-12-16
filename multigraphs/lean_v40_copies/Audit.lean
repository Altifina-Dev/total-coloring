import MultiCopies
import Lean.Util.CollectAxioms

/-! Check every theorem name in the local objects, including generated identities. -/

#print axioms MultiTotal.Layers.star_copies
#print axioms MultiTotal.Layers.bundle_copies_card
#print axioms MultiTotal.Layers.inside_copies_bound
#print axioms MultiTotal.Layers.plan_part
#print axioms MultiTotal.Layers.plan_assigned
#print axioms MultiTotal.Layers.plan_signed
#print axioms MultiTotal.Layers.plan_count
#print axioms MultiTotal.Layers.plan_bag
#print axioms MultiTotal.Layers.plan_cl
#print axioms MultiTotal.Layers.trace_parts
#print axioms MultiTotal.Layers.frame_trace
#print axioms MultiTotal.Layers.frame_layout
#print axioms MultiTotal.Layers.frame_induced
#print axioms MultiTotal.Layers.frame_cuts
#print axioms MultiTotal.Layers.frame_track
#print axioms MultiTotal.Layers.legal_copies
#print axioms MultiTotal.Layers.legal_add
#print axioms MultiTotal.Layers.active_degree
#print axioms MultiTotal.Layers.active_mult
#print axioms MultiTotal.Layers.virtual_pos
#print axioms MultiTotal.Layers.enlarge_layout
#print axioms MultiTotal.Layers.enlarge_legal

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  let mut shared : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`MultiCopies).isPrefixOf mod do continue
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
      unless (`MultiCopies).isPrefixOf other do
        logInfo m!"Shared name {ci.name} in {mod}, attributed to {other}, axioms {axs}."
        shared := shared + 1
      count := count + 1
  if count == 0 then throwError "No local theorem names"
  logInfo m!"Checked {count} distinct theorem names from local objects. {shared} attributed to external imports."
