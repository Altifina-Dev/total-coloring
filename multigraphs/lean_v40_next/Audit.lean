import MultiTotalNext
import Lean.Util.CollectAxioms

/-! Check all local declarations, including private theorems. -/

#print axioms MultiTotal.Graph.first_family
#print axioms MultiTotal.Graph.lemma_6_2
#print axioms MultiTotal.Graph.holes
#print axioms MultiTotal.Graph.lemma_6_5
#print axioms MultiTotal.Graph.round_matchings
#print axioms MultiTotal.Graph.theorem_5_1
#print axioms MultiTotal.Graph.proposition_14_1
#print axioms MultiTotal.Factor.division
#print axioms MultiTotal.Factor.split_host
#print axioms MultiTotal.lemma_6_4
#print axioms MultiTotal.Protect.choose
#print axioms MultiTotal.Graph.prepare_factors
#print axioms MultiTotal.Protect.choose_fees_sparse
#print axioms MultiTotal.Protect.replace_parts
#print axioms MultiTotal.Protect.Replacements.restore
#print axioms MultiTotal.Stage.plan
#print axioms MultiTotal.Stage.Picked.erase

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut ours : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx]!
    unless (`MultiTotalNext).isPrefixOf mod do continue
    if info.isAxiom then throwError "New axiom {name} in {mod}"
    if !info.isTheorem then continue
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do throwError "{name} uses {axiomName}"
    ours := ours + 1
  if ours == 0 then throwError "No theorems found"
  logInfo m!"Audited theorems and their transitive axioms. MultiTotalNext {ours}."
