import MultiTotal
import Lean.Util.CollectAxioms

/-! Inspect the actual proof dependencies, including private theorems,
the port of Goldberg–Seymour and the new Overfull modules. -/

#print axioms MultiTotal.theorem_1_4
#print axioms MultiTotal.theorem_1_5
#print axioms MultiTotal.theorem_2_2
#print axioms MultiTotal.theorem_2_4
#print axioms MultiTotal.Graph.index_plus_three
#print axioms MultiTotal.Graph.vizing
#print axioms MultiTotal.Graph.simple_large
#print axioms MultiTotal.theorem_1_6_simple
#print axioms MultiTotal.Graph.class_one_copies
#print axioms MultiTotal.Graph.double_obstruction
#print axioms MultiTotal.Graph.balance_counts
#print axioms MultiTotal.Graph.cover
#print axioms MultiTotal.Graph.edmonds
#print axioms MultiTotal.Graph.uniform_marginals
#print axioms MultiTotal.Probability.local_lemma
#print axioms MultiTotal.divide_real
#print axioms MultiTotal.Rounds.Run.influence
#print axioms MultiTotal.Linked.Data.linked_sum
#print axioms MultiTotal.Linked.Data.linked_pattern
#print axioms MultiTotal.Linked.empty_pattern_exception
#print axioms MultiTotal.Covariance.path_covariance
#print axioms MultiTotal.Moments.path_moments
#print axioms MultiTotal.Owners.restrict_slots
#print axioms MultiTotal.Owners.exchanges
#print axioms MultiTotal.bipartite_sharp
#print axioms MultiTotal.CoreAssembly.finish
#print axioms MultiTotal.OddClique.sharp_two
#print axioms MultiTotal.OddClique.sharp_higher
#print axioms MultiTotal.OddClique.no_threshold_three

open MultiTotal Finset

example {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    G.chi ≤ G.delta + max 4 G.mu := theorem_1_4 G

example {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (k : ℕ) (large : G.index + 3 ≤ k)
    (S : V → Finset ℕ) (one : ∀ v, S v ⊆ range k ∧ (S v).card ≤ 1) :
    ∃ c : E → ℕ, G.Proper univ c ∧
      ∀ e ∈ (univ : Finset E), c e ∈ range k ∧ ∀ v, G.Inc v e → c e ∉ S v :=
  (theorem_1_5 G k large).1 S one

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut ours : Nat := 0
  let mut port : Nat := 0
  let mut upstream : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx]!
    unless (`MultiTotal).isPrefixOf mod || (`GSProof).isPrefixOf mod ||
        mod.toString.startsWith "Overfull.V64" do continue
    if info.isAxiom then throwError "New axiom {name} in {mod}"
    if !info.isTheorem then continue
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do throwError "{name} uses {axiomName}"
    if (`MultiTotal).isPrefixOf mod then ours := ours + 1
    else if (`GSProof).isPrefixOf mod then port := port + 1
    else upstream := upstream + 1
  if ours == 0 || port == 0 || upstream == 0 then throwError "An expected library was absent"
  logInfo m!"Audited theorems and their transitive axioms. MultiTotal {ours}, GSProof {port}, Overfull.V64 {upstream}."
