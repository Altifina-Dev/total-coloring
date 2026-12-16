import MultiMain.StageTransition
import MultiMain.Helpers
import MultiMain.CandidateErase

/-! After erasing the directed choices, take the simultaneous
exchanges in all paired pads and continue with a regular graph.
Reserve the whole forbidden graph when introducing fresh pairs. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E B : Type} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {A D : Finset E} {Q : V → Finset E}
    {d N t p j l : ℕ} [NeZero d] {θ β γ : ℝ} {M : Fin (2^j) → Finset E}
    {T : Finset (Finset V)} (P : Plan d j N p β γ)

include P in
theorem Plan.repair (pick : Picked G A T d N j t (2^j) γ M)
    (limit : l * 2 ^ j ≤ d) (high : γ * d / 2 ≤ t) (td : t ≤ d)
    (reg : ∀ x, (G.star A x).card = t) (hm : G.mu ≤ 2)
    (gap : Gap G A t (N*d) (margin d N β γ l)) (singles : ∀ x, {x} ∈ T)
    (used : ∀ x, ((G.star (A \ D) x).card : ℝ) ≤ changes d l θ γ)
    (er : Erasure G (A \ univ.biUnion M) D (Round.missed G M) d Q)
    (room : Room d θ γ) (L Z : B → Finset V) (W : Finset E)
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (sub : G.view (erasedSet (A \ univ.biUnion M) Q) ≤ F) (cap : ∀ z, F.degree z ≤ 2*d)
    (keep : W ⊆ erasedSet (A \ univ.biUnion M) Q)
    (orig : ∀ i, ∀ z ∈ Z i, G.star (erasedSet (A \ univ.biUnion M) Q ∩ D) z ⊆ G.star W z)
    (area : 8 ≤ (N:ℝ)*γ) (size : ∀ i, 900*N*d ≤ (Z i).card)
    (cross : ∀ i, ∀ z ∈ Z i, ∀ e ∈ G.star W z, G.other z e ∈ L i)
    (simple : ∀ i, ∀ z ∈ Z i, Set.InjOn (G.other z) ↑(G.star W z))
    (sepL : Pairwise fun i j => Disjoint (L i) (L j))
    (sepZ : Pairwise fun i j => Disjoint (Z i) (Z j))
    (sep : ∀ i j, Disjoint (L i) (Z j))
    (sl : ∀ i, (∑ x ∈ L i, (incoming G Q x \ Q x).card) ≤ d)
    (sz : ∀ i, (∑ x ∈ Z i, (incoming G Q x \ Q x).card) ≤ d) :
    ∃ (K : Finset E) (J : SimpleGraph V) (_ : DecidableRel J.Adj) (q : V → ℕ),
      let X := simpleNames J
      let g := fun x => (incoming G Q x \ Q x).card
      K ⊆ W ∧ Exchange G (erasedSet (A \ univ.biUnion M) Q) Q K X q ∧
      (∀ a b, J.Adj a b → ¬ F.Adj a b ∧
        ∃ i, (a ∈ L i ∧ b ∈ Z i) ∨ (b ∈ L i ∧ a ∈ Z i)) ∧ (∀ x, q x ≤ g x) ∧
      (∀ i, (∑ x ∈ L i, q x) = (∑ x ∈ L i, g x) - (∑ x ∈ Z i, g x) ∧
        (∑ x ∈ Z i, q x) = (∑ x ∈ Z i, g x) - (∑ x ∈ L i, g x)) ∧
      let R := A \ univ.biUnion M
      let B := erasedSet R Q
      let H := successor G B K X q d
      let D' := originals B K D J.edgeSet q d
      (∀ x, (H.star univ x).card = t - 2 ^ j) ∧ H.mu ≤ 2 ∧
      Gap H univ (t - 2 ^ j) (N*d) (margin d N β γ (l+1)) ∧
      (∀ x, ((H.star (univ \ D') x).card : ℝ) ≤ changes d (l+1) θ γ) ∧
      (∀ x, ((G.star (R \ (B \ K)) x).card : ℝ) + X.deg x + q x ≤ 23 * err d) := by
  have good := er.candidate_bounds (pick.degrees le_rfl reg) sdiff_subset P.w P.gp room
    limit high td used W L Z keep orig area size cross simple sl sz
  obtain ⟨K,J,adj,q,avail,b,safe,less,rest⟩ :=
    switch_names G _ W Q F L Z (fun x => (incoming G Q x \ Q x).card)
      (candidate_edges G W L Z) keep sub (fun _ => rfl) sepL sepZ sep
      (fun i => (good i).1) (fun i => (good i).2.1) (fun i => (good i).2.2.1) cap
      (fun i => (good i).2.2.2)
  exact ⟨K,J,adj,q,avail,b,safe,less,rest,
    P.advance pick limit high td reg hm gap singles used er b⟩

end
end MultiTotal.Stage
