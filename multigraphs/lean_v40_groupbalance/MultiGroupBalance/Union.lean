import MultiGroupBalance.Theorem
import MultiTotalNext.RoundPick

/-! Enter the balancing theorem from the original early matchings.
Take the fixed union after deleting the bipartite padding names.
Only the incidences at live vertices are needed to identify the
weights and the neighborhood and side budgets. -/

namespace MultiTotal.GroupBalance

open Finset Graph
open scoped Classical
noncomputable section

variable {V E Z : Type} [Fintype V] [Fintype Z] [DecidableEq V]
  (H : Graph V Z) (G : Graph V E) (U : Finset V) (L : Finset (Finset V))
  {d N r : ℕ} {γ η a : ℝ} (M : Fin r → Finset E) (S : Finset E)
  (F : PairedParts V) (w : V → V → ℝ)

theorem from_matchings (thin : ∀ i, G.Matching (M i))
    (dis : Pairwise fun i j => Disjoint (M i) (M j))
    (sub : ∀ e ∈ S, ∃ i, e ∈ M i)
    (keep : ∀ x ∈ U, ∀ i, ∀ e ∈ M i, G.Inc x e → e ∈ S)
    (out : ∀ x ∈ U, ∀ R ∈ F.blocks, x ∉ R)
    (half : d ≤ 2*r) (inside : ∀ R ∈ L, R ⊆ U)
    (host : ∀ x ∈ U, H.deg x ≤ d) (sep : (L : Set (Finset V)).PairwiseDisjoint id)
    (sides : ∀ R ∈ L, (∑ x ∈ R, (Round.missed G M x : ℝ)) ≤ (1100+4100/γ)*d)
    (near : ∀ y, (∑ x ∈ neighbors H U y, (Round.missed G M x : ℝ)) ≤ (100+100/γ)*d/N)
    (np : 0 < N) (gp : 0 < γ) (large : Scale N d γ η a)
    (weight : WeightTest U w (Round.missed G M) d) :
    ∃ A B : (G.spanning S).Painting (Fin r), (∀ e i, A.color e = i ↔ e.val ∈ M i) ∧
      (∀ x ∈ U, B.freeCount x = Round.missed G M x) ∧
      Balanced H U L A F w d γ η a B := by
  obtain ⟨A, color⟩ := paint_subset thin dis sub
  have same (x) (hx : x ∈ U) : A.freeCount x = Round.missed G M x := by
    have eq (i) : A.hit i x ↔ (G.star (M i) x).Nonempty :=
      A.hit_subset color x i (M i) (fun e he =>
        ⟨fun h => h.2, fun h => ⟨keep x hx i e h he,h⟩⟩)
    simp only [Painting.freeCount,Round.missed,eq,not_nonempty_iff_eq_empty]
  have total (R) (hr : R ⊆ U) : (∑ x ∈ R, (A.freeCount x:ℝ)) =
      ∑ x ∈ R, (Round.missed G M x:ℝ) :=
    sum_congr rfl fun x hx => Nat.cast_inj.mpr (same x (hr hx))
  have ok : WeightTest U w A.freeCount d := by
    refine ⟨weight.sym,weight.valid,?_⟩
    intro x hx pos
    rw [same x hx] at pos
    apply le_trans _ (weight.rows x hx pos)
    exact le_of_eq (sum_congr rfl fun y hy => by rw [same y hy])
  obtain ⟨B,h⟩ := lemma_14_6 H U L A F w out half inside host sep
    (fun R hr => (total R (inside R hr)).trans_le (sides R hr))
    (fun y => (total _ (watch_sub H U L inside _ (watch_neighbors H U L y))).trans_le (near y))
    np gp large ok
  exact ⟨A,B,color,fun x hx => (h.fixed x).trans (same x hx),h⟩

end
end MultiTotal.GroupBalance
