import MultiTotal.Higher
import MultiTotal.OddCut
import GSProof.Part07

/-! No external theorem hypotheses remain in the all-degree argument. -/

namespace MultiTotal

open Finset
open scoped Classical

/-- Theorem 2.2, with each parallel edge kept as a separate index.
The underlying coloring theorem is the formalization by Traverso Gianini. -/
theorem theorem_2_2 : GoldbergSeymour := by
  intro V E _ _ G r hdeg hodd
  let ends : E → V × V := fun e => (G.a e, G.b e)
  have deg (v : V) :
      (univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v).card + 1 ≤ r := by
    have eq : (univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v) = G.star univ v := by
      ext i
      simp [ends, Graph.Inc]
    rw [eq]
    exact (Nat.add_le_add_right (G.deg_le v) 1).trans hdeg
  obtain ⟨c, proper⟩ := _root_.GoldbergSeymour.goldberg_seymour ends G.ne r deg hodd
  apply Graph.Edges.index_le
  refine ⟨fun e => (c e).val, ?_, fun e => (c e).isLt⟩
  intro v e he f hf eq
  by_contra ne
  exact proper e f ne ⟨v, (G.mem_star.mp he).2, (G.mem_star.mp hf).2⟩ (Fin.ext eq)

/-- Theorem 1.4, for all degrees, orders and multiplicities. -/
theorem theorem_1_4 : Theorem14 := theorem_1_4_of_gs theorem_2_2

namespace Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

theorem higher : G.chi ≤ G.delta + max 4 G.mu := theorem_1_4 G

theorem multigraph_conjecture_high (hm : 3 ≤ G.mu) :
    G.chi ≤ G.delta + G.mu + 1 := by
  have := G.higher
  omega

theorem high_index (hi : G.delta + max 4 G.mu ≤ G.index + 1) :
    G.chi ≤ G.index + 1 := G.higher.trans hi

theorem odd_cuts_iff (reg : ∀ v, G.deg v = G.delta) :
    G.OddCuts ↔ G.index ≤ G.delta + 1 :=
  ⟨G.index_of_odd_cuts theorem_2_2 reg, G.odd_cuts_of_index reg⟩

/-- The multigraph edge-coloring bound used in the introduction. -/
theorem vizing : G.index ≤ G.delta + G.mu := by
  by_cases hd : 0 < G.delta
  · apply theorem_2_2 G _ (Nat.add_le_add_left (G.mu_pos hd) _)
    intro X _ size
    by_cases small : G.mu * X.card ≤ G.delta + G.mu
    · exact (G.inside_le_mu X le_rfl).trans (Nat.mul_le_mul_right _ small)
    have bd := G.sum_le_degree X le_rfl
    rw [G.sum_inside] at bd
    have eq : (G.delta + G.mu) * (X.card - 1) + (G.delta + G.mu) =
        (G.delta + G.mu) * X.card := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [add_mul G.delta G.mu X.card] at eq
    omega
  · have no (e : E) : False := by
      have h : 0 < G.deg (G.a e) :=
        card_pos.mpr ⟨e, G.mem_star.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
      exact hd (h.trans_le (G.deg_le _))
    apply Edges.index_le
    exact ⟨fun _ => 0, fun _ e => (no e).elim, fun e => (no e).elim⟩

end Graph
end MultiTotal
