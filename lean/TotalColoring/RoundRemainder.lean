import TotalColoring.SplitEdgeCount
import TotalColoring.Extraction

/-! Removing a spanning subgraph subtracts both degrees and induced
edge counts. A trim of at most 2q incidences per vertex thus removes
at most q times the order of any tested set in internal edges. -/

namespace TotalColoring.Round

open Finset SimpleGraph Extraction

variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (sub : H ≤ G)

include sub

theorem degree_sub (x : V) : (G \ H).degree x + H.degree x = G.degree x := by
  have inc : H.neighborFinset x ⊆ G.neighborFinset x :=
    fun y hy => (G.mem_neighborFinset x y).mpr (sub ((H.mem_neighborFinset x y).mp hy))
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sdiff]
  exact card_sdiff_add_card_eq_card inc

omit [Fintype V] in
theorem edges_sub (S : Finset V) :
    Split.edges (G \ H) S + Split.edges H S = Split.edges G S := by
  have inc : (H.induce (S : Set V)).edgeFinset ⊆ (G.induce (S : Set V)).edgeFinset :=
    edgeFinset_subset_edgeFinset.mpr fun _ _ adj => sub adj
  have eq : ((G \ H).induce (S : Set V)).edgeFinset =
      (G.induce (S : Set V)).edgeFinset \ (H.induce (S : Set V)).edgeFinset := by
    ext e
    obtain ⟨x, y⟩ := e
    rw [mem_edgeFinset, mem_sdiff, mem_edgeFinset, mem_edgeFinset]
    rfl
  unfold Split.edges
  rw [eq, ← Nat.cast_add, card_sdiff_add_card_eq_card inc]

theorem trim_loss {t k q : ℕ} (a : G.IsRegularOfDegree t) (b : H.IsRegularOfDegree (q * k))
    (size : t ≤ q * (k + 2)) (S : Finset V) :
    Split.edges G S - Split.edges H S ≤ (q : ℝ) * S.card := by
  have cap (x : V) (_ : x ∈ S) : degreeTo (G \ H) S x ≤ 2 * (q : ℝ) := by
    have split := degree_sub G H sub x
    rw [a x, b x] at split
    have bound : (G \ H).degree x ≤ 2 * q := by
      rw [Nat.mul_add] at size
      omega
    have inc : S.filter ((G \ H).Adj x) ⊆ (G \ H).neighborFinset x :=
      fun y hy => ((G \ H).mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have le := card_le_card inc
    rw [card_neighborFinset_eq_degree] at le
    unfold degreeTo
    exact_mod_cast le.trans bound
  have total := sum_le_sum cap
  rw [sum_degreeTo_self, sum_const, nsmul_eq_mul] at total
  have change := edges_sub G H sub S
  unfold Split.edges at change ⊢
  linarith only [change, total]

end TotalColoring.Round
