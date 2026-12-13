import TotalColoring.Statement
import TotalColoring.Regular
import Conformability.Publication

/-! Reduction to large regular graphs beyond the order range of
Conformability Corollary 1.2. The threshold is chosen before the graph. -/

namespace TotalColoring

open SimpleGraph

/-- An unconditional part of the target, with no regularity requirement.
The independent order threshold is absorbed by the degree threshold. -/
theorem dense_orders :
    ∃ D : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      D ≤ G.maxDegree → n ≤ 2 * G.maxDegree + 1 →
      Nonempty (Conformability.TotalColoring G (G.maxDegree + 2)) := by
  obtain ⟨N, _, bound⟩ := Conformability.corollary_1_2
  refine ⟨N + 1, ?_⟩
  intro n G _ large small
  have hn : N ≤ n := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => simp at large
    | inr h =>
      have lt := G.maxDegree_lt_card_verts
      rw [Fintype.card_fin] at lt
      omega
  exact bound n hn G small

/-- The order restriction can be imposed after regularization, even when
the regular supergraph has many more vertices than the original. -/
theorem bound_iff_sparse_regular : LargeDegreeBound ↔ SparseRegularBound := by
  classical
  constructor
  · rintro ⟨D, all⟩
    refine ⟨D, ?_⟩
    intro d n G _ large sparse reg
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have eq := IsRegularOfDegree.maxDegree_eq G reg
    have result := all n G (large.trans_eq eq.symm)
    rwa [eq] at result
  · rintro ⟨Ds, sparse⟩
    obtain ⟨Dd, dense⟩ := dense_orders
    refine ⟨max Dd Ds, ?_⟩
    intro n G _ large
    obtain ⟨hd, hs⟩ := max_le_iff.mp large
    by_cases small : n ≤ 2 * G.maxDegree + 1
    · exact dense n G hd small
    obtain ⟨W, _, H, _, reg, copy⟩ := exists_regular_host G G.degree_le_maxDegree
    let e := Fintype.equivFin W
    let K := H.comap e.symm
    let iso : H ≃g K := ⟨e, by simp [K]⟩
    obtain ⟨f, hf⟩ := copy
    have card := Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_fin] at card
    have regular : K.IsRegularOfDegree G.maxDegree := by
      intro v
      obtain ⟨x, rfl⟩ := iso.surjective v
      exact (iso.degree_eq x).trans (reg x)
    obtain ⟨C⟩ := sparse _ _ K hs (by omega) regular
    exact C.of_occurs ⟨f.trans e.toEmbedding, fun {_ _} a => iso.map_rel_iff.mpr (hf a)⟩

end TotalColoring
