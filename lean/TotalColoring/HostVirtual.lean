import TotalColoring.HostEstimates
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Virtual edges of the replacement graph

The rows and columns determine a simple bipartite graph. Its edges
inside any vertex set are precisely the incidences in the corresponding
rectangle. With the prescribed nonvirtual degrees this realizes the
padding lemma of Section 3.
-/

namespace TotalColoring.Host

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {X Z : Type} [DecidableEq Z]

def virtual (F : X → Finset Z) : SimpleGraph (X ⊕ Z) where
  Adj
  | .inl x, .inr z | .inr z, .inl x => z ∈ F x
  | _, _ => False
  symm.symm v w := by cases v <;> cases w <;> exact id
  loopless.irrefl v := by cases v <;> exact id

omit [DecidableEq Z] in
theorem virtual_bipartite (F : X → Finset Z) :
    (virtual F).IsBipartiteWith {v | v.isLeft} {w | w.isRight} where
  disjoint := by simp [Set.disjoint_iff_forall_ne]
  mem_of_adj v w := by cases v <;> cases w <;> simp [virtual]

theorem virtual_edges (F : X → Finset Z) (U : Finset (X ⊕ Z)) :
    (((virtual F).induce (U : Set (X ⊕ Z))).edgeFinset.card : ℝ) =
      count F U.toLeft U.toRight := by
  have row (v : X ⊕ Z) : degreeTo (virtual F) U v =
      (∑ x ∈ U.toLeft, if (virtual F).Adj v (.inl x) then (1 : ℝ) else 0) +
      (∑ z ∈ U.toRight, if (virtual F).Adj v (.inr z) then (1 : ℝ) else 0) := by
    rw [← sum_disjSum _ _ (fun y => if (virtual F).Adj v y then (1 : ℝ) else 0),
      toLeft_disjSum_toRight, ← sum_filter]
    simp [degreeTo]
  have left (x : X) : degreeTo (virtual F) U (.inl x) = ∑ z ∈ U.toRight, hit (F x) z := by
    rw [row]
    simp only [virtual, hit, ↓reduceIte, sum_const_zero, zero_add]
    apply sum_congr rfl
    intro z _
    by_cases h : z ∈ F x <;> simp [h]
  have right (z : Z) : degreeTo (virtual F) U (.inr z) = colSum F U.toLeft z := by
    rw [row]
    simp only [virtual, colSum, hit, ↓reduceIte, sum_const_zero, add_zero]
    apply sum_congr rfl
    intro x _
    by_cases h : z ∈ F x <;> simp [h]
  have eq := sum_disjSum U.toLeft U.toRight (degreeTo (virtual F) U)
  rw [toLeft_disjSum_toRight, sum_degreeTo_self] at eq
  simp_rw [left, right] at eq
  rw [sum_comm (s := U.toLeft)] at eq
  unfold count colSum
  unfold colSum at eq
  linarith only [eq]

variable [Fintype X] [Fintype Z]

omit [DecidableEq Z] in
theorem virtual_long (F : X → Finset Z) (x : X) :
    (virtual F).degree (.inl x) = (F x).card := by
  have eq : (virtual F).neighborFinset (.inl x) = (F x).map (.inr : Z ↪ X ⊕ Z) := by
    ext y
    rw [mem_neighborFinset]
    cases y <;> simp [virtual]
  rw [← card_neighborFinset_eq_degree, eq, card_map]

theorem virtual_short (F : X → Finset Z) (z : Z) :
    ((virtual F).degree (.inr z) : ℝ) = colSum F univ z := by
  have eq : (virtual F).neighborFinset (.inr z) = (column F z).map (.inl : X ↪ X ⊕ Z) := by
    ext y
    rw [mem_neighborFinset]
    cases y <;> simp [virtual, column]
  rw [← card_neighborFinset_eq_degree, eq, card_map, column_card]

/-- The nonvirtual incidences are prescribed by `k` on the long side. -/
structure Padding (L : ℝ) (d : ℕ) (k : X → ℕ) (F : X → Finset Z) : Prop where
  long : ∀ x, (virtual F).degree (.inl x) + k x = d
  short : ∀ z, (virtual F).degree (.inr z) = d
  sparse : ∀ (U : Finset (X ⊕ Z)), U.Nonempty → (U.card : ℝ) ≤ L * d →
    (((virtual F).induce (U : Set (X ⊕ Z))).edgeFinset.card : ℝ) < 1 / 40 * d * U.card

theorem padding_of_sizes {L M : ℝ} {d : ℕ} (k : X → ℕ) (b : Budget M d)
    (hd : 0 < d) (hL : 1 ≤ L) (hn : (Fintype.card Z : ℝ) ≤ M * d)
    (hN : (Fintype.card X : ℝ) ≤ M * d) (width : 900 * L * d ≤ (Fintype.card Z : ℝ))
    (cap : ∀ x, k x ≤ d)
    (total : ∑ x, k x + Fintype.card Z * d = Fintype.card X * d) :
    ∃ F : X → Finset Z, Padding L d k F := by
  have w : d ≤ Fintype.card Z := by
    have le : (d : ℝ) ≤ Fintype.card Z := by
      linarith only [width, mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
        show 0 ≤ (d : ℝ) by positivity]
    exact_mod_cast le
  let _ : Nonempty Z := Fintype.card_pos_iff.mp (hd.trans_le w)
  let p x := d - k x
  have sizes : ∑ x, p x = Fintype.card Z * d := by
    have allrows : ∑ x, p x + ∑ x, k x = Fintype.card X * d := by
      rw [← sum_add_distrib]
      simp only [p, Nat.sub_add_cancel (cap _), sum_const, card_univ, smul_eq_mul]
    omega
  obtain ⟨F, rows, cols, bound⟩ := balanced_sparse (Z := Z) p b hd hn hN w
    (fun x => Nat.sub_le _ _) sizes
  refine ⟨F, fun x => ?_, fun z => ?_, ?_⟩
  · rw [virtual_long, rows, Nat.sub_add_cancel (cap x)]
  · exact_mod_cast (virtual_short F z).trans (cols z)
  intro U ne small
  have eq : (U.toLeft.card : ℝ) + U.toRight.card = U.card := by
    exact_mod_cast card_toLeft_add_card_toRight
  have uc : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  rw [virtual_edges, ← eq]
  exact bound _ _ (by rw [eq]; exact uc) (by
    linarith only [small, eq, width, show 0 ≤ (U.toRight.card : ℝ) by positivity])

end

end TotalColoring.Host
