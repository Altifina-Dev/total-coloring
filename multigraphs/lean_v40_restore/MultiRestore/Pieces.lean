import MultiRestore.Chunks
import MultiRestore.Levels

/-! A group can have more than Δ distinct neighbors. Divide each
level of its incidence multiplicity into tests of size at most Δ.
The resulting error depends on the maximum multiplicity and the
total volume divided by Δ. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]

variable (R : Finset V) (c : V → ℕ) {d p : ℕ} {m : V → ℕ} {r e : ℝ}

def pieces (d : ℕ) := (range d).biUnion fun i => chunks (level R c i) d

theorem pieces_size (dp : 0 < d) (B : Finset V) (h : B ∈ pieces R c d) :
    B.card ≤ d := by
  obtain ⟨i,_,hit⟩ := mem_biUnion.mp h
  exact chunks_size _ dp _ hit

theorem pieces_mem (dp : 0 < d) (B : Finset V) (h : B ∈ pieces R c d) (x : V)
    (hx : x ∈ B) : x ∈ R ∧ 0 < c x := by
  obtain ⟨i,_,hit⟩ := mem_biUnion.mp h
  obtain ⟨inR,pos⟩ := mem_filter.mp (chunks_sub _ dp _ hit hx)
  exact ⟨inR,Nat.zero_lt_of_lt pos⟩

theorem pieces_bound (dp : 0 < d) (pd : p ≤ d) (cap : ∀ x ∈ R, c x ≤ p) (en : 0 ≤ e)
    (test : ∀ B ∈ pieces R c d, (∑ x ∈ B, (m x:ℝ)) ≤ r*B.card+e) :
    (∑ x ∈ R, (m x:ℝ) * c x) ≤ r*(∑ x ∈ R, c x : ℕ) +
      (((∑ x ∈ R, c x : ℕ):ℝ)/d+p)*e := by
  rw [← level_weight R c m cap]
  have pay (i : ℕ) (hi : i ∈ range p) :
      (∑ x ∈ level R c i, (m x:ℝ)) ≤ r*(level R c i).card +
        (((level R c i).card:ℝ)/d+1)*e := by
    exact chunks_bound _ dp en fun B hb =>
      test B (mem_biUnion.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le pd),hb⟩)
  refine (sum_le_sum pay).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,mul_one]
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,level_sum R c cap]

theorem pieces_total [Fintype V] (dp : 0 < d) (size : ∀ x ∈ R, c x ≤ d)
    (cap : ∀ x ∈ R, c x ≤ p) (en : 0 ≤ e)
    (test : ∀ B ∈ pieces R c d, (∑ x ∈ B, (m x:ℝ)) ≤ r*B.card+e)
    (off : ∀ x, x ∉ R → m x = 0) :
    (∑ x, (m x:ℝ) * c x) ≤ r*(∑ x ∈ R, c x : ℕ) +
      (((∑ x ∈ R, c x : ℕ):ℝ)/d+p)*e := by
  rw [← sum_subset (subset_univ R) (fun x _ hx => by
    simp [off x hx] : ∀ x ∈ univ, x ∉ R → (m x:ℝ) * c x = 0)]
  refine (pieces_bound R c dp (min_le_left d p)
    (fun x hx => le_min (size x hx) (cap x hx)) en test).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (Nat.cast_le.mpr (min_le_right _ _))) en)

end
end MultiTotal.Restore
