import TotalColoring.ContactDeletion

/-!
# Weight of paths sharing a medium contact

A path has at most two ends, each with contact weights summing to
at most one. Thus at most 2/t parts have a medium contact with it.
For each such part the other paths in its colour have weight at most
m/t because every one contributes at least t to its light load.
-/

namespace TotalColoring.Selection.ContactData

open Finset
open scoped Classical
noncomputable section

variable {P V C S : Type} (D : ContactData P V C S)

section Parts

variable [Fintype S]

def mediumParts (p : P) := univ.filter (fun s => ∃ v ∈ D.ends p, D.medium s v)

theorem mediumParts_card (ht : 0 < D.t) (rows : ∀ v, ∑ s, D.weight s v ≤ 1) (p : P) :
    ((D.mediumParts p).card : ℝ) ≤ 2 / D.t := by
  apply (le_div_iff₀ ht).mpr
  calc
    _ = ∑ _s ∈ D.mediumParts p, D.t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ D.mediumParts p, ∑ v ∈ D.ends p, D.weight s v := by
      apply sum_le_sum
      intro s hs
      obtain ⟨v, hv, hm⟩ := (mem_filter.mp hs).2
      exact hm.1.le.trans (single_le_sum (f := D.weight s) (fun u _ => D.nonneg s u) hv)
    _ ≤ ∑ s, ∑ v ∈ D.ends p, D.weight s v :=
      sum_le_univ_sum_of_nonneg fun s => sum_nonneg fun v _ => D.nonneg s v
    _ ≤ ∑ _v ∈ D.ends p, (1 : ℝ) := by
      rw [sum_comm]
      exact sum_le_sum fun v _ => rows v
    _ ≤ 2 := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast D.pair p

end Parts

variable [DecidableEq C]

theorem charge_mono (c : C) (s : S) {r r' : ℝ} (le : r ≤ r') (p : P) :
    D.charge c s r p ≤ D.charge c s r' p := by
  unfold charge
  split
  · apply sum_le_sum
    intro v _
    by_cases h : D.weight s v ≤ r
    · rw [ite_eq_left h, ite_eq_left (h.trans le)]
    · rw [ite_eq_right h]
      split
      · exact D.nonneg s v
      · exact le_rfl
  · exact le_rfl

theorem medium_charge {p : P} {c : C} {s : S} {v : V}
    (hc : D.col p = c) (hv : v ∈ D.ends p) (hm : D.medium s v) :
    D.t ≤ D.charge c s D.θ p := by
  rw [charge, ite_eq_left hc]
  refine hm.1.le.trans ?_
  have one := single_le_sum (f := fun u => if D.weight s u ≤ D.θ then D.weight s u else 0)
    (fun u _ => by split <;> first | exact D.nonneg s u | exact le_rfl) hv
  rwa [ite_eq_left hm.2] at one

variable [Fintype P] (w : P → ℝ) {m : ℝ}

theorem small_mass (nn : ∀ q, 0 ≤ w q)
    (mass : ∀ c s, ∑ p, D.charge c s D.θ p * w p ≤ m) (c : C) (s : S) :
    ∑ p, D.charge c s D.t p * w p ≤ m :=
  (sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    (D.charge_mono c s D.ordered p) (nn p)).trans (mass c s)

theorem medium_mass (nn : ∀ q, 0 ≤ w q) (ht : 0 < D.t)
    (mass : ∀ c s, ∑ p, D.charge c s D.θ p * w p ≤ m) (c : C) (s : S) :
    ∑ q ∈ univ.filter (fun q => D.col q = c ∧ ∃ v ∈ D.ends q, D.medium s v), w q ≤
      m / D.t := by
  apply (le_div_iff₀ ht).mpr
  rw [sum_mul]
  refine le_trans ?_ (mass c s)
  rw [sum_filter]
  apply sum_le_sum
  intro q _
  split
  · rename_i h
    obtain ⟨hc, v, hv, hm⟩ := h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (D.medium_charge hc hv hm) (nn q)
  · exact mul_nonneg (D.charge_nonneg c s D.θ q) (nn q)

theorem mask_mass [Fintype S] (nn : ∀ q, 0 ≤ w q) (ht : 0 < D.t) (hm : 0 ≤ m)
    (rows : ∀ v, ∑ s, D.weight s v ≤ 1)
    (mass : ∀ c s, ∑ p, D.charge c s D.θ p * w p ≤ m) (p : P) :
    ∑ q ∈ D.mask p, w q ≤ 2 * m / D.t ^ 2 := by
  let row (s : S) := univ.filter (fun q =>
    D.col q = D.col p ∧ ∃ v ∈ D.ends q, D.medium s v)
  have cover (q : P) (h : q ∈ D.mask p) : ∃ s ∈ D.mediumParts p, q ∈ row s := by
    obtain ⟨hc, s, hp, hq⟩ := D.mem_mask.mp h
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, hp⟩, mem_filter.mpr ⟨mem_univ _, hc, hq⟩⟩
  refine (row_cover _ _ row w nn cover
    (fun s _ => D.medium_mass w nn ht mass (D.col p) s)).trans ?_
  refine (mul_le_mul_of_nonneg_right (D.mediumParts_card ht rows p) (div_nonneg hm ht.le)).trans_eq ?_
  rw [div_mul_div_comm, sq]

end
end TotalColoring.Selection.ContactData
