import MultiPick.Support
import MultiSelected.Groups

/-! Consecutive groups inside each mixed core, using the partition of
MultiSelected.Groups. The lower bound on the width now depends on μ.
The whole-core test still uses the ceiling of width divided by d. -/

namespace MultiTotal.Shortcut

open Finset Walk TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d μ : ℕ} {u z γ η L T τ : ℝ} {X : System C S m T τ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (h : Data G R A B S d γ u L μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)

include spec total in
theorem PathEstimates.coreRow (i : I) (c : C) :
    ∑ y ∈ A i ∪ B i, ∑ v, X.R c y v ≤ 4*η*d := by
  rw [(spec.names.2.2 c).2.1]
  simp only [actual_row]
  exact total i

include spec h total small in
theorem PathEstimates.widthRow (i : I) (c : C) :
    ∑ y ∈ A i ∪ B i, ∑ v, X.R c y v ≤ X.t * width (A i) (B i) := by
  refine (spec.coreRow total i c).trans ?_
  rw [← spec.names.1] at small
  linarith only [mul_le_mul_of_nonneg_right small h.dp.le,
    mul_le_mul_of_nonneg_left (h.size i) (X.kernels c).factor_nn]

def PathEstimates.groups (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (h : Data G R A B S d γ u L μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z) : X.Zones (3*X.t*d) where
  core := Group.group (blocks A B) (2*d)
  m _ := d
  k _ := 1
  same := Group.same _ _ h.zones.blocks
  sameCap _ _ _ := rfl
  away y := by
    refine disjoint_left.mpr fun v hv live => ?_
    have mem := Group.subset (blocks A B) (2*d) y hv
    rcases Group.cases_core (blocks A B) y with empty | ⟨hit,_⟩
    · simp [empty] at mem
    obtain ⟨i,_,eq⟩ := mem_image.mp hit
    exact h.zones.out v live i (by rwa [eq])
  size y := by
    have dp := Nat.cast_pos.mp h.dp
    exact_mod_cast Group.size (blocks A B) (2*d) (by positivity) y
  cut c y := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Group.subset (blocks A B) (2*d) y)
      (fun v _ _ => sum_nonneg fun x _ => (X.kernels c).real_nn v x)) ?_
    rcases Group.cases_core (blocks A B) y with empty | ⟨hit,_⟩
    · rw [empty,sum_empty]
      exact mul_nonneg (X.kernels c).factor_nn (Nat.cast_nonneg _)
    obtain ⟨i,_,eq⟩ := mem_image.mp hit
    rw [← eq]
    refine (spec.coreRow total i c).trans (mul_le_mul_of_nonneg_right ?_ h.dp.le)
    rw [← spec.names.1] at small
    have one : (1:ℝ) ≤ μ := by exact_mod_cast h.mp
    have factor : 8*(1/(10*(μ:ℝ))) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [one]
    exact small.trans (mul_le_of_le_one_left (X.kernels c).factor_nn factor)
  positive _ := Nat.one_pos
  budget _ := by simp

theorem PathEstimates.terminals {K : Trial V C m → Prop}
    (terminal : ∀ c y, ((testsAt m c (endsIn ((spec.groups h total small).core y))).filter K).card ≤
        (spec.groups h total small).k y)
    (i : I) (c : C) :
    ((testsAt m c (endsIn (A i ∪ B i))).filter K).card ≤ ⌈width (A i) (B i) / d⌉₊ := by
  have dp : 0 < (d:ℝ) := h.dp
  refine Group.terminal_count (blocks A B) (2*d) h.zones.blocks K c
    (Nat.mul_pos (by decide) (Nat.cast_pos.mp dp))
    _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩) ?_ (terminal c)
  have ceil := (div_le_iff₀ dp).mp (Nat.le_ceil (width (A i) (B i) / d))
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [h.zones.widthSize i,ceil]

end
end MultiTotal.Shortcut
