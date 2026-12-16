import MultiShortcut.Match
import MultiShortcut.Data
import MultiStep.Free
import TotalColoring.Damping

/-! Proposition 14.7. Occupancy of the whole core bounds the number
of occupied vertices on its larger side. This pays for the imbalance
of a pair and guarantees at least two free vertices on an ordinary
core. Both matching and reserve then have the same row loss bound. -/

namespace MultiTotal.Shortcut

open Finset Matrix Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {R U : Finset E}

theorem signed_gap (G : Graph V E) (U : Finset E) (hm : G.Matching U) (A B : Finset V)
    (diff : |hits G U A - hits G U B - ((A.card:ℝ) - B.card)| ≤ 2) :
    |(∑ x ∈ A, freeMass G U x) - ∑ x ∈ B, freeMass G U x| ≤ 2 := by
  rw [free_sum G U hm,free_sum G U hm]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp diff).2],
    by linarith only [(abs_le.mp diff).1]⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem hits_mono (G : Graph V E) (U : Finset E) {X Y : Finset V} (sub : X ⊆ Y) :
    hits G U X ≤ hits G U Y :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))

namespace Data

variable [DecidableEq V] [Fintype I] {A B : I → Finset V} {S : Finset V}
    {d γ u L b₀ σ z b : ℝ} {μ : ℕ} (h : Data G R A B S d γ u L μ)

include h

omit [Fintype I] in
theorem error_nn : 0 ≤ error d γ L μ :=
  le_max_of_le_left (div_nonneg (by norm_num) (mul_pos h.gp h.dp).le)

omit [Fintype I] in
theorem free_lower (hm : G.Matching U)
    (occ : ∀ i, hits G U (A i ∪ B i) ≤ 2*b₀*d) (tiny : 2*b₀ ≤ 1/(10*(μ:ℝ))) (i : I) :
    7*(1/(10*(μ:ℝ)))*d ≤
      max (∑ x ∈ A i, freeMass G U x) (∑ x ∈ B i, freeMass G U x) := by
  rw [free_sum G U hm,free_sum G U hm]
  have pay := (occ i).trans (mul_le_mul_of_nonneg_right tiny h.dp.le)
  have size := h.size i
  rw [width] at size
  rcases le_total ((A i).card:ℝ) (B i).card with le | le
  · rw [max_eq_right le] at size
    apply le_max_of_le_right
    have est := (hits_mono G U subset_union_right).trans pay
    linarith only [size,est]
  · rw [max_eq_left le] at size
    apply le_max_of_le_left
    have est := (hits_mono G U subset_union_left).trans pay
    linarith only [size,est]

theorem match_law (hm : G.Matching U)
    (occ : ∀ i, hits G U (A i ∪ B i) ≤ 2*b₀*d)
    (gap : ∀ i, (B i).Nonempty →
      |(∑ x ∈ A i, freeMass G U x) - ∑ x ∈ B i, freeMass G U x| ≤ 2)
    (tiny : 2*b₀ ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d) :
    MatchingLaw G U A B S (error d γ L μ) := by
  have enough := h.free_lower hm occ tiny
  have large (i : I) :
      1 < max (∑ x ∈ A i, freeMass G U x) (∑ x ∈ B i, freeMass G U x) := by
    linarith only [enough i,room]
  refine matching_law G U A B S hm h.zones h.error_nn ?_ (fun i _ =>
    zero_lt_one.trans (large i)) ?_
  · intro i ord
    have hi := large i
    rw [ord,sum_empty,max_eq_left (sum_nonneg fun x _ => (freeMass_range G U hm x).1)] at hi
    exact hi
  · intro i pair
    have mp := h.mp
    have dp := h.dp
    have low := (zero_lt_one.trans (large i)).le
    have pay := mul_le_mul_of_nonneg_right h.large low
    refine (gap i pair).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right (5/(γ*d)) (L/(2*(1/(10*(μ:ℝ)))*d))) low))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [enough i,room,pay]

local notation "T" => actual G R u
local notation "K" => extra A B (remain (T))

theorem jump_from_law (m : MatchingLaw G U A B S (error d γ L μ))
    (sp : 0 < σ) (sl : σ ≤ 1) (zn : 0 ≤ z) (zl : z ≤ 1) (bn : 0 ≤ b)
    (few : ∀ x, ∃ Z : Finset V, (Z.card:ℝ) ≤ b ∧
      ∀ y, ¬ matchGood G U S y → y ∉ Z → (T) x y = 0) :
    JumpData S (matching G U A B) (T) (K) (matchGood G U S)
      σ z (error d γ L μ) b (100*(μ:ℝ)/(γ*d)) := by
  have k := extra_nonneg A B (remain (T)) h.nn
  refine ⟨sp,sl,zn,zl,h.error_nn,bn,
    div_nonneg (by positivity) (mul_pos h.gp h.dp).le,
    m.kernel.nn,h.base_kernel.nn,k,m.kernel.sym,h.base_kernel.sym,extra_sym _ _ _,
    m.kernel.row,m.lower,?_,?_,fun x hx => extra_off A B _ (h.zones.out x hx),
    fun y bad => by_contra fun ny => bad fun hy => (ny hy).elim,?_,few⟩
  · intro x
    simpa only [reserve,Matrix.add_apply,sum_add_distrib] using h.rows.1.row x
  · intro x
    simpa only [reserve,Matrix.add_apply,sum_add_distrib] using h.rows.2 x
  · exact fun x y => (le_add_of_nonneg_right (k x y)).trans (h.cap x y)

theorem jump (hm : G.Matching U)
    (occ : ∀ i, hits G U (A i ∪ B i) ≤ 2*b₀*d)
    (gap : ∀ i, (B i).Nonempty →
      |(∑ x ∈ A i, freeMass G U x) - ∑ x ∈ B i, freeMass G U x| ≤ 2)
    (tiny : 2*b₀ ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d)
    (sp : 0 < σ) (sl : σ ≤ 1) (zn : 0 ≤ z) (zl : z ≤ 1) (bn : 0 ≤ b)
    (few : ∀ x, ∃ Z : Finset V, (Z.card:ℝ) ≤ b ∧
      ∀ y, ¬ matchGood G U S y → y ∉ Z → (T) x y = 0) :
    JumpData S (matching G U A B) (T) (K) (matchGood G U S)
      σ z (error d γ L μ) b (100*(μ:ℝ)/(γ*d)) :=
  h.jump_from_law (h.match_law hm occ gap tiny room) sp sl zn zl bn few

end Data
end
end MultiTotal.Shortcut
