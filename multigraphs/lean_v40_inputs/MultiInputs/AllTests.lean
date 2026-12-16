import MultiInputs.Regular
import MultiInputs.PadSize
import MultiPrepare.Sites
import MultiTransition.CellSupply

/-! The tests selected after the reserve include the prescribed
family, both kinds of neighborhoods and both sides of every
padding block, including ordinary cores. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare Division Division.Frame Iteration
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

variable [DecidableRel G.underlying.Adj] {n m j a : ℕ} {α : ℕ → ℝ} {β γ ρ ξ g b η z : ℝ}
    {Y : G.Extraction d n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}

set_option maxHeartbeats 1000000 in
theorem all_tests
    (ready : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (mult : (G.padHost C.pads Q).mu ≤ μ)
    (lay : R.frame.Layout Y Z₀ η θ) (sz : R.frame.n = N*d)
    (s : Parameters μ N j g b η θ z β γ) (dp : 2 ≤ d) (np : 8 ≤ N)
    (X : Finset (Finset (B.Point (C.Aux G N d))))
    (xs : ∀ U ∈ X, U ⊆ R.regularSet ∧ U.card ≤ d)
    (xf : ∀ x, (X.filter fun U => x ∈ U).card ≤ d^a) :
    ∃ H, X ⊆ H ∧ R.neighborhoods ⊆ H ∧
      Regular R.plan (left B N) (right B N) H d N (a+6) := by
  have sm : 8*θ ≤ 1 := (s.cap.le.trans (min_le_left _ _)).trans (by norm_num)
  obtain ⟨_,_,_,few,_,_,_,_,_⟩ := R.tests reg mult sm dp s.np sz
  have eq : R.regularSet = R.plan.X ∪ R.plan.W := by
    ext x
    simp only [Setup.regularSet,mem_union]
  have ys := R.tests_small reg sm
  rw [eq] at xs ys
  refine make_all_tests R.plan _ _ dp s.np ?_ ?_ (sepL B N) (sepZ B N) ?_
    X R.neighborhoods xs xf ys ?_
  · intro i
    exact ⟨(left_pad B N i).trans (R.pad_sub.trans subset_union_left),
      high B N ready bounds i⟩
  · intro i
    exact ⟨(right_pad B N i).trans (R.pad_sub.trans subset_union_left),
      (order B N ready bounds i).trans (high B N ready bounds i)⟩
  · intro i
    have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr s.mp
    have narrow := (lt_div_iff₀ (by positivity : 0 < 2*(μ:ℝ))).mp
      (lt_of_le_of_lt (le_add_of_nonneg_left s.bn) s.room)
    have pay : 11*(μ:ℝ)*η ≤ N := by
      have nr : (8:ℝ) ≤ N := by exact_mod_cast np
      linarith only [narrow,nr]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact (Entry.high_bound R.frame lay s.en i).trans
      (mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg _))

  · intro x
    refine le_trans (le_of_eq ?_) (few x)
    apply congrArg Finset.card
    ext U
    simp only [mem_filter]

end
end MultiTotal.Inputs
