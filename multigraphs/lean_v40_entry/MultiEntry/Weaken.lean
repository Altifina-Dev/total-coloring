import MultiFactors.Base

/-! Increasing the two tracking errors and restricting the regular-set bound to reserve edges. -/

namespace MultiTotal.Division.Frame

open Finset
open scoped Classical

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {A : Finset E} {k j : ℕ} {b e b' e' η : ℝ}

theorem Track.weaken (h : T.Track A k j b e) (bb : b ≤ b') (ee : e ≤ e') :
    T.Track A k j b' e' := by
  refine ⟨h.regular, fun x hx i => (h.classes x hx i).trans ee,
    fun x hx => (h.bags x hx).trans ee, fun x => (h.degree x).trans ee,
    fun x hx => (h.reps x hx).trans ee, fun x hx i => (h.group x hx i).trans ee,
    fun x hx i => (h.into x hx i).trans ee,
    fun i hi => (h.signs i hi).trans (add_le_add bb ee), ?_, ?_⟩
  · intro I hI
    apply (h.cuts I hI).trans
    apply add_le_add (mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right ee (by unfold Plan.wall; positivity)
  · intro S hs ss
    exact (h.induced S hs ss).trans (mul_le_mul_of_nonneg_right ee (Nat.cast_nonneg _))

theorem Track.reserve_gap [Fintype E] (h : T.Track A k j b e) (bb : b ≤ b')
    (ee : e ≤ T.ε) (o : T.Ground j b' η) (kp : 0 < k) {U : Finset E} (sub : U ⊆ A) :
    ∀ S ⊆ P.X ∪ P.W, S.card ≤ T.n →
      2 * ((G.inside S ∩ U).card:ℝ) ≤ (1-T.g)*k*S.card := by
  intro S hs ss
  apply le_trans _ ((h.weaken bb ee).gap o kp S hs ss)
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) sub))) (by norm_num)

end MultiTotal.Division.Frame
