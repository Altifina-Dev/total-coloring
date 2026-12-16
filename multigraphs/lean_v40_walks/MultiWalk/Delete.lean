import MultiWalk.Actual
import TotalColoring.Damping

/-!
## Deleting protected edge names

The row loss is paid only for deleted names incident to the source.
Shortcuts stay available and the same sets of exceptional neighbors
still cover the missed vertices reachable by actual steps.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk

variable {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (R F : Finset E) {u : ℝ} {M K : Matrix V V ℝ}

private theorem clean_weights (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (x y : V)
    (pos : 0 < a * actual G (R \ F) u x y + b * K x y) :
    (∃ e ∈ R, e ∉ F ∧ e ∈ G.bundle x y) ∨ 0 < K x y := by
  by_cases hit : ((R \ F) ∩ G.bundle x y).Nonempty
  · obtain ⟨e, he⟩ := hit
    obtain ⟨hr, hxy⟩ := mem_inter.mp he
    exact Or.inl ⟨e, (mem_sdiff.mp hr).1, (mem_sdiff.mp hr).2, hxy⟩
  right
  have zero : actual G (R \ F) u x y = 0 := by
    rw [actual_apply, not_nonempty_iff_eq_empty.mp hit, card_empty, Nat.cast_zero, zero_div]
  rw [zero, mul_zero, zero_add] at pos
  exact pos_of_mul_pos_right pos hb

theorem clean_jump (x y : V) (pos : 0 < (actual G (R \ F) u + K) x y) :
    (∃ e ∈ R, e ∉ F ∧ e ∈ G.bundle x y) ∨ 0 < K x y := by
  apply clean_weights G R F (u := u) 1 zero_le_one x y
  simpa only [one_mul, Matrix.add_apply] using pos

variable [Fintype V] {S : Finset V} {good : V → Prop} {σ t δ b p f : ℝ}

theorem clean_damped (data : JumpData S M (actual G R u) K good σ t δ b p)
    (x y : V) (pos : 0 < damped (actual G (R \ F) u) K σ t x y) :
    (∃ e ∈ R, e ∉ F ∧ e ∈ G.bundle x y) ∨ 0 < K x y := by
  apply clean_weights G R F (u := u) (1 - σ)
    (sub_nonneg.mpr (data.factor.trans data.stop_le)) x y
  simpa only [damped, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using pos

theorem actual_delete_loss (up : 0 ≤ u) (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f) (x : V) :
    (∑ y, actual G R u x y) ≤ (∑ y, actual G (R \ F) u x y) + f / u := by
  have sub : G.star R x ⊆ G.star (R \ F) x ∪ G.star F x := by
    intro e he
    obtain ⟨hr, hx⟩ := (G.mem_star).mp he
    by_cases h : e ∈ F
    · exact mem_union_right _ ((G.mem_star).mpr ⟨h, hx⟩)
    exact mem_union_left _ ((G.mem_star).mpr ⟨mem_sdiff.mpr ⟨hr, h⟩, hx⟩)
  rw [actual_row, actual_row, ← add_div]
  apply div_le_div_of_nonneg_right _ up
  refine le_trans ?_ (add_le_add le_rfl (fee x))
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))

theorem delete (up : 0 < u) (data : JumpData S M (actual G R u) K good σ t δ b p)
    (fn : 0 ≤ f) (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f) :
    JumpData S M (actual G (R \ F) u) K good σ t (δ + f / u) b p := by
  have loss := div_nonneg fn up.le
  have mono := actual_mono G up.le (sdiff_subset : R \ F ⊆ R)
  refine ⟨data.stop_pos, data.stop_le, data.factor_nn, data.factor_le,
    add_nonneg data.deficit loss, data.count_nn, data.cap_nn, data.match_nn,
    actual_nonneg G _ up.le, data.short_nn, data.match_sym, actual_sym G _ _,
    data.short_sym, data.match_le, ?_, ?_, ?_, data.no_short, data.missed,
    fun x y => (mono x y).trans (data.cap x y), ?_⟩
  · intro x hx
    exact (sub_le_sub_left (le_add_of_nonneg_right loss) _).trans (data.match_ge x hx)
  · intro x
    exact (add_le_add (sum_le_sum fun y _ => mono x y) le_rfl).trans (data.upper x)
  · intro x
    linarith only [data.lower x, actual_delete_loss G R F up.le fee x]
  · intro x
    obtain ⟨T, size, support⟩ := data.few x
    refine ⟨T, size, fun y hy out => le_antisymm ?_ (actual_nonneg G _ up.le x y)⟩
    exact (mono x y).trans_eq (support y hy out)

end MultiTotal.Walk
