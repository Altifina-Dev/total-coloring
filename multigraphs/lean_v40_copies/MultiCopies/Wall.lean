import MultiCopies.BaseCounts
import MultiCopies.Plan
import MultiFactors.Track

/-!
Each copied name crosses the chosen cells precisely when its original
crosses the cells in that slice. Charge the additive error of a
nonempty slice to one of its cells. Empty slices contribute zero.
-/

namespace MultiTotal.Layers

open Finset Division
open scoped Classical

variable {V E F K J C : Type} {G : Graph V E} {p : ℕ} [Fintype K]

section Plan

variable (P : Plan G J p) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool)

local notation "Q" => (plan P H real lab)

theorem plan_cell_slice (I : Finset (K × J)) (k : K) (x : V) :
    (∃ i ∈ I, (Q).cell (k,x) = some i) ↔ ∃ i ∈ slice I k, P.cell x = some i := by
  constructor
  · rintro ⟨⟨l,i⟩,hi,eq⟩
    obtain ⟨rfl,hx⟩ := (plan_cell_some P H real lab k l x i).mp eq
    exact ⟨i,(mem_slice _ _ _).mpr hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact ⟨(k,i),(mem_slice _ _ _).mp hi,(plan_cell_some P H real lab k k x i).mpr ⟨rfl,hx⟩⟩

theorem wall_copies (A : Finset E) (I : Finset (K × J)) :
    (Q).wall (copies K F A) I = ∑ k, P.wall A (slice I k) := by
  unfold Plan.wall
  rw [← sum_boole,copies,sum_disjSum,sum_empty,add_zero,sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  have old : (Q).realEdge (.inl (k,e)) = P.realEdge e := rfl
  simp only [graph_a_inl,graph_b_inl,plan_cell_slice,old]

end Plan

variable {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (virt : Finset F)

local notation "Q" => (plan P H real lab)
local notation "D" => (frame T H real lab virt)

theorem frame_cuts {A : Finset E} {d j : ℕ} {b e : ℝ} (en : 0 ≤ e)
    (h : ∀ I : Finset J, I.card ≤ j →
      |P.wall A I/d - P.wall T.A I/T.D| ≤ I.card*b + e*(1 + P.wall T.A I/T.D)) :
    ∀ I : Finset (K × J), I.card ≤ j →
      |(Q).wall (copies K F A) I/d - (Q).wall (D).A I/(D).D| ≤
        I.card*(b+e) + e*(1 + (Q).wall (D).A I/(D).D) := by
  have each (L : Finset J) (small : L.card ≤ j) :
      |P.wall A L/d - P.wall T.A L/T.D| ≤ L.card*(b+e) + e*(P.wall T.A L/T.D) := by
    rcases L.eq_empty_or_nonempty with rfl | ne
    · simp [Plan.wall]
    have pos : (1 : ℝ) ≤ L.card := by exact_mod_cast card_pos.mpr ne
    linarith only [h L small,mul_le_mul_of_nonneg_right pos en]
  intro I small
  change |(Q).wall (copies K F A) I/d - (Q).wall (copies K F T.A) I/T.D| ≤
    I.card*(b+e) + e*(1 + (Q).wall (copies K F T.A) I/T.D)
  rw [wall_copies,wall_copies,Finset.sum_div,Finset.sum_div,← sum_sub_distrib,
    slice_card_sum I,Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun k _ => each (slice I k) ((slice_card_le I k).trans small)).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) en)

end MultiTotal.Layers
