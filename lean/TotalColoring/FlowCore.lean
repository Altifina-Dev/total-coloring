import TotalColoring.FlowCoreBound
import TotalColoring.KernelInput

/-! Section 7, Step 4. Index tests by whole paired cores to avoid
charging both orientations. Half the core size is bounded by the
larger part size in either orientation. -/

namespace TotalColoring.Host.Parts

open Finset Flow
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]
    (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℝ} {d n : ℕ} [DecidableEq (P.Vertex G L d)]
    {S : C → Finset (P.Vertex G L d)}

def OrdinaryCounts (κ : ℝ) (x : Index S → Pick (P.Vertex G L d) n) : Prop :=
  ∀ i, P.opposite i ≠ i →
    (∀ c, (coreColor x (P.originalCore G L d i) c).card < 10 * ⌈P.width i / d⌉₊) ∧
    ((coreAll x (P.originalCore G L d i)).card : ℝ) < κ * P.width i / 2

namespace WalkInput

variable {P G} {γ η τ κ : ℝ} {N j : ℕ} {R : P.Rows G L d}
    {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)

include h

theorem ordinary_counts (T : Flow.Table S n) (cap : T.EndCap (τ / d))
    (rd : Fintype.card C ≤ d) (tn : 0 ≤ τ) (tp : τ ≤ 1 / 4) (small : 100 * τ ≤ κ)
    (big : 40 ≤ κ * d) : Counts T.law (1/128) (P.OrdinaryCounts G κ) := by
  let K := P.pairedCores G L d
  let m (X : K) := (X.val.card : ℝ) / 2
  have dims (i : I) (hi : P.opposite i ≠ i) :
      (d : ℝ) / 2 ≤ ((P.originalCore G L d i).card : ℝ) / 2 ∧
      ((P.originalCore G L d i).card : ℝ) / 2 ≤ P.width i := by
    rw [originalCore, card_union_of_disjoint (P.paired_disjoint G L d i hi), Nat.cast_add]
    simp only [originalPart, card_map]
    constructor
    · linarith only [h.sizes.low i hi, h.sizes.low _ (P.inv.injective.ne hi),
        Nat.cast_nonneg (α := ℝ) d]
    · unfold width
      exact div_le_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mpr
        (by rw [mul_two]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  have kp : 0 < κ := pos_of_mul_pos_left (show 0 < κ * d by linarith only [big])
    (Nat.cast_nonneg d)
  have large (X : K) : 20 ≤ κ * m X := by
    obtain ⟨X, hX⟩ := X
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX
    exact le_trans (show 20 ≤ κ * (d / 2 : ℝ) by linarith only [big])
      (mul_le_mul_of_nonneg_left (dims i.val i.property).1 kp.le)
  obtain ⟨J, _, H, k, t, expected, pos, room, fee, ok⟩ :=
    T.core_counts_scale K m (P.grouping G L d).cores cap h.ready.pos rd tn tp small
      (fun X => by unfold m; linarith) large
  refine ⟨J, inferInstance, H, k, t, expected, pos, room, fee, ?_⟩
  intro x hx tests i hi
  let X : K := ⟨P.originalCore G L d i, P.originalCore_mem G L d i hi⟩
  have mp : 0 < m X := lt_of_lt_of_le (half_pos (Nat.cast_pos.mpr h.ready.pos)) (dims i hi).1
  obtain ⟨each, total⟩ := (ok x hx tests).strict X h.ready.pos mp kp
  have le : m X ≤ P.width i := (dims i hi).2
  refine ⟨fun c => lt_of_lt_of_le (each c) ?_, lt_of_lt_of_le total ?_⟩
  · exact Nat.mul_le_mul_left 10 (Nat.ceil_mono (div_le_div_of_nonneg_right le
      (Nat.cast_nonneg d)))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le kp.le) (by norm_num)

end WalkInput
end TotalColoring.Host.Parts
