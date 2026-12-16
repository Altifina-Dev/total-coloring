import MultiComparison.Sizes
import MultiTotal.OddCut

/-! Lower bounds on the auxiliary cut, by expanding a whole
region back to the original graph. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype U] [DecidableEq U] (H : Graph U B)


variable {T H} {c : C} {I : Finset J} {X : Finset V} [Fintype E]

theorem Ground.one_copy {j : ℕ} {b η : ℝ} (o : T.Ground j b η)
    (r : Region (T.copies T.A T.D) I X) : ∃ c, Trace.Same T I X c := by
  obtain ⟨i,hi⟩ := r.group
  have pos := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 10000) o.mp) (o.left i)
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have hb : x ∈ (T.layer T.A T.D).B i := mem_union_left _ hx
  exact ⟨T.tag x,fun _ hy => r.copy _ hy _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hb⟩))⟩

namespace Trace

variable [Fintype B] (Z : T.Trace H c)
include Z

theorem odd_cut (r : Region (T.copies T.A T.D) I X) (same : Same T I X c)
    (parity : ∀ i, ((T.layer T.A T.D).B i).card % 2 = T.size i % 2)
    (dp : 0 < T.D) (degree : H.delta = T.D) (odd : H.OddCuts)
    (h : Odd ((T.layer T.A T.D).reps I ∪ X).card) :
    1 - (T.layer T.A T.D).volume I - (X.card:ℝ)/T.D ≤
      cut G T.A ((T.layer T.A T.D).reps I ∪ X) / T.D := by
  have lower := odd _ (Z.odd r same parity h)
  rw [Z.card r same,degree] at lower
  have real : (T.D:ℝ)+1 ≤ (X.card:ℝ) + ((∑ i ∈ I, T.size i:ℕ):ℝ) +
      (H.boundary (Z.expand I X)).card := by exact_mod_cast lower
  change 1 - ((∑ i ∈ I, T.size i:ℕ):ℝ)/T.D - (X.card:ℝ)/T.D ≤ _
  have pos := Nat.cast_pos (α := ℝ) |>.mpr dp
  rw [le_div_iff₀ pos,sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne']
  linarith only [real,Z.cut_le I (out_region r)]

theorem density_cut (r : Region (T.copies T.A T.D) I X) (same : Same T I X c)
    (dp : 0 < T.D) (reg : ∀ x, H.deg x = T.D)
    {β : ℝ} (bp : 0 < β) (scale : T.wide * T.μ ≤ β * (0.001*T.D))
    (many : (0.001:ℝ) * T.D ≤ (T.μ:ℝ)*X.card) (mp : 0 < T.μ)
    (gap : 2 * ((H.inside (Z.expand I X)).card:ℝ) ≤
      (1-β)*T.D*(Z.expand I X).card) :
    T.wide ≤ cut G T.A ((T.layer T.A T.D).reps I ∪ X) / T.D := by
  have deg : (Z.expand I X).card * T.D = 2 * (H.inside (Z.expand I X)).card +
      (H.boundary (Z.expand I X)).card := by simpa [reg] using H.sum_inside (Z.expand I X)
  have real : ((Z.expand I X).card:ℝ) * T.D = 2 * (H.inside (Z.expand I X)).card +
      (H.boundary (Z.expand I X)).card := by exact_mod_cast deg
  have wide : T.wide ≤ β * X.card := by
    apply (mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr mp)).mp
    rw [mul_right_comm β]
    exact scale.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left many bp.le)
  have le : (X.card:ℝ) ≤ (Z.expand I X).card :=
    Nat.cast_le.mpr ((Nat.le_add_right _ _).trans_eq (Z.card r same).symm)
  rw [le_div_iff₀ (Nat.cast_pos.mpr dp)]
  exact (mul_le_mul_of_nonneg_right (wide.trans (mul_le_mul_of_nonneg_left le bp.le))
    (Nat.cast_nonneg _)).trans (by linarith only [real,gap,Z.cut_le I (out_region r)])

end Trace

end
end MultiTotal.Division.Frame
