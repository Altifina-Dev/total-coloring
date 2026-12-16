import MultiFactors.Track
import MultiFactors.Names

/-! A tracked division keeps enough edges to the home group of each
high vertex. Its normalized degree and bag bounds also certify the
starting margins for the next division. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {F : Finset E} {k j : ℕ} {b e z : ℝ}

theorem Track.cells [Fintype E] (h : T.Track F k j b T.ε)
    (kp : 0 < k) (mp : 0 < T.μ) (dp : 0 < T.D) (pad : T.pad ⊆ P.X)
    (reg : ∀ x ∈ P.X ∪ P.W, (G.star T.A x).card = T.D)
    (mult : ∀ x ∈ P.X ∪ P.W, ∀ y ∈ P.X ∪ P.W, (G.bundle x y ∩ T.A).card ≤ T.μ)
    (start : ∀ i, ∀ x ∈ assigned P i,
      3 * (T.D:ℝ) ≤ 16 * (T.μ:ℝ) * P.count T.A (.group x i))
    (small : 80 * (T.μ:ℝ) * T.ε ≤ 1) :
    (T.cells F k).Valid := by
  refine ⟨?_,?_,?_,?_,?_,reg,mult⟩
  · intro i x hx
    exact mem_union_right _ (mem_filter.mp hx).1
  · intro i
    exact disjoint_left.mpr fun _ hx hp =>
      disjoint_left.mp P.sep (pad hp) (mem_filter.mp hx).1
  · intro i l x hi hl
    exact Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hl).2)
  · intro i x hx a ha
    obtain ⟨hit,_,out,cell⟩ := mem_filter.mp ha
    refine ⟨hit,(T.mem_B i _).mpr ?_⟩
    exact ⟨out,cell.trans (mem_filter.mp hx).2⟩
  · intro i x hx
    change x ∈ assigned P i at hx
    have old : (3:ℝ) ≤ 16 * T.μ * ((P.count T.A (.group x i):ℝ)/T.D) := by
      rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr dp)]
      exact start i x hx
    have step := mul_le_mul_of_nonneg_left
      (abs_le.mp (h.group x (.inr (mem_filter.mp hx).1) i)).1
      (Nat.cast_pos (α := ℝ) |>.mpr mp).le
    have lower : (7:ℝ) ≤ 40 * T.μ * ((P.count F (.group x i):ℝ)/k) := by
      linarith only [old,step,small]
    rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr kp)] at lower
    rw [T.home_count i hx]
    exact lower

theorem Track.margins (h : T.Track F k j b e)
    (kp : 0 < k) (_dp : 0 < T.D)
    (bags : ∀ x ∈ P.W, 2*z+e ≤ ((P.bag T.A x).card:ℝ)/T.D)
    (rep : ∀ x, x ∉ P.X → x ∉ P.W → ((G.star T.A x).card:ℝ)/T.D + e ≤ 1-z) :
    P.Margins F k z := by
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  refine ⟨h.regular,?_,?_⟩
  · intro x nx nw
    apply (div_le_iff₀ pos).mp
    linarith only [rep x nx nw,(abs_le.mp (h.degree x)).2]
  · intro x hx
    apply (le_div_iff₀ pos).mp
    linarith only [bags x hx,(abs_le.mp (h.bags x hx)).1]

end MultiTotal.Division.Frame
