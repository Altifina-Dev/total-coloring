import TotalColoring.SpreadFinish
import TotalColoring.SpreadWatch

/-! Simultaneous cardinality and matrix bounds for all colors
of the balanced early palette. -/

namespace TotalColoring.Spread

open Finset Kempe Oriented.System
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] {G : SimpleGraph V}
    {fine coarse : Finset (Finset V)} {flip : V → Prop} {U : Finset V}
    {A : Classes G C} {d : ℕ}

structure Bounds (B : Classes G C) (U : Finset V) (w : Fin 3 → V → V → ℝ)
    (sets : Finset (Finset V)) (d : ℕ) : Prop where
  rows : ∀ c x, x ∈ U → B.free c x →
    ∑ i, ∑ y ∈ U.filter (B.free c), w i x y ≤ 6 * 85^4
  size : ∀ c, ∀ S ∈ sets, ((S.filter (B.free c)).card : ℝ) ≤
    2 * 85^4 * (d : ℝ)^((1:ℝ)/3)

theorem simultaneous (grp : Grouping fine coarse flip) (out : ∀ x ∈ U, ∀ S ∈ coarse, x ∉ S)
    (full : A.covers) (hd : 1 ≤ d) (half : d ≤ 2 * Fintype.card C)
    (sets : Finset (Finset V)) (sub : ∀ S ∈ sets, S ⊆ U)
    (few : ∀ x, (sets.filter fun S => x ∈ S).card ≤ d + 1)
    (extra : ∀ S ∈ sets, (∑ x, (misses A x : ℝ) * watchWeight d S x) ≤ 3 * d)
    (w : Fin 3 → V → V → ℝ) (symm : ∀ i x y, w i x y = w i y x)
    (range : ∀ i x y, 0 ≤ w i x y ∧ w i x y ≤ 1)
    (rows : ∀ x ∈ U, 0 < misses A x → ∑ i, mass A U (w i x) ≤ 3 * d) :
    ∃ B : Classes G C, B.covers ∧ Smooth B fine coarse flip ∧ Bounds B U w sets d := by
  let T := watch sets few hd w symm range
  have fit : Fits A U T (3 * d) := by
    constructor
    · intro i x hx pos
      refine le_trans ?_ (rows x hx pos)
      exact single_le_sum (f := fun j => mass A U (w j x))
        (fun j _ => sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (range j x y).1)
        (mem_univ i)
    · intro i
      refine le_trans ?_ (extra i.val i.property)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ U) fun y _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (T.other i y).1
  have enough : (3:ℝ) * d ≤ 6 * Fintype.card C := by
    have le : (d : ℝ) ≤ 2 * Fintype.card C := by exact_mod_cast half
    linarith only [le]
  obtain ⟨B, bf, bg, every⟩ := spread grp out full (by omega) (fit.mono enough)
  refine ⟨B,bf,bg,⟨?_,?_⟩⟩
  · intro c x hx free
    exact (sum_le_sum (s := univ) (fun j _ => (every c).rows j x hx free)).trans
      (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
  · intro c S hs
    have eq : S.filter (B.free c) = S ∩ U.filter (B.free c) := by
      ext x
      simp only [mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.1, sub S hs h.1, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
    rw [eq]
    exact watch_card hd S _ ((every c).extra ⟨S,hs⟩)

end
end TotalColoring.Spread
