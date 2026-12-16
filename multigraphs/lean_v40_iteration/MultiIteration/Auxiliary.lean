import MultiFactors.Estimates
import Mathlib.Data.Finset.Sum

/-! Record the private auxiliary names by their ordered endpoints.
At a vertex, the matching property makes this projection injective
on the selected star, including when both orientations were available. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Rounding
open scoped Classical
noncomputable section

def pairStar {V : Type} [DecidableEq V] (D : Finset (V × V)) (x : V) :=
  D.filter fun t => t.1 = x ∨ t.2 = x

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] {T : Frame P C}
    {k n N : ℕ} {F : Fin n → Finset E}
    {H : Finset (Finset V)} {W U : Finset (Finset E)}
    (s : T.Selection F k N H W U)

def pairs (c : Fin n) : Finset (V × V) :=
  (s.M c).toRight.image fun r => r.2.val

theorem pairs_spec (c : Fin n) (x y : V) (hxy : (x,y) ∈ pairs s c) :
    x ≠ y ∧ ∃ i, x ∈ (T.layer T.A T.D).B i ∧ y ∈ (T.layer T.A T.D).B i ∧
      ((part P i false).Nonempty →
        (x ∈ part P i true ∧ y ∈ part P i false) ∨
        (x ∈ part P i false ∧ y ∈ part P i true)) := by
  obtain ⟨r,_,eq⟩ := mem_image.mp hxy
  have ne := r.2.property.1
  have info := pool_auxiliary G (T.layers F k) s.law r.1 r.2
  rw [eq] at ne info
  exact ⟨ne,info⟩

theorem pair_star (c : Fin n) (x : V) :
    (G.star (s.kept c) x).card + (pairStar (pairs s c) x).card =
      ((pool G (T.layers F k) s.law).star (s.M c) x).card := by
  let M := (pool G (T.layers F k) s.law).star (s.M c) x
  have left : G.star (s.kept c) x = M.toLeft := by
    ext e
    simp [M,Selection.kept,Graph.Inc,pool]
  have right : pairStar (pairs s c) x = M.toRight.image (fun r => r.2.val) := by
    ext t
    simp only [pairStar,pairs,mem_filter,mem_image,mem_toRight,M,Graph.mem_star]
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,inc⟩
      exact ⟨r,⟨hr,inc⟩,rfl⟩
    · rintro ⟨r,⟨hr,inc⟩,rfl⟩
      exact ⟨⟨r,hr,rfl⟩,inc⟩
  have small : M.toRight.card ≤ 1 := card_toRight_le.trans ((s.rounded.good c).2 x)
  rw [left,right,card_image_of_injOn ?_]
  · exact card_toLeft_add_card_toRight
  · exact fun a ha b hb _ => card_le_one.mp small a ha b hb

theorem pair_bound (c : Fin n) (x : V) :
    (G.star (s.kept c) x).card + (pairStar (pairs s c) x).card ≤ 1 :=
  (pair_star s c x).trans_le ((s.rounded.good c).2 x)

theorem auxiliary_losses (c : Fin n) (Y : Finset V) :
    (∑ x ∈ Y, (1 - ((G.star (s.kept c) x).card:ℝ) - (pairStar (pairs s c) x).card)) =
      TotalColoring.Round.losses ((pool G (T.layers F k) s.law).view (s.M c)) Y := by
  let Q := pool G (T.layers F k) s.law
  calc
    _ = ∑ x ∈ Y, if Q.star (s.M c) x = ∅ then (1:ℝ) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [sub_sub,← Nat.cast_add,pair_star s c x]
      change 1 - ((Q.star (s.M c) x).card:ℝ) = _
      by_cases empty : Q.star (s.M c) x = ∅
      · simp [empty]
      have one : (Q.star (s.M c) x).card = 1 :=
        le_antisymm ((s.rounded.good c).2 x) (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
      simp [empty,one]
    _ = _ := by simp only [Q,TotalColoring.Round.losses,Graph.view_free,sum_boole]

end
end MultiTotal.Iteration
