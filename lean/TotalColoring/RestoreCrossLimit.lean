import TotalColoring.RestoreLayout

/-! The two boundary counts and the imbalance in the number of
requests bound the incidences left for other copies. The bound is
linear in the width and in the number of stages. -/

namespace TotalColoring.Restore

open Finset Split Round
open scoped Classical
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K]
    {D G W M : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel W.Adj]
    [DecidableRel M.Adj] {A : Finset (Finset V)} {Y Z U : K → Finset V}
    {X : V → Finset V} {d N t r p j : ℕ} {u b L γ : ℝ}
    {J : Fin r → SimpleGraph V} {R : Finset (V × V)}

def slope (Y Z U : Finset V) (X : V → Finset V) (N : ℕ) (b : ℝ) :=
  |Y.card / (N : ℝ) - Z.card / (N : ℝ)| + 2 * ((arcs U X).card / (N : ℝ)) / b

def toll (U : Finset V) (d : ℕ) (b : ℝ) :=
  36 * err d + ((d : ℝ) + U.card) * (17 * err d) / b

theorem cross_limit (lay : Layout D A Y Z U X d p N γ)
    (pick : Picked G A d N j t r L J)
    (cut : Pruned M W A (boundary U X) (requests J) (t-r) d u b R)
    (pos : 0 < b) (sub : W ≤ D) (k : K) :
    |((∑ x ∈ Y k, deficit R x : ℕ) : ℝ) - (∑ x ∈ Z k, deficit R x : ℕ)| ≤
      r * slope (Y k) (Z k) (U k) X N b + toll (U k) d b := by
  have forwards := (arcs_measured (U k) X (lay.levels k) (fun x _ => lay.row_bound x)
    le_rfl).bound pick pos
  have backwards := (reverse_measured (U k) X (lay.rows k) le_rfl).bound pick pos
  have a := cut.2.2.2 _ (arcs_mem_boundary U X k)
  have c := cut.2.2.2 _ (reverse_mem_boundary U X k)
  have count := cut.1.imbalance (Y k) (Z k) _ _ (lay.sides.sep k k)
    (boundary_cover _ _ _ _ sub (lay.cover k))
  have same : (reverse (U k) X).card = (arcs (U k) X).card := by
    rw [arcs_card, reverse_card]
  rw [same] at backwards
  simp only [Nat.cast_sum] at count ⊢
  have l := pick.requests_near (lay.left k)
  have z := pick.requests_near (lay.right k)
  let δ := (Y k).card / (N : ℝ) - (Z k).card / (N : ℝ)
  have lo := mul_le_mul_of_nonneg_left (neg_le_abs δ) (Nat.cast_nonneg (α := ℝ) r)
  have hi := mul_le_mul_of_nonneg_left (le_abs_self δ) (Nat.cast_nonneg (α := ℝ) r)
  simp only [δ, abs_le, slope, toll, div_eq_mul_inv] at forwards backwards count l z lo hi ⊢
  constructor <;> linarith only [lo, hi, count.1, count.2, l.1, l.2, z.1, z.2,
    forwards, backwards, a, c]

end
end TotalColoring.Restore
