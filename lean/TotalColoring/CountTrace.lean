import TotalColoring.CountExposed

/-! A recursive count of ordered walks in the open part of the
dependency graph. The last factor may be another random count and
is carried through the exposure one position at a time. -/

namespace TotalColoring.Selection.RouteCount

open Finset
open scoped Classical
noncomputable section

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    (D : Source P A) (S : Schedule P A) (m : ℕ)

inductive Pays (D : Source P A) (S : Schedule P A) (m : ℕ) :
    List (Row P) → ℝ → Prop where
  | nil : Pays D S m [] 1
  | cons {N : Row P} {L : List (Row P)} {b t : ℝ} (nn : 0 ≤ b)
      (row : ∀ x, ∑ p ∈ N x, D.pairRate S p ≤ b) (tail : Pays D S m L t) :
      Pays D S m (N :: L) ((b + m) * t)

variable {D S m} {L : List (Row P)} {t : ℝ} (pay : Pays D S m L t)

include pay

omit [Fintype P] [DecidableEq P] in
theorem Pays.nonneg : 0 ≤ t := by
  induction pay with
  | nil => exact zero_le_one
  | cons nn _ _ ih => exact mul_nonneg (add_nonneg nn (Nat.cast_nonneg _)) ih

theorem Pays.trace_bound (F : Copies P A → ℝ) (a : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (tail : ∀ B : Finset P, B.card ≤ a → restricted D S B F ≤ mass D S B * u)
    (budget : a ≤ m) (B : Finset P) (size : B.card + L.length ≤ a) (x : P) :
    restricted D S B (fun z => walk (S.either z) L x * F z) ≤ mass D S B * (t * u) := by
  induction pay generalizing B x with
  | nil =>
    simp only [walk, one_mul]
    exact tail B (by simpa using size)
  | @cons N L b t nn row rest ih =>
    have le : (B.card : ℝ) ≤ m := by exact_mod_cast (show B.card ≤ m by omega)
    have cost := add_vertex D S B (N x) (fun _ => 1) (fun _ => zero_le_one)
      (fun _ => le_rfl) le (by simpa only [one_mul] using row x : ∑ p ∈ N x, 1 * D.pairRate S p ≤ b)
    simp only [one_mul] at cost
    have step := weighted D S B (N x) (fun _ => 1)
      (fun p z => walk (S.either z) L p) F
    simp only [one_mul] at step
    simp only [walk]
    rw [step]
    calc
      _ ≤ ∑ p ∈ N x, mass D S (insert p B) * (t * u) := by
        refine sum_le_sum fun p _ => ih _ ?_ p
        have := card_insert_le p B
        rw [List.length_cons] at size
        omega
      _ = (∑ p ∈ N x, mass D S (insert p B)) * (t * u) := by rw [sum_mul]
      _ ≤ (b + m) * mass D S B * (t * u) :=
        mul_le_mul_of_nonneg_right cost (mul_nonneg rest.nonneg hu)
      _ = _ := by ring

end
end TotalColoring.Selection.RouteCount
