import TotalColoring.CountTrace

/-! Moments of live walks. Each new root contributes its own
weight. A repeated vertex does not require another opening. -/

namespace TotalColoring.Selection.RouteCount
open Finset
open scoped Classical
noncomputable section

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    {D : Source P A} {S : Schedule P A} {m : ℕ} {L : List (Row P)} {t : ℝ}
    (pay : Pays D S m L t) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (cap : ∀ p, w p ≤ 1)
    {b : ℝ} (nn : 0 ≤ b) (roots : ∑ p, w p * D.pairRate S p ≤ b)

include pay hw cap nn roots

theorem Pays.power_bound (k : ℕ) (B : Finset P)
    (size : B.card + k * (L.length + 1) ≤ m) :
    restricted D S B (fun z => starts (S.either z) L w ^ k) ≤
      mass D S B * ((b + m) * t) ^ k := by
  induction k generalizing B with
  | zero => simp only [pow_zero, unit, mul_one, le_refl]
  | succ k ih =>
    let F (z : Copies P A) := starts (S.either z) L w ^ k
    let a := m - k * (L.length + 1)
    let u := ((b + m) * t) ^ k
    have hu : 0 ≤ u := pow_nonneg (mul_nonneg (add_nonneg nn (Nat.cast_nonneg _)) pay.nonneg) _
    rw [Nat.succ_mul] at size
    have rest (Y : Finset P) (hY : Y.card ≤ a) : restricted D S Y F ≤ mass D S Y * u :=
      ih Y (by unfold a at hY; omega)
    have price := add_vertex D S B univ w hw cap
      (by exact_mod_cast (show B.card ≤ m by omega) : (B.card : ℝ) ≤ m) roots
    simp only [pow_succ' (starts _ _ _) k]
    rw [show (fun z => starts (S.either z) L w * starts (S.either z) L w ^ k) =
        (fun z => (∑ p, if S.either z p then w p * walk (S.either z) L p else 0) * F z)
        from rfl, weighted D S B univ w (fun p z => walk (S.either z) L p) F]
    calc
      _ ≤ ∑ p, w p * (mass D S (insert p B) * (t * u)) := by
        apply sum_le_sum
        intro p _
        have := card_insert_le p B
        exact mul_le_mul_of_nonneg_left
          (pay.trace_bound F a u hu rest (Nat.sub_le _ _) (insert p B)
            (by unfold a; omega) p) (hw p)
      _ = (∑ p, w p * mass D S (insert p B)) * (t * u) := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ ≤ (b + m) * mass D S B * (t * u) :=
        mul_le_mul_of_nonneg_right price (mul_nonneg pay.nonneg hu)
      _ = _ := by unfold u; rw [pow_succ]; ring

theorem Pays.moment (k : ℕ) (size : k * (L.length + 1) ≤ m) :
    D.copies.avg (fun z => starts (S.either z) L w ^ k) ≤ ((b + m) * t) ^ k := by
  have cmp := pay.power_bound w hw cap nn roots k ∅ (by simpa using size)
  have emp (z : Copies P A) : ∀ p ∈ (∅ : Finset P), S.either z p := by simp
  unfold restricted mass at cmp
  simp only [prod_empty, one_mul] at cmp
  refine le_trans (le_of_eq ?_) cmp
  congr 1
  funext z
  exact (ite_eq_left (emp z)).symm

end
end TotalColoring.Selection.RouteCount
