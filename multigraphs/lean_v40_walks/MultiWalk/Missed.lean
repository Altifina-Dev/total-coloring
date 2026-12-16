import MultiWalk.Importance
import MultiWalk.Flow
import TotalColoring.ReturnEnergy

/-!
## Step 1 of Theorem 5.4 after balancing

One row bound controls both powers of the jump matrix on ordinary
missed starts. On an exceptional class each entry of the restricted
row is one, including the diagonal.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V I L : Type} [Fintype V] [DecidableEq V]
    {G : Graph V L} {Q : Matrix V V ℝ} {S : Finset V} {tests : Finset (Finset V)}
    {r d h : ℕ} {γ l : ℝ} {E : V → Option I} {A : G.Painting (Fin r)}

theorem missed_row (q : Kernel Q) (gp : 0 < γ) (lp : 0 < l)
    (spread : A.Distributed S (importance Q E d h γ l) tests d) (c : Fin r)
    (X : Finset V) (sub : X ⊆ S.filter (fun x => ¬ A.hit c x)) (x : V) (hx : x ∈ X) :
    ∑ y ∈ X, importance Q E d h γ l x y ≤ 2 * 10^8 := by
  obtain ⟨live, free⟩ := mem_filter.mp (sub hx)
  exact (sum_le_sum_of_subset_of_nonneg sub fun y _ _ =>
    importance_nn q gp lp x y).trans (spread.rows c x live free)

theorem missed_count (q : Kernel Q) (gp : 0 < γ) (lp : 0 < l)
    (spread : A.Distributed S (importance Q E d h γ l) tests d) (c : Fin r) (i : I) :
    ((S.filter fun x => ¬ A.hit c x ∧ E x = some i).card : ℝ) ≤ 2 * 10^8 := by
  let X := S.filter fun x => ¬ A.hit c x ∧ E x = some i
  have sub : X ⊆ S.filter (fun x => ¬ A.hit c x) := by
    intro x hx
    obtain ⟨live, free, _⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨live, free⟩
  change (X.card : ℝ) ≤ _
  rcases X.eq_empty_or_nonempty with empty | ⟨x, hx⟩
  · rw [empty, card_empty, Nat.cast_zero]
    positivity
  calc
    _ = ∑ _y ∈ X, (1 : ℝ) := by simp
    _ = ∑ y ∈ X, importance Q E d h γ l x y := by
      refine sum_congr rfl fun y hy => ?_
      simp [importance, (mem_filter.mp hx).2.2, (mem_filter.mp hy).2.2]
    _ ≤ _ := missed_row q gp lp spread c X sub x hx

theorem missed_energy (q : Kernel Q) (dp : 0 < d) (gp : 0 < γ) (lp : 0 < l)
    (spread : A.Distributed S (importance Q E d h γ l) tests d) (c : Fin r)
    (X : Finset V) (sub : X ⊆ S.filter (fun x => ¬ A.hit c x))
    (plain : ∀ x ∈ X, E x = none) : Energy Q X h d (10^8) γ l := by
  intro Y hy
  have bound (n : ℕ) (a : ℝ)
      (step : ∀ x y, a * (Q ^ (2*n)) x y ≤ (d : ℝ) *
        max (γ * (Q ^ 2) x y / 100) (l * (Q ^ (2*h)) x y)) :
      a * normSq ((Q ^ n) *ᵥ fun y => if y ∈ Y then 1 else 0) ≤ 2 * 10^8 * Y.card := by
    rw [q.normSq_power_set, mul_sum]
    calc
      _ ≤ ∑ _x ∈ Y, (2 : ℝ) * 10^8 := by
        refine sum_le_sum fun x hx => ?_
        rw [mul_sum]
        refine le_trans ?_ (missed_row q gp lp spread c Y (hy.trans sub) x hx)
        refine sum_le_sum fun y hy' => ?_
        simpa [importance, plain x (hy hx), plain y (hy hy')] using step x y
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have first := bound 1 (γ * d / 100) (by
    intro x y
    rw [mul_one]
    calc
      _ = (d : ℝ) * (γ * (Q ^ 2) x y / 100) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  have second := bound h (l * d) (by
    intro x y
    calc
      _ = (d : ℝ) * (l * (Q ^ (2*h)) x y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
  rw [pow_one] at first
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [first]
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact second

end
end MultiTotal.Walk
