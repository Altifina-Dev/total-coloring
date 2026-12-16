import MultiSplit.Plan
import MultiSplit.Vertex
import MultiTotalNext.RoundLabels

/-! The estimates on the first selection, before restoring degrees. -/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J : Type} {G : Graph V E} {p : ℕ} (P : Plan G J p)

abbrev Pattern (p : ℕ) := Fin p → Bool

theorem patterns (p : ℕ) : Fintype.card (Pattern p) = 2^p := by
  simp [Pattern]

def bits (p : ℕ) (j : Fin p) := univ.filter fun i : Pattern p => i j = true

theorem cl_patterns (A : Finset E) (x : V) (j : Fin p) :
    (P.cl A x j:ℝ) = ∑ i ∈ bits p j, (classCount G P.lab A x i:ℝ) := by
  rw [← Nat.cast_sum]
  unfold classCount
  rw [sum_card_fiberwise_eq_card_filter]
  simp [cl,bits]

theorem cl_error {A D : Finset E} {t : ℝ} (x : V)
    (h : ∀ i, |(classCount G P.lab D x i:ℝ) - t * classCount G P.lab A x i| ≤ 3) (j : Fin p) :
    |(P.cl D x j:ℝ) - t * P.cl A x j| ≤ 3 * (2:ℝ)^p := by
  rw [P.cl_patterns,P.cl_patterns,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast (card_le_univ (bits p j)).trans_eq (patterns p)

variable [DecidableEq E] [DecidableEq V] [DecidableEq J]

structure Initial (A D : Finset E) (k m N : ℕ) : Prop where
  sub : D ⊆ P.rest A
  fixed : ∀ x ∈ P.X, (G.star D x).card = m
  low : ∀ x ∈ P.X, ∀ j,
    |(P.cl D x j:ℝ) - ((m:ℝ)/k) * P.cl (P.rest A) x j| ≤ 3 * (2:ℝ)^p
  high : ∀ x ∈ P.W, ∀ j,
    |(P.cl D x j:ℝ) - ((m:ℝ)/k) * P.cl (P.rest A) x j| ≤ a₀ p
  degree : ∀ x, x ∉ P.X →
    |((G.star D x).card:ℝ) - ((m:ℝ)/k) * (G.star (P.rest A) x).card| ≤ a₀ p
  signs : ∀ i,
    |(∑ e ∈ D, vertexWeight G P.X P.W P.cell P.side P.lab (.inr (.inr i)) e) -
      ((m:ℝ)/k) * ∑ e ∈ P.rest A, vertexWeight G P.X P.W P.cell P.side P.lab
        (.inr (.inr i)) e| ≤ a₀ p
  cells : ∀ t,
    |(P.count D t:ℝ) - ((m:ℝ)/k) * P.count (P.rest A) t| ≤ a₀ p
  induced : ∀ S ⊆ P.X, S.card ≤ N →
    |mass D (inSet G S) - ((m:ℝ)/k) * mass (P.rest A) (inSet G S)| ≤ 3 * err k * S.card

end
end MultiTotal.Division.Plan
