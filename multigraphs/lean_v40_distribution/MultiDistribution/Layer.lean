import MultiDistribution.MissFamily
import MultiDistribution.Regular

/-!
Input to the matching distribution. The weight on each original
name in the factor is the same. A grouped core with empty right
part is ordinary, and all other cores are bipartite.
-/

namespace MultiTotal.Distribution

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type}

structure Layer (G : Graph V E) (I : Type) where
  F : Finset E
  M : Finset V
  L : I → Finset V
  R : I → Finset V
  size : I → ℕ
  D : ℕ
  n : ℕ
  k : ℕ
  μ : ℕ
  g : ℝ

namespace Layer

variable {G : Graph V E} (P : Layer G I)

def B [DecidableEq V] (i : I) := P.L i ∪ P.R i
def δ : ℝ := 1 / (20 * P.μ)
def ρ : ℝ := 1 / P.n
def r : ℝ := (1 - 1 / (P.n:ℝ)) / P.k
def mass (i : I) : ℝ := 1.25 * P.size i / P.D
def load (x : V) : ℝ := P.r * (G.star P.F x).card
def LawMiss [DecidableEq V] (m : V → ℝ) :=
  Assigned P.L P.R P.load P.mass P.δ P.ρ P.M m

variable [Fintype E] [DecidableEq E]

def weight (e : E) := if e ∈ P.F then P.r else 0

structure Base [DecidableEq V] : Prop where
  dp : 0 < P.D
  np : 1 ≤ P.n
  kp : 0 < P.k
  mp : 0 < P.μ
  gp : 0 < P.g
  rate : (P.μ:ℝ) ≤ P.g * P.k
  reg : ∀ x ∈ P.M, (G.star P.F x).card = P.k
  mult : ∀ x ∈ P.M, ∀ y ∈ P.M, (G.bundle x y ∩ P.F).card ≤ P.μ
  gap : ∀ S ⊆ P.M, S.card ≤ P.n →
    2 * ((G.inside S ∩ P.F).card:ℝ) ≤ (1-P.g)*P.k*S.card
  groups : Groups P.M P.B
  amt : ∀ i, 2 * P.δ ≤ P.mass i
  cap : ∀ i, P.mass i ≤ 2
  dis : ∀ i, Disjoint (P.L i) (P.R i)
  left : ∀ i, 10000 ≤ (P.L i).card ∧ 4 ≤ P.δ * (P.L i).card
  right : ∀ i, (P.R i).Nonempty → 10000 ≤ (P.R i).card ∧ 4 ≤ P.δ * (P.R i).card
  ratio : ∀ i, (P.R i).Nonempty →
    (0.999:ℝ) * (max (P.L i).card (P.R i).card:ℕ) ≤ (min (P.L i).card (P.R i).card:ℕ)
  rep : ∀ i, ∀ x ∈ P.B i, P.load x ≤ min 0.005 (P.δ/2)
  diff : ∀ i, (P.R i).Nonempty →
    |(((P.L i).card:ℝ) - (P.R i).card) -
      ((∑ x ∈ P.L i, P.load x) - ∑ x ∈ P.R i, P.load x)| ≤ P.mass i

omit [Fintype E] in
theorem sum_weight (A : Finset E) : ∑ e ∈ A, P.weight e = P.r * (A ∩ P.F).card := by
  unfold weight
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem star_weight (x : V) : ∑ e ∈ G.star univ x, P.weight e = P.load x := by
  rw [P.sum_weight,load]
  have eq : G.star univ x ∩ P.F = G.star P.F x := by
    ext e
    simp [and_comm]
  rw [eq]

variable [DecidableEq V] {P}

theorem Base.rate_nn (h : P.Base) : 0 ≤ P.r := by
  have n : (1:ℝ) ≤ P.n := by exact_mod_cast h.np
  exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one n |>.trans
    (by norm_num))) (Nat.cast_nonneg _)

theorem Base.delta_pos (h : P.Base) : 0 < P.δ := by
  have := h.mp
  unfold δ
  positivity

theorem Base.small (h : P.Base) : P.δ ≤ 1/2 := by
  have mp : (1:ℝ) ≤ P.μ := by exact_mod_cast h.mp
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [mp])

end Layer
end
end MultiTotal.Distribution
