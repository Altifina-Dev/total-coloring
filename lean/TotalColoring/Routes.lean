import TotalColoring.EdgeLoad
import TotalColoring.Oriented

/-! A common finite index for the Section 7 paths in all preliminary
color classes. The data specify the two kernels and the numerical
bounds for the stopped walk. The path weights are constructed here. -/

namespace TotalColoring.Oriented

open StoppedWalk Finset
noncomputable section

abbrev Route (V : Type) (n : ℕ) := Σ i : Fin n, Jumps V (i.val + 2)

structure System {V : Type} [Fintype V] [DecidableEq V] (C : Type)
    (S : Finset V) (n : ℕ) (T τ : ℝ) where
  M : C → Matrix V V ℝ
  R : C → Matrix V V ℝ
  K : C → Matrix V V ℝ
  W : C → Finset V
  good : C → V → Prop
  σ : ℝ
  t : ℝ
  δ : ℝ
  b : ℝ
  p : ℝ
  a : ℝ
  N : ℝ
  c : ℝ
  k : ℝ
  L : ℝ
  loss : ℝ
  kernels : ∀ j, JumpData S (M j) (R j) (K j) (good j) σ t δ b p
  diag : ∀ j i, M j i i = 0
  missed : ∀ j x, ¬ good j x → ∀ y, M j x y = 0
  expand : ∀ j, Expansion S (W j) (M j) (R j + K j) p a N c k L
  cap : 0 ≤ T
  base : 5 * σ * n * (2 * a) ≤ T
  budget : 5 * (σ * p + L * σ * n * k * p) ≤ 4 * L * loss
  error : 1 - τ ≤ 1 - 2 * σ - (1 - σ * t) ^ (n + 2) - (n + 2 : ℝ) * (2 * δ + b * p)
      - 4 * p * ((n : ℝ) + 2) ^ 2 - loss

namespace System

variable {V C : Type} [Fintype V] [DecidableEq V]
    {S : Finset V} {n : ℕ} {T τ : ℝ} (D : System C S n T τ)

def weights (j : C) (x y : V) (r : Route V n) : ℝ :=
  pathWeight S (D.M j) (D.R j) (D.K j) D.σ D.t n T x y r.1.val r.2

theorem nonneg (j : C) (x y : V) (r : Route V n) : 0 ≤ D.weights j x y r :=
  (D.kernels j).path_nonneg _ _ _ _

theorem matrix (j : C) (x y : V) :
    mass D.weights j x y = accepted S (D.M j) (D.R j) (D.K j) D.σ D.t n T x y := by
  rw [← path_sum, ← Fin.sum_univ_eq_sum_range, mass, Fintype.sum_sigma]
  rfl

theorem symmetric (j : C) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
    mass D.weights j x y = mass D.weights j y x := by
  rw [D.matrix, D.matrix]
  exact (D.kernels j).accepted_symm hx hy

theorem upper (j : C) (x : V) : ∑ y, mass D.weights j x y ≤ 1 := by
  simp only [D.matrix]
  exact (D.kernels j).accepted_sum x

theorem lower (j : C) (x : V) (hx : D.good j x) :
    1 - τ ≤ ∑ y, mass D.weights j x y := by
  simp only [D.matrix]
  exact D.error.trans ((D.kernels j).accepted_lower (D.expand j) D.base D.budget hx)

theorem entry (j : C) (x y : V) (hy : y ∈ S) : mass D.weights j x y ≤ T := by
  rw [D.matrix]
  exact (D.kernels j).accepted_cap D.cap x hy

theorem zero (j : C) (x : V) (hx : ¬ D.good j x) (y : V) : mass D.weights j x y = 0 := by
  rw [D.matrix]
  exact (D.kernels j).accepted_missed (D.missed j x hx) y

theorem valid (q : Path V C (Route V n)) (pos : 0 < full S D.weights q) :
    let j := q.1
    let x := q.2.1
    let y := q.2.2.1
    let r := q.2.2.2
    let l := r.1.val + 2
    l ≤ n + 1 ∧
    Alternates (D.M j) (damped (D.R j) (D.K j) D.σ D.t) x y (vertices l x y r.2) ∧
    (vertices l x y r.2).Nodup := by
  obtain ⟨j, x, y, i, w⟩ := q
  unfold full at pos
  split at pos
  · exact (D.kernels j).path_valid (D.diag j) x y i.val (mem_range.mpr i.isLt) w pos
  · exact (lt_irrefl _ pos).elim

end System
end
end TotalColoring.Oriented
