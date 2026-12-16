import MultiFactors.Margins
import MultiFactors.Cell

/-! Uniform normalized estimates including the cut of any union of
at most j cells. Artificial edges are excluded from the cell tests. -/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J : Type} [DecidableEq E] [Fintype V] {G : Graph V E} {p : ℕ}
    (P : Plan G J p) {A B : Finset E} {d k N j : ℕ} {z ε : ℝ}

structure Relative (A B : Finset E) (d k N j : ℕ) (ε : ℝ) : Prop where
  sub : B ⊆ A
  regular : ∀ x, x ∈ P.X ∨ x ∈ P.W → (G.star B x).card = k
  classes : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i,
    |(P.cl B x i:ℝ)/k - (P.cl A x i:ℝ)/d| ≤ ε
  bags : ∀ x ∈ P.W, |((P.bag B x).card:ℝ)/k - ((P.bag A x).card:ℝ)/d| ≤ ε
  degree : ∀ x, |((G.star B x).card:ℝ)/k - ((G.star A x).card:ℝ)/d| ≤ ε
  signs : ∀ i, |P.signed B i/k - P.signed A i/d| ≤ ε
  cells : ∀ t, |(P.count B t:ℝ)/k - (P.count A t:ℝ)/d| ≤ ε
  cuts : ∀ I : Finset J, I.card ≤ j → |P.wall B I/k - P.wall A I/d| ≤ ε
  induced : ∀ S ⊆ P.X, S.card ≤ N →
    |mass B (inSet G S)/k - mass A (inSet G S)/d| ≤ ε * S.card

def price (p j : ℕ) (z : ℝ) := a₁ p z * (1 + j + (j:ℝ)^2) + b₀ p z

theorem cost_pos (p : ℕ) (zp : 0 < z) : 0 < a₁ p z := by
  unfold a₁ a₀
  positivity

theorem price_pos (p j : ℕ) (zp : 0 < z) : 0 < price p j z := by
  have := cost_pos p zp
  unfold price
  positivity

theorem price_large (p j : ℕ) (zp : 0 < z) :
    a₁ p z ≤ price p j z ∧ (b₀ p z:ℝ) ≤ price p j z := by
  have := cost_pos p zp
  unfold price
  constructor
  · exact (le_mul_of_one_le_right this.le (by
      linarith only [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)])).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · exact le_add_of_nonneg_left (by positivity)

private theorem normalize (kp : 0 < k) {a b t : ℝ} (h : |b - (k:ℝ)/d*a| ≤ t) (ht : t ≤ ε*k) :
    |b/k - a/d| ≤ ε := by
  have pos := Nat.cast_pos (α := ℝ) |>.mpr kp
  apply (mul_le_mul_iff_left₀ pos).mp
  conv_lhs => rhs; rw [← abs_of_pos pos]
  rw [← abs_mul, sub_mul,div_mul_cancel₀ _ pos.ne']
  rw [show a/(d:ℝ)*k = (k:ℝ)/d*a by ring]
  exact h.trans ht

variable {P}

theorem Close.relative (h : P.Close A B d k N z) (zp : 0 < z) (kp : 0 < k)
    (room : 2 * price p j z ≤ ε*k) (small : 32 * err k ≤ ε*k) :
    P.Relative A B d k N j ε := by
  have cost := (mul_le_mul_of_nonneg_left (price_large p j zp).1
    (by norm_num : (0:ℝ) ≤ 2)).trans room
  refine ⟨h.sub,h.regular,fun x hx i => normalize kp (h.classes x hx i) cost,
    fun x hx => normalize kp (h.bags x hx) cost,fun x => normalize kp (h.degree x) cost,
    fun i => normalize kp (h.signs i) cost,fun t => normalize kp (h.cells t) cost,?_,?_⟩
  · intro I hi
    have le := P.wall_error A B I 1 ((k:ℝ)/d) (2 * a₁ p z)
      (fun t => by simpa only [one_mul] using h.cells t)
    rw [one_mul] at le
    apply normalize kp le
    apply le_trans _ room
    have nn := cost_pos p zp
    have a : (I.card:ℝ) ≤ j := Nat.cast_le.mpr hi
    have b : (I.card:ℝ)^2 ≤ (j:ℝ)^2 := by gcongr
    have extra := mul_le_mul_of_nonneg_left (add_le_add a b) nn.le
    unfold price
    linarith only [extra,nn,Nat.cast_nonneg (α := ℝ) (b₀ p z)]
  · intro S sub hs
    apply normalize kp (h.induced S sub hs)
    linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) S.card)]

end
end MultiTotal.Division.Plan
