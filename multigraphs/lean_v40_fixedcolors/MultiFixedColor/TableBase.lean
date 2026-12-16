import MultiFixedColor.OwnerPrice

/-! The restriction uses t times the degree as its scale.
Both the number of forbidden pairs and the column lower bound
refer to the original degree. -/

namespace MultiTotal.FixedColor

open Finset Owners TotalColoring.Tight
open scoped Classical
noncomputable section

variable {a w t lam d : ℝ} {g : ℕ}

theorem OwnerScale.table (h : OwnerScale a g w t lam) (dn : 0 ≤ d) :
    lam/8*d ≤ t*d ∧ 48000*(g*w/t*d)*(t*d) ≤ (lam/8*d)^2 ∧
    12*a*g*d + 13000*(g*w/t*d) ≤ 0.01*(t*d) := by
  have tp := h.tp
  have tl : t ≤ 1 := by linarith only [h.tl]
  have low : 10^10*(g:ℝ)*w ≤ lam^2 :=
    h.rare.trans (mul_le_of_le_one_left (sq_nonneg _) tl)
  have pay := low.trans (pow_le_pow_left₀ h.lp.le h.lt 2)
  have row : 12*a*g ≤ 0.001*t := by
    have sq : t^2 ≤ t := by rw [pow_two]; exact mul_le_of_le_one_left tp.le tl
    linarith only [sq,h.row,h.positive,tp]
  have extra : 13000*(g*w/t) ≤ 0.001*t := by
    rw [← mul_div_assoc,div_le_iff₀ tp]
    linarith only [pay,sq_nonneg t]
  refine ⟨mul_le_mul_of_nonneg_right (by linarith only [h.lt,h.lp]) dn,?_,?_⟩
  · rw [← mul_assoc 48000, mul_mul_mul_comm (48000*(g*w/t)) d t d,
      mul_assoc 48000, div_mul_cancel₀ _ tp.ne']
    linarith only [mul_le_mul_of_nonneg_right low (sq_nonneg d),sq_nonneg (lam*d)]
  linarith only [mul_le_mul_of_nonneg_right row dn, mul_le_mul_of_nonneg_right extra dn,
    mul_nonneg tp.le dn]

variable {V X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C]

set_option maxHeartbeats 1300000 in
theorem table (S : Finset V) (U : X → Finset V) (b : V → Finset C)
    (slots : X → C) (h : OwnerScale a g w t lam)
    (dp : 0 < d) (large : 80 ≤ lam/8*d) (size : 7*t*d ≤ (Fintype.card X : ℝ))
    (inside : ∀ x, U x ⊆ S) (small : ∀ x, (U x).card ≤ 2)
    (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (cap : ∀ c, (univ.filter fun y => slots y = c).card ≤ 3*g)
    (few : ∀ v ∈ S, ((b v).card : ℝ) ≤ 2*a*d)
    (total : (∑ v ∈ S, ((b v).card : ℝ)) ≤ 200*w*d^2)
    (room : ∀ y, ((S.filter fun v => slots y ∈ b v).card : ℝ) + lam/8*d ≤ Fintype.card X) :
    Restricted (allowed U b slots) (t*d) g (w/t^2) (lam/t) := by
  have tp := h.tp
  have lp := h.lp
  obtain ⟨le,tiny,cost⟩ := h.table dp.le
  have cap' (c) : ((univ.filter fun y => slots y = c).card : ℝ) ≤ 3*g := by
    exact_mod_cast cap c
  have gn := Nat.cast_nonneg (α := ℝ) g
  have rows (x) := allowed_rows S U b slots inside small gn
    (mul_nonneg h.positive.le dp.le) cap' few x
  have cols (y) : lam/8*d ≤ ((column (allowed U b slots) y).card : ℝ) := by
    have pay := (Nat.cast_le (α := ℝ)).mpr (allowed_column S U b slots inside apart y)
    rw [Nat.cast_add] at pay
    linarith only [pay,room y]
  have mass := allowed_total S U b slots inside apart gn cap' total
  have enough : 0.48*(t*d) ≤ (Fintype.card X : ℝ) := by
    linarith only [size,mul_pos tp dp]
  obtain ⟨B,R,less,rare,exists',bounds,sw⟩ :=
    restrict_slots (allowed U b slots) (t*d) (lam/8*d) (g*w/t*d) le large enough tiny
      (fun x => by linarith only [rows x,cost]) cols
      (mass.trans_eq (by field_simp))
  refine ⟨B,R,weights R (t*d) (lam/8*d),less,rare.trans_eq (by field_simp),exists',bounds,
    fun y hy => by simp [weights,hy],?_,sw⟩
  intro y hy
  simp only [weights,hy,ite_true]
  field_simp

end
end MultiTotal.FixedColor
