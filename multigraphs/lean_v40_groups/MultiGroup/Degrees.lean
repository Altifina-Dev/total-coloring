import MultiGroup.Layer
import MultiGroup.Bins
import MultiGroup.Sides
import Mathlib.Algebra.Ring.Parity

/-! Distribute the edges to the extra vertex and the missing colors
within one set of representatives. Subtract the uniform layer, then
check the parity or the equality of the remaining degree sums. -/

namespace MultiTotal.Group

open Finset
noncomputable section

structure Degrees {C : Type} [Fintype C] (p k t z τ : ℕ)
    (w arcs slack need rest : C → ℕ) : Prop where
  many : 4 ≤ Fintype.card C
  arcBins : Bins z arcs
  slackBins : Bins τ slack
  positive : ∀ x, 1 ≤ slack x
  required : ∀ x, w x + arcs x + slack x + need x = p
  bounds : ∀ x, 98*p ≤ 100*need x ∧ need x ≤ p
  residual : ∀ x, t * layer p k + rest x = need x
  range : ∀ x, 7*p ≤ 100*rest x ∧ 100*rest x ≤ 12*p

variable {C D : Type} [Fintype C] [Fintype D]
    {p k t z τ b zA zB τA τB : ℕ} {θ : ℝ} {s sF : ℤ}

theorem degrees (w : C → ℕ) (load : ∀ x, (w x : ℝ) ≤ p/100)
    (big : 1000 ≤ Fintype.card C) (le : Fintype.card C ≤ k) (small : 100*k ≤ p)
    (low : 999*k ≤ 1000*t) (high : t ≤ k)
    (dz : z ≤ p) (ts : τ ≤ p) (enough : Fintype.card C ≤ τ) :
    ∃ arcs slack need rest, Degrees p k t z τ w arcs slack need rest := by
  obtain ⟨arcs,ha⟩ := distribute C (by omega) z
  obtain ⟨slack,hs⟩ := distribute C (by omega) τ
  let need := fun x => p - (w x + arcs x + slack x)
  let rest := fun x => need x - t * layer p k
  have cap (x : C) : 100 * (w x + arcs x + slack x) ≤ 2*p := by
    have old : 100 * w x ≤ p := by
      exact_mod_cast (show 100 * (w x : ℝ) ≤ p by linarith only [load x])
    have paid := ha.size big (by omega) dz x
    have free := hs.size big (by omega) ts x
    omega
  have bound (x : C) : 98*p ≤ 100*need x ∧ need x ≤ p := by
    have := cap x
    unfold need
    omega
  obtain ⟨min,max⟩ := layer_bounds (big.trans le) small low high
  refine ⟨arcs,slack,need,rest,by omega,ha,hs,hs.positive enough,?_,bound,?_,?_⟩
  · intro x
    have := cap x
    unfold need
    omega
  · intro x
    have := bound x
    unfold rest
    omega
  · intro x
    have := bound x
    unfold rest
    omega

variable {w arcs slack need rest : C → ℕ} {u a f n g : D → ℕ}

theorem Degrees.total (h : Degrees p k t z τ w arcs slack need rest) :
    Fintype.card C * (t * layer p k) + ∑ x, rest x =
      Fintype.card C * p - (∑ x, w x) - z - τ := by
  have sum := sum_congr (rfl : (univ : Finset C) = univ) (fun x _ => h.required x)
  have diff := sum_congr (rfl : (univ : Finset C) = univ) (fun x _ => h.residual x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, h.arcBins.total,
    h.slackBins.total] at sum diff
  rw [diff, Nat.sub_sub, Nat.sub_sub, ← sum, ← add_assoc _ z τ, Nat.add_sub_cancel_left]

theorem Degrees.parity (h : Degrees p k (Fintype.card C - 1) z τ w arcs slack need rest)
    (budget : Slack p b θ z τ) (even : Even p) (load : ∑ x, w x = b) :
    Even (∑ x, rest x) := by
  have pair : Even (Fintype.card C * (Fintype.card C - 1)) := by
    by_cases h : Even (Fintype.card C)
    · exact h.mul_right _
    have prev : Even (Fintype.card C - 1) := by
      rw [Nat.even_iff] at h ⊢
      omega
    exact prev.mul_left _
  have cost := pair.mul_right (layer p k)
  have target := budget.residual_even even (Fintype.card C)
  have eq := h.total
  rw [← mul_assoc,load] at eq
  rw [Nat.even_iff] at cost target ⊢
  omega

theorem Degrees.agree (left : Degrees p k (Fintype.card D) zA τA w arcs slack need rest)
    (right : Degrees p k (Fintype.card C) zB τB u a f n g)
    (sides : Sides p z τ sF zA zB τA τB)
    (sizes : (Fintype.card C : ℤ) - Fintype.card D = s)
    (signed : sF = ((∑ x, w x : ℕ) : ℤ) - (∑ y, u y : ℕ) - (p:ℤ)*s) :
    ∑ x, rest x = ∑ y, g y := by
  have eq := sides.remaining sizes signed
  have l := left.total
  have r := right.total
  rw [← mul_assoc,eq] at l
  rw [← mul_assoc,mul_comm (Fintype.card D) (Fintype.card C)] at r
  exact Nat.add_left_cancel (l.trans r.symm)

theorem Slack.ordinary (h : Slack p b θ z τ) (w : C → ℕ)
    (load : ∀ x, (w x : ℝ) ≤ p/100) (big : 1000 ≤ Fintype.card C)
    (small : 100 * Fintype.card C ≤ p) :
    ∃ arcs slack need rest, Degrees p (Fintype.card C) (Fintype.card C - 1) z τ
      w arcs slack need rest := by
  have half := h.half
  have less := h.less
  exact degrees w load big le_rfl small (ordinary_neighbors big).1 (ordinary_neighbors big).2
    (by omega) (by omega) (h.slack_per_group small).le

theorem Slack.paired (h : Slack p b θ z τ) (sides : Sides p z τ sF zA zB τA τB)
    (w : C → ℕ) (u : D → ℕ)
    (load : ∀ x, (w x : ℝ) ≤ p/100) (other : ∀ y, (u y : ℝ) ≤ p/100)
    (big : 1000 ≤ Fintype.card C) (big' : 1000 ≤ Fintype.card D)
    (small : 100*k ≤ p)
    (left : 999*k ≤ 1000*Fintype.card C ∧ Fintype.card C ≤ k)
    (right : 999*k ≤ 1000*Fintype.card D ∧ Fintype.card D ≤ k) :
    (∃ arcs slack need rest, Degrees p k (Fintype.card D) zA τA w arcs slack need rest) ∧
    ∃ arcs slack need rest, Degrees p k (Fintype.card C) zB τB u arcs slack need rest := by
  have half := h.half
  have less := h.less
  have sum := sides.sum
  have dz := sides.degree
  have enough := sides.many small
  exact ⟨degrees w load big left.2 small right.1 right.2
    (by omega) (by omega) (left.2.trans enough.1),
    degrees u other big' right.2 small left.1 left.2
    (by omega) (by omega) (right.2.trans enough.2)⟩

end
end MultiTotal.Group
