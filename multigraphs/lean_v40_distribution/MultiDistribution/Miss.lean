import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! The two miss totals are determined by their sum and difference.
For an ordinary group the right side is empty and the full mass goes
to the left side. Within each side every representative receives the
same share of its total. -/

namespace MultiTotal.Distribution

open Finset

variable {V : Type}

private theorem side_totals (R : Finset V) (t d : ℝ) (pos : 0 ≤ t)
    (bound : R.Nonempty → |d| ≤ t) :
    ∃ l r : ℝ, 0 ≤ l ∧ 0 ≤ r ∧ l + r = t ∧
      (R.Nonempty → l - r = d) ∧ (¬ R.Nonempty → r = 0) := by
  by_cases h : R.Nonempty
  · obtain ⟨lower,upper⟩ := abs_le.mp (bound h)
    refine ⟨(t+d)/2,(t-d)/2,?_,?_,?_,fun _ => ?_,fun hn => (hn h).elim⟩
    all_goals linarith only [lower,upper]
  exact ⟨t,0,pos,le_rfl,add_zero _,fun hn => (h hn).elim,fun _ => rfl⟩

private theorem share {S : Finset V} {t δ : ℝ}
    (size : 500 ≤ S.card ∧ 4 ≤ δ * S.card) (lo : 0 ≤ t) (hi : t ≤ 2) :
    0 ≤ t / S.card ∧ t / S.card ≤ min 0.005 (δ/2) := by
  have large : (500:ℝ) ≤ S.card := by exact_mod_cast size.1
  have pos : (0:ℝ) < S.card := by linarith only [large]
  refine ⟨div_nonneg lo pos.le, le_min ((div_le_iff₀ pos).mpr ?_) ((div_le_iff₀ pos).mpr ?_)⟩
  · linarith only [large,hi]
  · linarith only [size.2,hi]

private theorem share_sum (S : Finset V) (m : V → ℝ) (t : ℝ)
    (zero : ¬ S.Nonempty → t = 0) (eq : ∀ x ∈ S, m x = t / S.card) :
    ∑ x ∈ S, m x = t := by
  by_cases h : S.Nonempty
  · have pos : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr h
    rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']
  · rw [zero h, not_nonempty_iff_eq_empty.mp h, sum_empty]

theorem assign [DecidableEq V] (L R : Finset V) (w : V → ℝ) (t δ : ℝ)
    (dp : 0 < δ) (amt : 2*δ ≤ t) (cap : t ≤ 2) (dis : Disjoint L R)
    (size : 500 ≤ L.card ∧ 4 ≤ δ * L.card)
    (rs : R.Nonempty → 500 ≤ R.card ∧ 4 ≤ δ * R.card)
    (low : ∀ x ∈ L ∪ R, 0 ≤ w x)
    (hi : ∀ x ∈ L ∪ R, w x ≤ min 0.005 (δ/2))
    (diff : R.Nonempty → |((L.card:ℝ) - R.card) -
      ((∑ x ∈ L, w x) - ∑ x ∈ R, w x)| ≤ t) :
    ∃ m : V → ℝ, (∀ x ∈ L ∪ R, 0 ≤ m x ∧ m x ≤ δ ∧
      (0.99:ℝ) ≤ 1 - w x - m x ∧ 1 - δ ≤ 1 - w x - m x) ∧
      (∑ x ∈ L ∪ R, m x) = t ∧ (∀ x ∈ L, ∀ y ∈ L, m x = m y) ∧
      (∀ x ∈ R, ∀ y ∈ R, m x = m y) ∧
      (R.Nonempty → (∑ x ∈ L, m x) - (∑ x ∈ R, m x) = ((L.card:ℝ) - R.card) -
        ((∑ x ∈ L, w x) - ∑ x ∈ R, w x)) ∧
      (R.Nonempty → (∑ x ∈ L, (1 - w x - m x)) = ∑ x ∈ R, (1 - w x - m x)) := by
  obtain ⟨l,r,ln,rn,total,gap,zero⟩ := side_totals R t _ (by linarith only [dp,amt]) diff
  let m (x) := if x ∈ L then l / L.card else if x ∈ R then r / R.card else 0
  have left (x) (hx : x ∈ L) : m x = l / L.card := by simp [m,hx]
  have right (x) (hx : x ∈ R) : m x = r / R.card := by
    simp [m,hx,disjoint_left.mp dis.symm hx]
  have nonempty : L.Nonempty := card_pos.mp (by omega)
  have first := share_sum L m l (fun hn => (hn nonempty).elim) left
  have last := share_sum R m r zero right
  refine ⟨m,?_,?_,fun x hx y hy => (left x hx).trans (left y hy).symm,
    fun x hx y hy => (right x hx).trans (right y hy).symm,?_,?_⟩
  · intro x hx
    have bounds : 0 ≤ m x ∧ m x ≤ min 0.005 (δ/2) := by
      rcases mem_union.mp hx with a | b
      · rw [left x a]
        exact share size ln (by linarith only [rn,total,cap])
      · rw [right x b]
        exact share (rs ⟨x,b⟩) rn (by linarith only [ln,total,cap])
    obtain ⟨ma,mb⟩ := le_min_iff.mp bounds.2
    obtain ⟨wa,wb⟩ := le_min_iff.mp (hi x hx)
    have room : 1 - δ ≤ 1 - w x - m x := by linarith only [mb,wb]
    exact ⟨bounds.1,by linarith only [low x hx,room],by linarith only [ma,wa],room⟩
  · rw [sum_union dis,first,last,total]
  · rw [first,last]
    exact gap
  · intro h
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,first,last]
    linarith only [gap h]

end MultiTotal.Distribution
