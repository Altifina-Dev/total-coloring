import TotalColoring.FlowBudget
import TotalColoring.FlowChoice
import TotalColoring.FlowChoiceRatio

/-! A common choice for pair exclusions, ordinary hit counts and
weighted sums. Each weighted test is charged in proportion to its
weight at the outcome. -/

namespace TotalColoring.Flow

open Finset Divide Selection
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A]

open FlowChoice

theorem limit_price {u : ℝ} (hu : 0 ≤ u) (m j : ℕ) :
    (2*u) ^ limit m j u / (limit m j u).factorial ≤ (1/2:ℝ)^(j+m+1) := by
  have ratio : 6*u ≤ (1/2:ℝ) * limit m j u := by linarith only [hu,limit_lower m j u]
  have pos : 0 < limit m j u := Nat.succ_pos _
  exact (price_ratio hu pos ratio).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold limit; omega))

variable [DecidableEq I] {T U : Type} [Fintype T] [Fintype U]

theorem simultaneous (D : Source I A) (C : I → A → I → A → Prop)
    (H : T → I → A → Prop) (k : T → ℕ) (t : T → ℝ)
    (f : U → I → A → ℝ) (m : U → ℕ) {p : ℝ}
    (sym : ∀ i a j b, C i a j b → C j b i a)
    (pairs : ∀ i a, 0 < D.atom i a → ∑ j ∈ univ.erase i, chance D j (C i a j) ≤ p)
    (freq : ∀ r, ∑ i, chance D i (H r i) ≤ t r)
    (length : ∀ r, 0 < k r) (ratio : ∀ r, 12*t r ≤ k r)
    (rangeF : ∀ r i a, 0 ≤ f r i a ∧ f r i a ≤ 1)
    (budgeted : ∀ i a, 0 < D.atom i a → 4*p +
      2*((∑ r, if H r i a then (1/2:ℝ)^k r else 0) +
        ∑ r, (1/2:ℝ)^m r * f r i a) ≤ 1/4) :
    ∃ x : I → A, (∀ i, 0 < D.atom i (x i)) ∧ (∀ i j, i ≠ j → ¬ C i (x i) j (x j)) ∧
      (∀ r, (univ.filter fun i => H r i (x i)).card ≤ k r) ∧
      ∀ r, ∑ i, f r i (x i) ≤ 32 * mean D (f r) + 2*m r + 6 := by
  obtain ⟨n,cut⟩ := block_cutoff (fun r => Function.uncurry (f r))
  let B : T ⊕ U × Fin n → I → A → Prop :=
    Sum.elim H (fun b => band (f b.1) b.2.val)
  let L : T ⊕ U × Fin n → ℕ :=
    Sum.elim k (fun b => limit (m b.1) b.2.val (rate D (f b.1) b.2.val))
  let E : T ⊕ U × Fin n → ℝ :=
    Sum.elim t (fun b => rate D (f b.1) b.2.val)
  let W : T ⊕ U × Fin n → ℝ :=
    Sum.elim (fun r => (1/2:ℝ)^k r) (fun b => (1/2:ℝ)^(b.2.val+m b.1+1))
  have mass (r) : ∑ i, chance D i (B r i) ≤ E r := by
    cases r with
    | inl v => exact freq v
    | inr b => exact le_rfl
  have cost (r) : (2 * E r) ^ L r / (L r).factorial ≤ W r := by
    cases r with
    | inl v =>
      have tn : 0 ≤ t v := (sum_nonneg fun i _ => chance_nn D i (H v i)).trans (freq v)
      have low : 6 * t v ≤ (1/2:ℝ) * (k v : ℝ) := by linarith only [ratio v]
      exact price_ratio tn (length v) low
    | inr b => exact limit_price (rate_nn D _ _) _ _
  have enough (i a) (pos : 0 < D.atom i a) :
      4*p + 2*(∑ r, if B r i a then W r else 0) ≤ 1/4 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine le_trans ?_ (budgeted i a pos)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
    refine sum_le_sum fun r _ => ?_
    exact (Fin.sum_univ_eq_sum_range
      (fun j => if band (f r) j i a then (1/2:ℝ)^(j+m r+1) else 0) n).trans_le
      (charge (m r) (rangeF r) n i a)
  obtain ⟨x,pos,safe,ok⟩ := FlowChoice.select D C B L E W sym pairs mass cost enough
  exact ⟨x,pos,safe,fun r => ok (.inl r),fun r =>
    budget (m r) D (rangeF r) (cut r) x (fun j hj => ok (.inr (r,⟨j,hj⟩)))⟩

end
end TotalColoring.Flow
