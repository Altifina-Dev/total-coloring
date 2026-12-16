import MultiOdd.Split
import MultiGroup.Sides

/-! The sum of the representative slack on a cut set. In a paired
group each side has its own distribution, but removing a single
representative loses only one term of their joint sum. -/

namespace MultiTotal.Odd

open MultiTotal.Group Finset
noncomputable section

variable {C D : Type} [Fintype C] [Fintype D]
    {p b k e z τ i o : ℕ} {θ cost : ℝ} {center : Bool} {f : C → ℕ}

theorem paired_erased {zA zB τA τB : ℕ} {s : ℤ} {g : D → ℕ}
    (h : Slack p b θ z τ) (small : θ ≤ 1/100)
    (sides : Sides p z τ s zA zB τA τB) (left : Bins τA f) (right : Bins τB g)
    (bigA : 1000 ≤ Fintype.card C) (bigB : 1000 ≤ Fintype.card D)
    (sizeA : 100*Fintype.card C ≤ p) (sizeB : 100*Fintype.card D ≤ p)
    (x : C ⊕ D) : 0.45*(p:ℝ) < (τ:ℝ) - Sum.elim f g x := by
  have total := sides.sum
  cases x with
  | inl a => exact erased_slack h small left (by omega) bigA sizeA a
  | inr b => exact erased_slack h small right (by omega) bigB sizeB b

theorem rep_slack (T : Finset C) (outside : Fintype.card C - T.card = o)
    (total : ∑ x, f x = τ) (cap : ∀ x, 0.45*(p:ℝ) < (τ:ℝ) - f x) :
    0 ≤ ((∑ x ∈ T, f x : ℕ) : ℝ) ∧
    (o = 1 → 0.45*(p:ℝ) < ((∑ x ∈ T, f x : ℕ) : ℝ)) ∧
    (o = 0 → (τ:ℝ) ≤ ((∑ x ∈ T, f x : ℕ) : ℝ)) := by
  classical
  have card : (univ \ T).card = o := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,outside]
  rw [← sum_sdiff (subset_univ T)] at total
  refine ⟨Nat.cast_nonneg _,?_,?_⟩
  · intro one
    obtain ⟨x,hx⟩ := card_eq_one.mp (card.trans one)
    rw [hx,sum_singleton] at total
    have eq : (f x:ℝ) + ((∑ y ∈ T, f y : ℕ) : ℝ) = τ := by exact_mod_cast total
    linarith only [cap x,eq]
  · intro none
    rw [card_eq_zero.mp (card.trans none),sum_empty,zero_add] at total
    rw [total]

theorem contribution_of_sum (T : Finset C) (outside : Fintype.card C - T.card = o)
    (total : ∑ x, f x = τ) (cap : ∀ x, 0.45*(p:ℝ) < (τ:ℝ) - f x)
    (div : Division k (min T.card o) e) (big : 1000 ≤ k)
    (size : 100*k ≤ p) (h : Slack p b θ z τ) (small : θ ≤ 1/100)
    (room : 4 ≤ θ*p) (met : 0 < T.card ∨ center = true)
    (lower : ((e*layer p k : ℕ):ℝ) + ((∑ x ∈ T, f x : ℕ) : ℝ) +
      centerCost p z T.card o center ≤ cost) :
    Contribution p θ T.card o center cost := by
  obtain ⟨nn,erased,full⟩ := rep_slack T outside total cap
  exact contribution div big size h small room met nn erased full lower

end
end MultiTotal.Odd
