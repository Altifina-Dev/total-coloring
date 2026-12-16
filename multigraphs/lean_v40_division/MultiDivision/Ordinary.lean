import MultiDivision.OrdinaryParity

/-! The two requirements on the odd columns at an ordinary core.
The argument only uses the embedding of the late colors. It places
no restrictions on the incidences of the early colors. -/

namespace MultiTotal.Ordinary

open Finset
open scoped Classical
noncomputable section

variable {C L : Type} [Fintype C] [Fintype L] (m : ℕ) (h : C → ℕ) (e : L ↪ C)
    {b d k τ : ℕ} {θ : ℝ}

theorem automatic (large : Fintype.card C ≤ 2*m) :
    (columns m h).card ≤ 2*m :=
  (card_le_univ _).trans large

/-- A single representative receives distinct late colors. Both
the used and the unused colors suffice for the protected quota. -/
theorem single (one : ∀ i, h (e i) ≤ 1) (total : (∑ i, h (e i)) = b)
    (quota : Fintype.card C - 2*m ≤ b) (small : 2*b ≤ Fintype.card L) :
    (columns m h).card ≤ 2*m := by
  by_cases zero : m = 0
  · simp [columns,zero]
  have hits : oddCount (fun i => h (e i)) = b := (oddCount_one _ one).trans total
  have cap (i) : h (e i) ≤ m := (one i).trans (by omega)
  have pair (i) : ∃ t, h (e i) + h (e i) + 2*t = 2 := by
    exact ⟨1-h (e i),by have := one i; omega⟩
  have pass := parity m h e (fun i => h (e i)) cap pair
  have bound : (columns m h).card ≤ Fintype.card C := card_le_univ _
  rw [hits,min_eq_left (show b ≤ Fintype.card L - b by omega),le_min_iff] at pass
  omega

/-- Both parity classes contain at least half the required scale
even after all changes in parity at the representatives. -/
theorem both (a z : L → ℕ) (slack : MultiTotal.Group.Slack (Fintype.card L) b θ d τ)
    (one : ∀ i, z i ≤ 1) (center : (∑ i, z i) + d = Fintype.card L)
    (miss : (∑ i, a i) ≤ τ) (cap : ∀ i, h (e i) ≤ m)
    (pair : ∀ i, ∃ t, h (e i) + a i + z i + 2*t = k+1) :
    θ*Fintype.card L/2 ≤ ((columns m h).card : ℝ) ∧
    θ*Fintype.card L/2 ≤ ((Fintype.card C - (columns m h).card : ℕ) : ℝ) := by
  obtain ⟨lo,hi⟩ := odd_room a z slack one center miss
  let f := fun i => a i + z i
  have pass := parity m h e f (k := k+1) cap (fun i => by
    obtain ⟨t,eq⟩ := pair i
    exact ⟨t,by unfold f; omega⟩)
  have budget : θ*Fintype.card L/2 ≤ ((min (oddCount f) (Fintype.card L - oddCount f) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    apply le_min
    · change 3*θ*Fintype.card L ≤ (oddCount f : ℝ) at lo
      linarith only [lo,Nat.cast_nonneg (α := ℝ) (oddCount f)]
    · have lt : oddCount f ≤ Fintype.card L := card_le_univ _
      rw [Nat.cast_sub lt]
      change (oddCount f : ℝ) ≤ (1-θ)*Fintype.card L at hi
      linarith only [hi,(Nat.cast_le (α := ℝ)).mpr lt]
  exact ⟨budget.trans (Nat.cast_le.mpr (pass.trans (min_le_left _ _))),
    budget.trans (Nat.cast_le.mpr (pass.trans (min_le_right _ _)))⟩

theorem replaced (a z : L → ℕ) (slack : MultiTotal.Group.Slack (Fintype.card L) b θ d τ)
    (one : ∀ i, z i ≤ 1) (center : (∑ i, z i) + d = Fintype.card L)
    (miss : (∑ i, a i) ≤ τ) (cap : ∀ i, h (e i) ≤ m)
    (pair : ∀ i, ∃ t, h (e i) + a i + z i + 2*t = k+1)
    (quota : ((Fintype.card C - 2*m : ℕ) : ℝ) ≤ θ*Fintype.card L/2) :
    (columns m h).card ≤ 2*m ∧ θ*Fintype.card L/2 ≤ ((columns m h).card : ℝ) := by
  obtain ⟨yes,no⟩ := both m h e a z slack one center miss cap pair
  have enough := Nat.cast_le.mp (quota.trans no)
  have bound : (columns m h).card ≤ Fintype.card C := card_le_univ _
  exact ⟨by omega,yes⟩

/-- Convert the protection estimate and the lower palette bound
to the quota required in the nonsingleton construction. -/
theorem scale {q p D : ℕ} {η γ : ℝ} (tp : 0 ≤ θ)
    (under : ((q - 2*m : ℕ) : ℝ) ≤ 3*η*D) (pal : γ*D ≤ p)
    (small : 6*η ≤ θ*γ) : ((q - 2*m : ℕ) : ℝ) ≤ θ*p/2 := by
  linarith only [under,mul_le_mul_of_nonneg_left pal tp,
    mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) D)]

end
end MultiTotal.Ordinary
