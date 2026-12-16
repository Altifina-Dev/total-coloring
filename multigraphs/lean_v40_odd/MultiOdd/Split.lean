import MultiOdd.Layer

/-! Step 2 of the odd-set inequality. The contribution includes only
the slack in this group and the added edges of this group in the cut.
The two cases not paid in full are isolated in `Contribution.needs_help`. -/

namespace MultiTotal.Odd

open MultiTotal.Group
noncomputable section

/-- Slack at the extra vertex and any edges from it forced into the
cut because all representatives lie on the opposite side. -/
def centerCost (p z i o : ℕ) (center : Bool) : ℝ :=
  if center then (p:ℝ) - z + (if i = 0 then z else 0)
  else if o = 0 then z else 0

structure Contribution (p : ℕ) (θ : ℝ) (i o : ℕ) (center : Bool) (cost : ℝ) : Prop where
  basic : 0.88*(p:ℝ) ≤ cost
  many : 2 ≤ min i o → 1.7*(p:ℝ) < cost
  all_but_one : o = 1 → (p:ℝ) ≤ cost
  with_center : center = true → 0 < o → (p:ℝ) ≤ cost
  center_only : i = 0 → (p:ℝ) ≤ cost
  full : o = 0 → (1-4*θ)*p ≤ cost

variable {p b k e z τ i o : ℕ} {θ rep cost : ℝ} {center : Bool}

theorem contribution (div : Division k (min i o) e) (big : 1000 ≤ k)
    (size : 100*k ≤ p) (h : Slack p b θ z τ) (small : θ ≤ 1/100)
    (room : 4 ≤ θ*p) (met : 0 < i ∨ center = true) (nn : 0 ≤ rep)
    (erased : o = 1 → 0.45*(p:ℝ) < rep) (full : o = 0 → (τ:ℝ) ≤ rep)
    (lower : ((e*layer p k : ℕ):ℝ) + rep + centerCost p z i o center ≤ cost) :
    Contribution p θ i o center cost := by
  have pn := Nat.cast_nonneg (α := ℝ) p
  have zn := Nat.cast_nonneg (α := ℝ) z
  have en := Nat.cast_nonneg (α := ℝ) (e*layer p k)
  have half : 2*(z:ℝ) ≤ p := by exact_mod_cast h.half
  have free : 0 ≤ centerCost p z i o center := by
    unfold centerCost
    split <;> split <;> linarith only [half,pn,zn]
  have pay (hi : 0 < i) (ho : 0 < o) : 0.88*(p:ℝ) ≤ ((e*layer p k : ℕ):ℝ) := by
    by_cases one : min i o = 1
    · exact div.single_layer big size one
    have two := div.many_layer big size (by omega)
    linarith only [two,pn]
  have alone (none : i = 0) : (p:ℝ) ≤ cost := by
    have c := met.resolve_left (by omega)
    simp only [centerCost,c,none,ite_true] at lower
    linarith only [en,nn,lower]
  have all (ho : o = 0) : (1-4*θ)*p ≤ cost := by
    obtain ⟨outside,inside⟩ := h.combined room
    cases center
    · simp only [centerCost,Bool.false_eq_true,ite_false,ho,ite_true] at lower
      linarith only [en,full ho,lower,outside]
    · simp only [centerCost,ite_true] at lower
      split at lower <;> linarith only [en,full ho,lower,inside,zn]
  refine ⟨?_,?_,?_,?_,alone,all⟩
  · by_cases hi : i = 0
    · linarith only [alone hi,pn]
    by_cases ho : o = 0
    · linarith only [all ho,mul_le_mul_of_nonneg_right small pn,pn]
    linarith only [pay (by omega) (by omega),lower,nn,free]
  · intro two
    linarith only [div.many_layer big size two,lower,nn,free]
  · intro ho
    by_cases hi : i = 0
    · exact alone hi
    linarith only [pay (by omega) (by omega),lower,erased ho,free,pn]
  · intro c ho
    by_cases hi : i = 0
    · exact alone hi
    simp only [centerCost,c,hi,ite_true,ite_false] at lower
    linarith only [pay (by omega) ho,lower,nn,half,pn]

theorem Contribution.needs_help (h : Contribution p θ i o center cost) (lt : cost < p) :
    (i = 1 ∧ center = false) ∨ o = 0 := by
  by_cases ho : o = 0
  · exact Or.inr ho
  have away : center = false := by
    cases center with
    | false => rfl
    | true => exact (lt.not_ge (h.with_center rfl (by omega))).elim
  have nonzero : i ≠ 0 := fun hi => lt.not_ge (h.center_only hi)
  have not_one : o ≠ 1 := fun one => lt.not_ge (h.all_but_one one)
  have few : ¬ 2 ≤ min i o := by
    intro two
    linarith only [lt,h.many two,Nat.cast_nonneg (α := ℝ) p]
  exact Or.inl ⟨by omega,away⟩

theorem Contribution.two {i' o' : ℕ} {center' : Bool} {θ' cost' : ℝ}
    (h : Contribution p θ i o center cost)
    (h' : Contribution p θ' i' o' center' cost') : (p:ℝ) ≤ cost + cost' := by
  linarith only [h.basic,h'.basic,Nat.cast_nonneg (α := ℝ) p]

end
end MultiTotal.Odd
