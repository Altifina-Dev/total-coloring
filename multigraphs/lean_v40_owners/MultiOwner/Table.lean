import MultiOwner.Limits
import MultiOwner.Classes

/-! The matching theorem needs a bound on omitted slots in each
row, a lower bound in each column and one total count. -/

namespace MultiTotal.Owners

open Finset TotalColoring.Tight
open scoped Classical
noncomputable section

variable {V X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C]

def Restricted (A : X → X → Prop) (d g z l : ℝ) : Prop :=
  ∃ (B : X → X → Prop) (rare : Finset X) (ω : X → ℝ),
    (∀ x y, B x y → A x y) ∧ (rare.card : ℝ) ≤ 13000*g*z*d ∧
    (assignments B).Nonempty ∧
    (∀ y, 0 < ω y ∧ ω y ≤ d/4) ∧
    (∀ y ∉ rare, ω y = 20) ∧ (∀ y ∈ rare, ω y = 20/(l/8)) ∧
    ∀ p ∈ assignments B, ∀ x, 2*d/ω (p x) ≤ (swaps B p x).card

theorem restrict_table (S : Finset V) (U : X → Finset V) (b : V → Finset C)
    (slots : X → C) {α g z l ρ ν d : ℝ} (h : Limits α g z l ρ ν)
    (dp : 0 < d) (large : 80 ≤ l/8*d) (size : 0.48*d ≤ (Fintype.card X : ℝ))
    (inside : ∀ x, U x ⊆ S) (small : ∀ x, (U x).card ≤ 2)
    (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (cap : ∀ c, ((univ.filter fun y => slots y = c).card : ℝ) ≤ 3*g)
    (few : ∀ v ∈ S, ((b v).card : ℝ) ≤ 2*α*d)
    (total : (∑ v ∈ S, ((b v).card : ℝ)) ≤ 200*z*d^2)
    (room : ∀ y, ((S.filter fun v => slots y ∈ b v).card : ℝ) + l/8*d ≤ Fintype.card X) :
    Restricted (allowed U b slots) d g z l := by
  obtain ⟨le,tiny,cost⟩ := h.restrictions dp.le
  have rows (x) := allowed_rows S U b slots inside small h.nonneg
    (mul_nonneg h.positive.le dp.le) cap few x
  have cols (y) : l/8*d ≤ ((column (allowed U b slots) y).card : ℝ) := by
    have pay := (Nat.cast_le (α := ℝ)).mpr (allowed_column S U b slots inside apart y)
    rw [Nat.cast_add] at pay
    linarith only [pay,room y]
  have mass := allowed_total S U b slots inside apart h.nonneg cap total
  obtain ⟨B,R,less,rare,exists',bounds,sw⟩ :=
    restrict_slots (allowed U b slots) d (l/8*d) (g*z*d) le large size tiny
      (fun x => by linarith only [rows x,cost]) cols
      (mass.trans_eq (by ring))
  refine ⟨B,R,weights R d (l/8*d),less,rare.trans_eq (by ring),exists',bounds,
    fun y hy => by simp [weights,hy],?_,sw⟩
  intro y hy
  simp only [weights,hy,ite_true]
  have lp := h.width_pos
  field_simp

end
end MultiTotal.Owners
