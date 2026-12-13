import TotalColoring.SlotsTightEvents

/-!
# Resource bounds for simultaneous placement

Each event uses two groups and two slots. Bounds on the weights charged
to each index therefore control all dependencies, including conflicts
between groups of a single part.
-/

namespace TotalColoring.Tight.Event

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] (events : Finset (Event X)) (w : X → ℝ)

omit [Fintype X] in
noncomputable def charged (idx : Event X → X) (x : X) : ℝ :=
  ∑ e ∈ events, if idx e = x then fee w e else 0

omit [Fintype X] in
def Light : Prop :=
  (∀ a, charged events w Event.x a ≤ 1 / 16) ∧
  (∀ a, charged events w Event.y a ≤ 1 / 16) ∧
  (∀ a, charged events w Event.s a ≤ 1 / 16) ∧
  (∀ a, charged events w Event.t a ≤ 1 / 16)

omit [Fintype X] in
theorem Light.bound (low : Light events w) (pos : ∀ s, 0 ≤ w s) (e : Event X)
    (U : Finset (Event X)) (sub : U ⊆ events) (touch : ∀ f ∈ U, neighbor e f) :
    ∑ f ∈ U, fee w f ≤ 1 / 2 := by
  let row (idx : Event X → X) (a : X) (f : Event X) := if idx f = a then fee w f else 0
  let cost (f : Event X) :=
    row Event.x e.x f + row Event.y e.x f + row Event.x e.y f + row Event.y e.y f +
    row Event.s e.s f + row Event.t e.s f + row Event.s e.t f + row Event.t e.t f
  have nn (f) : 0 ≤ cost f := by
    have nonneg (idx a) : 0 ≤ row idx a f := by
      unfold row
      split
      · exact fee_nonneg pos f
      · exact le_rfl
    unfold cost
    repeat' first | exact nonneg _ _ | apply add_nonneg
  have each (f) (hf : f ∈ U) : fee w f ≤ cost f := by
    have h := touch f hf
    have nonneg (idx a) : 0 ≤ row idx a f := by
      unfold row
      split
      · exact fee_nonneg pos f
      · exact le_rfl
    unfold cost
    have one := nonneg Event.x e.x
    have two := nonneg Event.y e.x
    have three := nonneg Event.x e.y
    have four := nonneg Event.y e.y
    have five := nonneg Event.s e.s
    have six := nonneg Event.t e.s
    have seven := nonneg Event.s e.t
    have eight := nonneg Event.t e.t
    rcases h with (h|h)|(h|h)|(h|h)|(h|h)
    all_goals
      first
      | have eq : row Event.x e.x f = fee w f := ite_eq_left h
      | have eq : row Event.y e.x f = fee w f := ite_eq_left h
      | have eq : row Event.x e.y f = fee w f := ite_eq_left h
      | have eq : row Event.y e.y f = fee w f := ite_eq_left h
      | have eq : row Event.s e.s f = fee w f := ite_eq_left h
      | have eq : row Event.t e.s f = fee w f := ite_eq_left h
      | have eq : row Event.s e.t f = fee w f := ite_eq_left h
      | have eq : row Event.t e.t f = fee w f := ite_eq_left h
      linarith only [eq, one, two, three, four, five, six, seven, eight]
  have sum : ∑ f ∈ events, cost f ≤ 1 / 2 := by
    obtain ⟨x, y, s, t⟩ := low
    unfold charged at x y s t
    unfold cost row
    simp only [sum_add_distrib]
    linarith only [x e.x, y e.x, x e.y, y e.y, s e.s, t e.s, s e.t, t e.t]
  exact ((sum_le_sum each).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun f _ _ => nn f))).trans sum

theorem Light.place (low : Light events w) (pos : ∀ s, 0 ≤ w s)
    {allow : X → X → Prop}
    (many : ∀ p ∈ assignments allow, ∀ x z, 1 ≤ w (p x) * (options allow p x z).card)
    (start : (assignments allow).Nonempty)
    (apart : ∀ e ∈ events, e.x ≠ e.y) :
    ∃ p ∈ assignments allow, ∀ e ∈ events, ¬occurs e p := by
  apply placement pos many start events apart
  · intro e he
    have le := low.bound events w pos e {e} (singleton_subset_iff.mpr he) (by
      intro f hf
      obtain rfl := mem_singleton.mp hf
      exact .inl (.inl rfl))
    rw [sum_singleton] at le
    linarith only [le]
  · exact fun e _ U sub near => low.bound events w pos e U sub near

end TotalColoring.Tight.Event
