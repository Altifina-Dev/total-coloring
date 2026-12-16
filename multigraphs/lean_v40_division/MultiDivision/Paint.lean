import MultiDivision.Contacts

/-! Extend the exterior labels without changing any early label.
The support of a late color is exactly the corresponding subset
of the waiting vertices. -/

namespace MultiTotal.Bits

open Finset Graph TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {Z C B : Type} [DecidableEq C] [DecidableEq B] {O : Finset Z}

def waiting (O : Finset Z) (paint : Z → Option C) :=
  O.filter fun v => paint v = none

variable (paint : Z → Option C)

theorem color_weight (late : ↥(waiting O paint) → B) (f : ↥O → C ⊕ B)
    (agree : ∀ x c, f x = .inr c ↔ ∃ hx : x.val ∈ waiting O paint, late ⟨x.val, hx⟩ = c)
    (weight : Z → ℝ) (c : B) :
    (∑ x : O, if f x = .inr c then weight x.val else 0) =
      ∑ x : waiting O paint, if late x = c then weight x.val else 0 := by
  let embed (x : waiting O paint) : O := ⟨x.val, (mem_filter.mp x.property).1⟩
  rw [← sum_filter, ← sum_filter]
  symm
  apply sum_bij (fun x _ => embed x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (agree (embed x) c).mpr ⟨x.property, (mem_filter.mp hx).2⟩⟩
  · intro x _ y _ eq
    exact Subtype.ext (congrArg (fun z : O => z.val) eq)
  · intro x hx
    obtain ⟨wait, color⟩ := (agree x c).mp (mem_filter.mp hx).2
    exact ⟨⟨x.val, wait⟩, mem_filter.mpr ⟨mem_univ _, color⟩, rfl⟩
  · exact fun _ _ => rfl

omit [DecidableEq C] [DecidableEq B] in
theorem extend_labels (J : SimpleGraph Z)
    (proper : ∀ x y, J.Adj x y → ∀ c, ¬(paint x = some c ∧ paint y = some c))
    (late : ↥(waiting O paint) → B)
    (ok : ∀ x y, J.Adj x.val y.val → late x ≠ late y) :
    ∃ f : ↥O → C ⊕ B,
      (∀ x y, J.Adj x.val y.val → f x ≠ f y) ∧
      (∀ x c, f x = .inl c ↔ paint x.val = some c) ∧
      ∀ x c, f x = .inr c ↔ ∃ hx : x.val ∈ waiting O paint, late ⟨x.val, hx⟩ = c := by
  have assign (x : O) : ∃ a : C ⊕ B,
      (∀ c, a = .inl c ↔ paint x.val = some c) ∧
      (∀ c, a = .inr c ↔ ∃ hx : x.val ∈ waiting O paint, late ⟨x.val, hx⟩ = c) := by
    cases eq : paint x.val with
    | some c =>
      have old : x.val ∉ waiting O paint := by simp [waiting, eq]
      exact ⟨.inl c, by simp, by simp [old]⟩
    | none =>
      have wait : x.val ∈ waiting O paint := mem_filter.mpr ⟨x.property, eq⟩
      refine ⟨.inr (late ⟨x.val, wait⟩), by simp, ?_⟩
      exact fun _ => ⟨fun h => ⟨wait, Sum.inr.inj h⟩, fun ⟨_, h⟩ => congrArg Sum.inr h⟩
  choose f hf using assign
  refine ⟨f, ?_, fun x => (hf x).1, fun x => (hf x).2⟩
  intro x y adj eq
  cases color : f y with
  | inl c =>
    exact proper _ _ adj c ⟨((hf x).1 c).mp (eq.trans color), ((hf y).1 c).mp color⟩
  | inr c =>
    obtain ⟨wx, cx⟩ := ((hf x).2 c).mp (eq.trans color)
    obtain ⟨wy, cy⟩ := ((hf y).2 c).mp color
    exact ok ⟨x.val, wx⟩ ⟨y.val, wy⟩ adj (cx.trans cy.symm)

theorem original_weight (f : ↥O → C ⊕ B)
    (agree : ∀ x c, f x = .inl c ↔ paint x.val = some c) (weight : Z → ℝ) (c : C) :
    (∑ x : O, if f x = .inl c then weight x.val else 0) =
      ∑ x ∈ O.filter (fun v => paint v = some c), weight x := by
  rw [sum_filter]
  refine Eq.trans ?_ (sum_attach O (fun x => if paint x = some c then weight x else 0))
  exact sum_congr rfl fun x _ => by simp only [agree x c]

end
end MultiTotal.Bits
