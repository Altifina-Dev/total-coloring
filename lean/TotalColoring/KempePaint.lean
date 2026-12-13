import TotalColoring.LateComplete

/-! Extend the early vertex colours by a prescribed choice on the
waiting set. A late colour has exactly the same weighted support
before and after this extension. -/

namespace TotalColoring.Oriented.System

open Finset Extraction
open scoped Classical

variable {Z V C : Type} {L : SimpleGraph V} {M : Classes L C}
    [Fintype C] [DecidableEq C] {p : ℕ} {X : Finset Z}

theorem Classes.late_paint_weight (M : Classes L C) (j : Z ↪ V)
    (late : ↥(M.waitingSet X j) → Fin p) (f : ↥X → C ⊕ Fin p)
    (agree : ∀ x c, f x = .inr c ↔ ∃ hx : x.val ∈ M.waitingSet X j, late ⟨x.val, hx⟩ = c)
    (weight : Z → ℝ) (c : Fin p) :
    (∑ x : X, if f x = .inr c then weight x.val else 0) =
      ∑ x : M.waitingSet X j, if late x = c then weight x.val else 0 := by
  let embed (x : M.waitingSet X j) : X := ⟨x.val, (mem_filter.mp x.property).1⟩
  rw [← sum_filter, ← sum_filter]
  symm
  apply sum_bij (fun x _ => embed x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (agree (embed x) c).mpr ⟨x.property, (mem_filter.mp hx).2⟩⟩
  · intro x _ y _ eq
    exact Subtype.ext (congrArg (fun z : X => z.val) eq)
  · intro x hx
    obtain ⟨wait, color⟩ := (agree x c).mp (mem_filter.mp hx).2
    exact ⟨⟨x.val, wait⟩, mem_filter.mpr ⟨mem_univ _, color⟩, rfl⟩
  · exact fun _ _ => rfl

variable [Fintype Z] [Fintype V] [DecidableEq V]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ} {G : SimpleGraph Z} [DecidableRel G.Adj]
    {parts : Finset (Finset Z)} {j : Z ↪ V} {D : System C S n (τ₁ / d) τ}
    (h : D.Link G X parts j w θ B) (T : (D.menu h).Parameters R)
    (pre : Separated h T M) (A : Classes M.remainder (Fin p))

include pre in
theorem Separated.paint_from_late (late : ↥(M.waitingSet X j) → Fin p)
    (free : ∀ x, A.free (late x) (j x.val))
    (ok : ∀ x y, (constraint G d θ X parts).Adj x.val y.val → late x ≠ late y) :
    ∃ f : ↥X → C ⊕ Fin p,
      (∀ x y, (constraint G d θ X parts).Adj x.val y.val → f x ≠ f y) ∧
      (∀ x c, M.paint (j x.val) = some c → f x = .inl c) ∧
      (∀ x, (M.join A).free (f x) (j x.val)) ∧
      ∀ x c, f x = .inr c ↔ ∃ hx : x.val ∈ M.waitingSet X j, late ⟨x.val, hx⟩ = c := by
  have assign (x : X) : ∃ a : C ⊕ Fin p,
      (∀ c, a = .inl c ↔ M.paint (j x.val) = some c) ∧
      (∀ c, a = .inr c ↔ ∃ hx : x.val ∈ M.waitingSet X j, late ⟨x.val, hx⟩ = c) := by
    cases eq : M.paint (j x.val) with
    | some c =>
      have old : x.val ∉ M.waitingSet X j := by simp [Classes.waitingSet, eq]
      exact ⟨.inl c, by simp, by simp [old]⟩
    | none =>
      have wait : x.val ∈ M.waitingSet X j := mem_filter.mpr ⟨x.property, eq⟩
      refine ⟨.inr (late ⟨x.val, wait⟩), by simp, ?_⟩
      exact fun _ => ⟨fun h => ⟨wait, Sum.inr.inj h⟩, fun ⟨_, h⟩ => congrArg Sum.inr h⟩
  choose f hf using assign
  refine ⟨f, ?_, fun x c => ((hf x).1 c).mpr, ?_, fun x => (hf x).2⟩
  · intro x y adj eq
    cases color : f y with
    | inl c =>
      exact pre.proper h T adj c ⟨((hf x).1 c).mp (eq.trans color), ((hf y).1 c).mp color⟩
    | inr c =>
      obtain ⟨wx, cx⟩ := ((hf x).2 c).mp (eq.trans color)
      obtain ⟨wy, cy⟩ := ((hf y).2 c).mp color
      exact ok ⟨x.val, wx⟩ ⟨y.val, wy⟩ adj (cx.trans cy.symm)
  · intro x
    cases color : f x with
    | inl c => exact (pre.painted h T (h.incl x.val x.property) c).mp (((hf x).1 c).mp color)
    | inr c =>
      obtain ⟨wx, rfl⟩ := ((hf x).2 c).mp color
      exact free ⟨x.val, wx⟩

end TotalColoring.Oriented.System
