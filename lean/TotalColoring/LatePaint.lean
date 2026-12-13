import TotalColoring.LateChoiceMissing

/-! Complete the exterior vertex colors. The early colors determine
the waiting set. On that set use one missing late color per vertex. -/

namespace TotalColoring.Oriented.System

open Finset Extraction
open scoped Classical

variable {Z V C : Type} {L : SimpleGraph V} {M : Classes L C}

/-- Exterior vertices left blank by the early edge classes. -/
noncomputable def Classes.waitingSet [Fintype C] (M : Classes L C) (X : Finset Z) (j : Z ↪ V) :=
  X.filter fun x => M.paint (j x) = none

variable [Fintype Z] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {n d R p : ℕ} {τ₁ τ w θ B : ℝ} {G : SimpleGraph Z} [DecidableRel G.Adj]
    {X : Finset Z} {parts : Finset (Finset Z)} {j : Z ↪ V} {D : System C S n (τ₁ / d) τ}
    (h : D.Link G X parts j w θ B) (T : (D.menu h).Parameters R)
    (pre : Separated h T M) (A : Classes M.remainder (Fin p))

include pre

theorem Separated.late_paint
    (many : ∀ x ∈ M.waitingSet X j, 2 ≤ (univ.filter fun c => A.free c (j x)).card)
    (sparse : ∀ x ∈ M.waitingSet X j, ∀ c, A.free c (j x) →
      ((M.waitingSet X j).filter fun y =>
        (constraint G d θ X parts).Adj x y ∧ A.free c (j y)).card ≤ 1) :
    ∃ f : ↥X → C ⊕ Fin p,
      (∀ x y, (constraint G d θ X parts).Adj x.val y.val → f x ≠ f y) ∧
      (∀ x c, M.paint (j x.val) = some c → f x = .inl c) ∧
      (∀ x, Sum.elim (fun c => M.free c (j x.val)) (fun c => A.free c (j x.val)) (f x)) ∧
      ∀ x c, f x = .inr c → x.val ∈ M.waitingSet X j := by
  let Y := M.waitingSet X j
  obtain ⟨late, free, ok⟩ :=
    LateChoice.of_classes_map (constraint G d θ X parts) Y A j many sparse
  have assign (x : X) : ∃ a : C ⊕ Fin p,
      (∃ c, M.paint (j x.val) = some c ∧ a = .inl c) ∨
      ∃ hy : x.val ∈ Y, a = .inr (late ⟨x.val, hy⟩) := by
    cases eq : M.paint (j x.val) with
    | some c => exact ⟨_, .inl ⟨c, rfl, rfl⟩⟩
    | none =>
      have hy : x.val ∈ Y := mem_filter.mpr ⟨x.property, eq⟩
      exact ⟨_, .inr ⟨hy, rfl⟩⟩
  choose f hf using assign
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x y adj eq
    rcases hf x with ⟨c, px, fx⟩ | ⟨hx, fx⟩ <;>
      rcases hf y with ⟨e, py, fy⟩ | ⟨hy, fy⟩ <;> rw [fx, fy] at eq
    · obtain rfl := Sum.inl.inj eq
      exact pre.proper h T adj c ⟨px, py⟩
    · exact Sum.inl_ne_inr eq
    · exact Sum.inr_ne_inl eq
    · exact ok ⟨x.val, hx⟩ ⟨y.val, hy⟩ adj (Sum.inr.inj eq)
  · intro x c hc
    rcases hf x with ⟨e, he, fx⟩ | ⟨hx, _⟩
    · exact fx.trans (congrArg Sum.inl (Option.some.inj (he.symm.trans hc)))
    · have blank : M.paint (j x.val) = none := (mem_filter.mp hx).2
      rw [hc] at blank
      contradiction
  · intro x
    rcases hf x with ⟨c, hc, fx⟩ | ⟨hx, fx⟩ <;> rw [fx]
    · exact (pre.painted h T (h.incl x.val x.property) c).mp hc
    · exact free ⟨x.val, hx⟩
  · intro x c hc
    rcases hf x with ⟨_, _, fx⟩ | ⟨hx, _⟩
    · exact (Sum.inl_ne_inr (fx.symm.trans hc)).elim
    · exact hx

/-- At each waiting vertex the early classes use every early color.
The palette balance thus leaves room for two late colors. -/
theorem Separated.late_paint_of_degree [DecidableRel L.Adj]
    (balance : ∀ x ∈ M.waitingSet X j, L.degree (j x) + 2 = Fintype.card C + p)
    (sparse : ∀ x ∈ M.waitingSet X j, ∀ c, A.free c (j x) →
      ((M.waitingSet X j).filter fun y =>
        (constraint G d θ X parts).Adj x y ∧ A.free c (j y)).card ≤ 1) :
    ∃ f : ↥X → C ⊕ Fin p,
      (∀ x y, (constraint G d θ X parts).Adj x.val y.val → f x ≠ f y) ∧
      (∀ x c, M.paint (j x.val) = some c → f x = .inl c) ∧
      (∀ x, Sum.elim (fun c => M.free c (j x.val)) (fun c => A.free c (j x.val)) (f x)) ∧
      ∀ x c, f x = .inr c → x.val ∈ M.waitingSet X j := by
  refine pre.late_paint h T A ?_ sparse
  intro x hx
  have blank : M.paint (j x) = none := (mem_filter.mp hx).2
  have old := M.remainder_none (j x) (balance x hx) blank
  have count := A.remainder_degree (j x)
  rw [Fintype.card_fin] at count
  omega

end TotalColoring.Oriented.System
