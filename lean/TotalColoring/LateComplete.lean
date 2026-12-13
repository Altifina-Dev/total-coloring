import TotalColoring.LateCombine
import TotalColoring.LatePaint
import TotalColoring.LateEndgame

/-! Composition for the exterior vertices and the physical edges.
The remaining division hypothesis starts with an arbitrary coloring
of the remaining edges. It must prepare the small palettes and
implement the binary divisions while preserving the target bounds. -/

namespace TotalColoring.Oriented.System

open Finset Extraction LateChoice
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R p : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {parts : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Link G X parts j w θ B}
    {T : (D.menu h).Parameters R} {L : SimpleGraph V} [DecidableRel L.Adj] {M : Classes L C}

def Classes.covers {V C : Type} {L : SimpleGraph V} (A : Classes L C) :=
  ∀ x y, L.Adj x y → ∃ c, A.edge c x y

theorem Separated.complete_exterior (pre : Separated h T M)
    (balance : ∀ v ∈ S, L.degree v + 2 = Fintype.card C + p)
    (outside : ∀ v ∉ S, M.remainder.degree v + 1 ≤ p)
    (target : Classes M.remainder (Fin p) → Prop)
    (divide : ∀ A : Classes M.remainder (Fin p), A.covers →
      (∀ v ∈ S, M.paint v = none → (univ.filter fun c => A.free c v).card = 2) →
      ∃ (Ω : Type) (k : ℕ), Nonempty (Endgame (constraint G d θ X parts) (M.waitingSet X j)
        j (fun B => B.covers ∧ target B) Ω k)) :
    ∃ (B : Classes M.remainder (Fin p)) (f : ↥X → C ⊕ Fin p),
      target B ∧ (M.join B).covers ∧
      (∀ x y, (constraint G d θ X parts).Adj x.val y.val → f x ≠ f y) ∧
      (∀ x c, M.paint (j x.val) = some c → f x = .inl c) ∧
      (∀ x, (M.join B).free (f x) (j x.val)) ∧
      ∀ x c, f x = .inr c → x.val ∈ M.waitingSet X j := by
  obtain ⟨A, cover, two⟩ := pre.late_classes balance outside
  obtain ⟨Ω, k, ⟨plan⟩⟩ := divide A cover two
  obtain ⟨B, ⟨full, ok⟩, sparse⟩ := plan.finish _ _ _ _
  have many (x) (hx : x ∈ M.waitingSet X j) :
      2 ≤ (univ.filter fun c => B.free c (j x)).card := by
    obtain ⟨ext, blank⟩ := mem_filter.mp hx
    exact (B.two_free full _ (M.remainder_none _ (balance _ (h.incl x ext)) blank)).ge
  obtain ⟨f, proper, extendsOld, free, late⟩ := pre.late_paint h T B many sparse
  refine ⟨B, f, ok, M.join_cover B full, proper, extendsOld, ?_, late⟩
  intro x
  have a := free x
  cases eq : f x <;> rw [eq] at a <;> exact a

end
end TotalColoring.Oriented.System
