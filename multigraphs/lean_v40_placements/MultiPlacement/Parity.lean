import MultiPlacement.ParityShape
import MultiPlacement.Plan
import MultiContacts.Pick

/-! Lower bound on odd columns in a selected ordinary part.
Only late colors are used to witness the lower bound. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Attach
open scoped Classical
noncomputable section

variable {V E F I J C : Type} [Fintype V] [Fintype E] [Fintype J] [Fintype C]
    {G : Graph V E} {G' : Graph V F} {B T : J → Type}
    [∀ l, Fintype (B l)] [∀ l, Fintype (T l)]
    {loc : V → Option (Σ l, B l)} {sep : Separate G loc} {K : ∀ l, Graph (B l) (T l)}
    {p : ℕ} {θ₂ b : ℝ} {M : (assemble G loc sep K).Painting (Fin p)}
    {A : G'.Painting (C ⊕ Fin p)} {P : Parts I V} {S U W : J → Finset V}
    {paired : J → Prop} {s : J → ℤ}

theorem parity {R : Finset V} {l : J}
    (eq : part loc l = R) (many : 2 ≤ Fintype.card (B l))
    (model : Model (K l) p p (load G loc l) θ₂)
    (fresh : ∀ x c, A.hit (.inr c) x ↔ (expand M).hit c x) :
    θ₂*p/2 ≤ ((Ordinary.columns R.card (A.coverage R)).card:ℝ) := by
  subst R
  have data := FinalStep.shape G loc sep K l many model
  refine data.parity_lower M _ _ Function.Embedding.inr ?_ (fun _ => A.coverage_le_card _ _)
  intro c
  rw [(expand M).coverage_of_hit A Function.Embedding.inr fresh,
    (expand M).coverage_boundary,expand_boundary]
  exact ⟨_,rfl⟩

theorem Placed.parity {picked : I → Prop}
    (h : Placed G S U W paired s p θ₂ b loc K)
    (all : ∀ i, picked i → ∃ l, S l = P.part i ∪ P.part (P.opposite i))
    (fresh : ∀ x c, A.hit (.inr c) x ↔ (expand M).hit c x)
    (i : I) (fixed : P.opposite i = i) (chosen : picked i) :
    θ₂*p/2 ≤ ((Ordinary.columns (P.part i).card (A.coverage (P.part i))).card:ℝ) := by
  obtain ⟨l,hl⟩ := all i chosen
  rw [fixed,union_idempotent] at hl
  exact Placement.parity ((h.parts l).trans hl) (h.many l) (h.model l) fresh

theorem Placed.visible {Y : Type} [Fintype Y] {D : Graph V Y} [DecidableRel D.underlying.Adj]
    {small : I → Prop} {d : ℕ} {t θ η : ℝ}
    (h : Placed G S U W paired s p θ₂ b loc K)
    (all : ∀ i, Contacts.Pick D P t small d θ i → ∃ l, S l = P.part i ∪ P.part (P.opposite i))
    (fresh : ∀ x c, A.hit (.inr c) x ↔ (expand M).hit c x)
    (bounds : D.SmallBounds P small d θ η) (tp : 0 < θ) (dp : 0 < d)
    (i : I) (fixed : P.opposite i = i) (sm : small i) (vis : Contacts.Visible D P t d i) :
    θ₂*p/2 ≤ ((Ordinary.columns (P.part i).card (A.coverage (P.part i))).card:ℝ) :=
  h.parity all fresh i fixed (Contacts.ordinary bounds sm fixed tp dp vis)

end
end MultiTotal.Placement
