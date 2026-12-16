import MultiTrade.Palette
import MultiTrade.SwitchCoverage

/-! On each participating core only the two chosen sets of colors
change their signed discrepancy. -/

namespace MultiTotal.Trade

open Finset Bits
open scoped Classical
noncomputable section

variable {V E C L I : Type} {G : Graph V E} {M : G.Painting (C ⊕ L)} {O : Finset V}
    {A B : I → Finset V} {x : I → V} {P Q : I → Finset (C ⊕ L)}
    {σ : I → ((C ⊕ L) ≃ (C ⊕ L))}

theorem Switch.effect (h : Switch G M O A B x P Q σ) (i : I) (s : ℤ)
    (zero : ∀ l ∈ P i ∪ Q i, M.offset (A i) (B i) s l = 0) :
    Effect (M.offset (A i) (B i) s) (h.painting.offset (A i) (B i) s) (P i) (Q i) := by
  constructor
  · intro l hp
    have old := zero l (mem_union_left _ hp)
    have paid := h.loss_left i hp
    have gain : h.painting.coverage (B i) l = M.coverage (B i) l + 1 :=
      h.reverse.gain_left i hp
    refine ⟨old,?_⟩
    unfold Graph.Painting.offset at old ⊢
    omega
  · intro l hq
    have old := zero l (mem_union_right _ hq)
    have paid : h.painting.coverage (B i) l + 1 = M.coverage (B i) l :=
      h.reverse.loss_left i hq
    have gain := h.gain_left i hq
    refine ⟨old,?_⟩
    unfold Graph.Painting.offset at old ⊢
    omega
  · intro l hp hq
    have a := h.coverage_left i l
    have b := h.coverage_right i l
    simp only [ite_eq_right hp,ite_eq_right hq,add_zero] at a b
    rw [Graph.Painting.offset,Graph.Painting.offset,a,b]

def early (s : C ⊕ L → ℤ) (i : C) : ℝ := s (.inl i)

def finalPart (s : C ⊕ L → ℤ) (i : L) : ℤ := s (.inr i)

variable [Fintype L] {s t : C ⊕ L → ℤ} {D F : Finset (C ⊕ L)}

theorem Effect.before (h : Effect s t D F) (ld : D ⊆ late C L) (lf : F ⊆ late C L) :
    early t = early s := by
  ext i
  rw [Trade.early,Trade.early,h.rest _ (fun a => not_late i (ld a)) (fun b => not_late i (lf b))]

variable [Fintype C] {p d : ℕ} {θ γ η m g : ℝ}

theorem Effect.bounds (h : Effect s t D F) (ld : D ⊆ late C L) (lf : F ⊆ late C L)
    (dis : Disjoint D F) (cd : D.card = ⌊θ*p⌋₊) (cf : F.card = ⌊θ*p⌋₊)
    (old : BipBounds (early s) (finalPart s) d m g) (sc : Attach.Scale p d θ γ η)
    (pal : p + Fintype.card C = d + 2) (mp : 0 < m) (gn : 0 ≤ g)
    (low : halfSum (early s) (finalPart s) < θ*p) :
    BipBounds (early t) (finalPart t) d m g ∧
      θ*p/2 ≤ halfSum (early t) (finalPart t) ∧ halfSum (early t) (finalPart t) < 3*θ*p := by
  rw [h.before ld lf]
  exact old.exchanged sc pal mp gn low (fun i => h.change (.inr i))
    ((h.count ld lf dis).trans (by rw [cd,cf,two_mul]))

end
end MultiTotal.Trade
