import MultiSlot.Paired
import MultiInc.SignedFlip

/-! Make one set of choices per paired core, and read the counts
in the opposite order at its other part. -/

namespace MultiTotal.Slots

open Finset TotalColoring.Host Stage
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype I] [Fintype C] {G : Graph V E}
    (P : Parts I V) (A : G.Painting C) (target : I → Prop) (F : I → Finset C)
    {d g : ℕ}

def planAt (i : I) (d g : ℕ) (L R U W : C → ℕ) :=
  PairedPlan d g (P.part i).card (P.part (P.opposite i)).card
    (A.offset (P.part i) (P.part (P.opposite i)) (difference P i))
    (F i) (F (P.opposite i)) L R U W

omit [Fintype I] in
theorem flip_plan (i : I) {L R U W : C → ℕ} (p : planAt P A F (P.opposite i) d g L R U W) :
    planAt P A F i d g R L W U := by
  unfold planAt at p ⊢
  rw [P.inv] at p
  refine ⟨p.right,p.left,fun c => (p.apart c).symm,?_⟩
  intro c
  have bal := p.balance c
  unfold Graph.Painting.offset difference at bal ⊢
  rw [P.inv] at bal
  omega

theorem consistent (closed : ∀ i, target i → target (P.opposite i))
    (give : ∀ i, target i → P.opposite i ≠ i → ∃ L R U W, planAt P A F i d g L R U W) :
    ∃ B T : I → C → ℕ, ∀ i, target i → P.opposite i ≠ i →
      planAt P A F i d g (B i) (B (P.opposite i)) (T i) (T (P.opposite i)) := by
  choose! L R U W h using give
  let e := Fintype.equivFin I
  let side (a b : I → C → ℕ) (i : I) :=
    if e i < e (P.opposite i) then a i else b (P.opposite i)
  refine ⟨side L R,side U W,?_⟩
  intro i hi pair
  have ne : e i ≠ e (P.opposite i) := fun eq => pair (e.injective eq.symm)
  rcases ne.lt_or_gt with lt|gt
  · simp only [side,P.inv i,ite_eq_left lt,ite_eq_right lt.not_gt]
    exact h i hi pair
  · simp only [side,P.inv i,ite_eq_left gt,ite_eq_right gt.not_gt]
    exact flip_plan P A F i (h _ (closed i hi) (by rw [P.inv]; exact pair.symm))

end
end MultiTotal.Slots
