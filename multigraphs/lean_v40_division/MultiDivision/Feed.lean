import MultiDivision.Exterior
import MultiRecolor.Result

/-! Feed the two waiting-neighborhood estimates and the early
labels from Theorem 5.5 into the division of the late colors. -/

namespace MultiTotal.Walk.Painted

open Finset Graph Bits TotalColoring.Extraction TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U Y Y' : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d n k : ℕ} {u σ θ δ ν : ℝ} {Z J : Type} [Fintype Z]
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {part : J → Finset V} {K : Trial V C m → Prop} {paint : V → Option C}
    {W D P : Type} [Fintype W] [Fintype D] [Fintype P] [DecidableEq P]
    {N : Graph W D}

set_option maxHeartbeats 1500000 in
theorem exterior
    (done : Painted G R F U Y Y' S A B u H O L j part d θ δ ((σ^2)^2) ν K paint)
    (hd : 0 < d) (hc : First.Contacts H d σ O L)
    (size : ∀ T ∈ L, T.card ≤ 2*d)
    (scale : TotalColoring.Kempe.Scale (Fintype.card P) d k n (σ^2) ν θ)
    (M : N.Painting P) (parts : PairedParts W) (e : Z ↪ W)
    (out : ∀ x ∈ O, ∀ T ∈ parts.blocks, e x ∉ T)
    (two : ∀ x ∈ O, paint (j x) = none → N.deg (e x) + 2 = Fintype.card P) :
    ∃ (M' : N.Painting P) (f : ↥O → C ⊕ P), parts.Ready M' ∧ parts.Balanced M' ∧
      Extended H d θ ν O L (paint ∘ j) e M' f := by
  have wait (i : Bool) (D₀ : SimpleGraph Z) [DecidableRel D₀.Adj]
      (eq : (if i then H else constraint H d θ O L) = D₀) (x : Z) :
      degreeTo D₀ (Bits.waiting O (paint ∘ j)) x ≤
        (σ^2)^2*d := by
    refine le_trans (le_of_eq ?_) (done.waiting x i)
    unfold degreeTo Bits.waiting
    refine congrArg (fun T : Finset Z => (T.card : ℝ)) ?_
    ext y
    simp only [mem_filter, Function.comp_apply, eq]
    tauto
  exact Bits.exterior hd hc size (paint ∘ j) done.proper done.light (wait true H rfl)
    (wait false (constraint H d θ O L) rfl)
    scale M parts e (fun x hx => out x (mem_filter.mp hx).1)
    (fun x hx => two x (mem_filter.mp hx).1 (mem_filter.mp hx).2)

end
end MultiTotal.Walk.Painted
