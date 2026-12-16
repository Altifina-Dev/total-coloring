import MultiSide.Bridge
import MultiSide.Tests

/-! Balance all unreplaced parts and paired groups with the same
painting used for the exterior vertex choices. -/

namespace MultiTotal.Walk.Painted

open Finset TotalColoring.Host Graph Bits Attach TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U Y Y' : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d n k : ℕ} {u σ θ δ ν : ℝ} {Z J : Type} [Fintype Z]
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {part : J → Finset V} {K : Trial V C m → Prop} {paint : V → Option C}
    {W D : Type} [Fintype W] [Fintype D] {N : Graph Z D}
    {groups left right : W → Finset Z} {p : ℕ} {t bound : ℝ}
    {paired : W → Prop} {s : W → ℤ} {B' T : W → Type}
    [∀ i, Fintype (B' i)] [∀ i, Fintype (T i)]
    {loc : Z → Option (Σ i, B' i)} {sep : Separate N loc}
    {K' : ∀ i, Graph (B' i) (T i)} {J' : Type} [Fintype J']

set_option maxHeartbeats 3200000 in
theorem divide_sides
    (done : Painted G R F U Y Y' S A B u H O L j part d θ δ ((σ^2)^2) ν K paint)
    (hd : 0 < d) (hc : First.Contacts H d σ O L)
    (size : ∀ T ∈ L, T.card ≤ 2*d)
    (scale : TotalColoring.Kempe.Scale p d k n (σ^2) ν θ)
    (h : Side.Placement N groups left right paired s p t bound loc K')
    (M : (assemble N loc sep K').Painting (Fin p))
    (P : Parts J' Z) (nonempty : ∀ i, (P.part i).Nonempty)
    (kept : J' → Prop) (compat : ∀ i, kept i → kept (P.opposite i))
    (ext : ∀ x ∈ O, P.exterior x)
    (out : ∀ x ∈ O, ∀ i, x ∉ groups i)
    (two : ∀ x ∈ O, paint (j x) = none → N.deg x + 2 = p) :
    ∃ (F' : PairedParts (Z ⊕ Σ i, B' i))
      (A' : (assemble N loc sep K').Painting (Fin p)) (f : ↥O → C ⊕ Fin p),
      (∀ i, kept i → (P.part i).map Function.Embedding.inl ∈ F'.parts ∧
        F'.mate ((P.part i).map Function.Embedding.inl) =
          (P.part (P.opposite i)).map Function.Embedding.inl) ∧
      F'.Balanced A' ∧
      Extended H d θ ν O L (paint ∘ j) (Function.Embedding.refl Z) (expand A') f ∧
      Side.Checks (expand A') groups left right paired s p t bound := by
  obtain ⟨tests,sub,good⟩ := h.tests sep (Fintype.card_fin p)
  obtain ⟨F',use,original,offParts⟩ := Side.tests P nonempty kept compat B' tests sub
  have outside : ∀ x ∈ O, ∀ R ∈ F'.blocks, Sum.inl x ∉ R :=
    fun x hx => offParts x (ext x hx)
  have off (x) (hx : x ∈ O) : loc x = none :=
    (mem_stays loc).mp (by
      rw [h.stays]
      simp only [Odd.untouched,mem_filter,mem_univ,true_and]
      exact out x hx)
  have deg : ∀ x ∈ O, paint (j x) = none →
      (assemble N loc sep K').deg (.inl x) + 2 = Fintype.card (Fin p) := by
    intro x hx free
    simp only [degree_left,off x hx,ite_true,Fintype.card_fin]
    exact two _ hx free
  obtain ⟨A',f,_,bal,labels⟩ := done.exterior hd hc size
    (by rw [Fintype.card_fin]; exact scale : TotalColoring.Kempe.Scale
      (Fintype.card (Fin p)) d k n (σ^2) ν θ) M F' Function.Embedding.inl outside deg
  exact ⟨F',A',f,original,bal,expand_labels A' labels off,good F' use A' bal⟩

end
end MultiTotal.Walk.Painted
