import MultiPlacement.Checks
import MultiEarly.Estimates

/-! Use the exterior labels from the two early switches to balance
the common family. After expansion the same painting supplies the
labels, the original pairing and the replacement estimates. -/

namespace MultiTotal.Shortcut.Early

open Finset Graph Bits Attach TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I C J Z : Type} [Fintype C] [DecidableEq C]
    [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U Y Y' : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {d n k : ℕ} {η g κ σ β θ δ ν : ℝ} [Fintype Z]
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {layout : Layout V E I J} {paint : V → Option C}
    {W D : Type} [Fintype W] [Fintype D]

set_option maxHeartbeats 1500000 in
theorem exterior {P : Type} [Fintype P] [DecidableEq P] {N : Graph W D}
    (done : Early G R U A B layout S H O L j d η g κ δ θ (β^2) ν Y Y' paint)
    (hd : 0 < d) (hc : First.Contacts H d σ O L)
    (size : ∀ T ∈ L, T.card ≤ 2*d)
    (scale : TotalColoring.Kempe.Scale (Fintype.card P) d k n β ν θ)
    (M : N.Painting P) (parts : PairedParts W) (e : Z ↪ W)
    (out : ∀ x ∈ O, ∀ T ∈ parts.blocks, e x ∉ T)
    (two : ∀ x ∈ O, paint (j x) = none → N.deg (e x) + 2 = Fintype.card P) :
    ∃ (M' : N.Painting P) (f : ↥O → C ⊕ P), parts.Ready M' ∧ parts.Balanced M' ∧
      Extended H d θ ν O L (paint ∘ j) e M' f := by
  have wait (i : Bool) (D₀ : SimpleGraph Z) [DecidableRel D₀.Adj]
      (eq : (if i then H else constraint H d θ O L) = D₀) (x : Z) :
      degreeTo D₀ (Bits.waiting O (paint ∘ j)) x ≤
        β^2*d := by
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

variable {N : Graph Z D} {groups left right : W → Finset Z} {p : ℕ} {t bound : ℝ}
    {paired : W → Prop} {s : W → ℤ} {B' T : W → Type}
    [∀ i, Fintype (B' i)] [∀ i, Fintype (T i)]
    {loc : Z → Option (Σ i, B' i)} {sep : Separate N loc}
    {K' : ∀ i, Graph (B' i) (T i)} {J' : Type} [Fintype J']

set_option maxHeartbeats 3200000 in
theorem divide_sides
    (done : Early G R U A B layout S H O L j d η g κ δ θ (β^2) ν Y Y' paint)
    (hd : 0 < d) (hc : First.Contacts H d σ O L)
    (size : ∀ T ∈ L, T.card ≤ 2*d)
    (scale : TotalColoring.Kempe.Scale p d k n β ν θ)
    (h : Placement.Placed N groups left right paired s p t bound loc K')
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
  obtain ⟨F',original,offParts,good⟩ := h.common sep (Fintype.card_fin p) P nonempty kept compat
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
      (Fintype.card (Fin p)) d k n β ν θ) M F' Function.Embedding.inl outside deg
  exact ⟨F',A',f,original,bal,expand_labels A' labels off,good A' bal⟩

end
end MultiTotal.Shortcut.Early
