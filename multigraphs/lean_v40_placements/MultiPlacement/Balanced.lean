import MultiPlacement.ChecksBalance
import MultiSide.Estimates

/-! A common late painting for the exterior and all selected and
unselected parts. The assembly and the placement are retained so
that parity can be checked on the same edge colors. -/

namespace MultiTotal.Placement

open Finset Graph Bits Attach TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J C : Type} [Fintype V] [Fintype E] [Fintype J] [DecidableEq C]
    {G : Graph V E} {p d : ℕ} {t bound θ ν : ℝ} {O : Finset V} {L : Finset (Finset V)}
    {H : SimpleGraph V} [DecidableRel H.Adj]

def Balanced (G : Graph V E) (P : Parts I V) (picked : I → Prop) (i : J → I)
    (p : ℕ) (t bound : ℝ) (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (θ ν : ℝ)
    (O : Finset V) (L : Finset (Finset V)) (paint : V → Option C) : Prop :=
  ∃ (B T : J → Type) (_ : ∀ l, Fintype (B l)) (_ : ∀ l, Fintype (T l))
    (loc : V → Option (Σ l, B l)) (sep : Separate G loc) (K : ∀ l, Graph (B l) (T l))
    (D : PairedParts (V ⊕ Σ l, B l)) (A : (assemble G loc sep K).Painting (Fin p))
    (f : ↥O → C ⊕ Fin p),
    Placed G (fun l => P.part (i l) ∪ P.part (P.opposite (i l)))
      (P.part ∘ i) (P.part ∘ P.opposite ∘ i) (fun l => P.opposite (i l) ≠ i l)
      (fun l => ((P.part (i l)).card:ℤ) - (P.part (P.opposite (i l))).card)
      p t bound loc K ∧
    (∀ a, ¬picked a → (P.part a).map Function.Embedding.inl ∈ D.parts ∧
      D.mate ((P.part a).map Function.Embedding.inl) =
        (P.part (P.opposite a)).map Function.Embedding.inl) ∧
    D.Balanced A ∧
    Extended H d θ ν O L paint (Function.Embedding.refl V) (expand A) f ∧
    Side.Estimates P picked (expand A) t bound

variable (P : Parts I V) (picked : I → Prop) (i : J → I)

local notation "groups" => (fun l => P.part (i l) ∪ P.part (P.opposite (i l)))
local notation "paired" => (fun l => P.opposite (i l) ≠ i l)
local notation "diff" =>
  (fun l => (Finset.card (P.part (i l)):ℤ) - Finset.card (P.part (P.opposite (i l))))

theorem Placed.estimates {B T : J → Type} [∀ l, Fintype (B l)] [∀ l, Fintype (T l)]
    {loc : V → Option (Σ l, B l)} {sep : Separate G loc} {K : ∀ l, Graph (B l) (T l)}
    {D : PairedParts (V ⊕ Σ l, B l)}
    (h : Placed G groups (P.part ∘ i) (P.part ∘ P.opposite ∘ i) paired diff p t bound loc K)
    (nonempty : ∀ a, (P.part a).Nonempty)
    (opp : ∀ a, picked a → picked (P.opposite a)) (picks : ∀ l, picked (i l))
    (all : ∀ a, picked a → ∃ l, groups l = P.part a ∪ P.part (P.opposite a))
    (A : (assemble G loc sep K).Painting (Fin p)) (bal : D.Balanced A)
    (old : ∀ a, ¬picked a → (P.part a).map Function.Embedding.inl ∈ D.parts ∧
      D.mate ((P.part a).map Function.Embedding.inl) =
        (P.part (P.opposite a)).map Function.Embedding.inl)
    (checks : Side.Checks (expand A) groups (P.part ∘ i) (P.part ∘ P.opposite ∘ i)
      paired diff p t bound) :
    Side.Estimates P picked (expand A) t bound := by
  refine Side.estimates P nonempty picked opp i all A bal ?_ old checks
  intro a ha x hx
  apply (mem_stays loc).mp
  rw [h.stays]
  simp only [Odd.untouched,mem_filter,mem_univ,true_and]
  intro l hl
  rcases mem_union.mp hl with first | second
  · exact ha ((P.unique first hx) ▸ picks l)
  · exact ha ((P.unique second hx) ▸ opp _ (picks l))

variable [Fintype I] [Fintype C] {Z F W Q : Type} [DecidableEq F] {N : Graph Z F}
    {R : Finset F} {U Y Y' : C → Finset F} {A B : W → Finset Z} {S : Finset Z}
    {layout : Shortcut.Layout Z F W Q} {paint : Z → Option C} {j : V ↪ Z}
    {k n : ℕ} {η g κ δ β σ : ℝ}

set_option maxHeartbeats 1500000 in
theorem Colored.balance
    (h : Colored G groups (P.part ∘ i) (P.part ∘ P.opposite ∘ i) paired diff p t bound)
    (done : Shortcut.Early N R U A B layout S H O L j d η g κ δ θ (β^2) ν Y Y' paint)
    (hd : 0 < d) (hc : First.Contacts H d σ O L) (size : ∀ T ∈ L, T.card ≤ 2*d)
    (scale : TotalColoring.Kempe.Scale p d k n β ν θ)
    (nonempty : ∀ a, (P.part a).Nonempty)
    (opp : ∀ a, picked a → picked (P.opposite a)) (picks : ∀ l, picked (i l))
    (all : ∀ a, picked a → ∃ l, groups l = P.part a ∪ P.part (P.opposite a))
    (out : ∀ x ∈ O, P.exterior x)
    (two : ∀ x ∈ O, paint (j x) = none → G.deg x + 2 = p) :
    Balanced G P picked i p t bound H d θ ν O L (paint ∘ j) := by
  obtain ⟨B',T,fin,inst,loc,sep,K,placed,⟨M⟩⟩ := h
  let kept (a) := ¬picked a
  have compat (a) (ha : kept a) : kept (P.opposite a) :=
    fun hp => ha (P.inv a ▸ opp _ hp)
  have exterior (x) (hx : x ∈ O) (l : J) : x ∉ groups l :=
    fun mem => (mem_union.mp mem).elim (out x hx _) (out x hx _)
  obtain ⟨D,M',f,old,bal,ext,checks⟩ :=
    done.divide_sides hd hc size scale placed M P nonempty kept compat out exterior two
  exact ⟨B',T,fin,inst,loc,sep,K,D,M',f,placed,old,bal,ext,
    placed.estimates P picked i nonempty opp picks all M' bal old checks⟩

end
end MultiTotal.Placement
