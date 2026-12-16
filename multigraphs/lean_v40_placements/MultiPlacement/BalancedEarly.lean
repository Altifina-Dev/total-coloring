import MultiPlacement.Balanced
import MultiPlacement.Early

/-! Balancing directly after the early classes and their exterior
labels have been pulled back to the original graph. -/

namespace MultiTotal.Placement

open Finset Graph Bits Attach TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J] [DecidableEq E]
    {G : Graph V E} [DecidableRel G.underlying.Adj] {P : Parts I V}
    {p d r k n : ℕ} {t bound θ ν β σ : ℝ} {O : Finset V} {L : Finset (Finset V)}
    {U : Fin r → Finset E} {D : Finset E} {paint : V → Option (Fin r)}

set_option maxHeartbeats 1500000 in
theorem Early.balance (done : Early G P U D O L d p θ (β^2) ν paint)
    (picked : I → Prop) (i : J → I)
    (h : Colored (G.spanning D) (fun l => P.part (i l) ∪ P.part (P.opposite (i l)))
      (P.part ∘ i) (P.part ∘ P.opposite ∘ i) (fun l => P.opposite (i l) ≠ i l)
      (fun l => ((P.part (i l)).card:ℤ) - (P.part (P.opposite (i l))).card) p t bound)
    (hd : 0 < d) (hc : First.Contacts G.underlying d σ O L) (size : ∀ T ∈ L, T.card ≤ 2*d)
    (scale : TotalColoring.Kempe.Scale p d k n β ν θ)
    (nonempty : ∀ a, (P.part a).Nonempty)
    (opp : ∀ a, picked a → picked (P.opposite a)) (picks : ∀ l, picked (i l))
    (all : ∀ a, picked a → ∃ l, P.part (i l) ∪ P.part (P.opposite (i l)) =
      P.part a ∪ P.part (P.opposite a))
    (out : ∀ x ∈ O, P.exterior x) (pp : 2 ≤ p) :
    Balanced (G.spanning D) P picked i p t bound G.underlying d θ ν O L paint := by
  obtain ⟨B,T,fin,inst,loc,sep,K,placed,⟨M⟩⟩ := h
  let kept (a) := ¬picked a
  have compat (a) (ha : kept a) : kept (P.opposite a) :=
    fun hp => ha (P.inv a ▸ opp _ hp)
  obtain ⟨F,old,away,good⟩ := placed.common sep (Fintype.card_fin p) P nonempty kept compat
  have outside : ∀ x ∈ Bits.waiting O paint, ∀ R ∈ F.blocks, Sum.inl x ∉ R :=
    fun x hx => away x (out x (mem_filter.mp hx).1)
  have off (x) (hx : x ∈ O) : loc x = none := by
    apply (mem_stays loc).mp
    rw [placed.stays]
    simp only [Odd.untouched,mem_filter,mem_univ,true_and]
    intro l mem
    exact (mem_union.mp mem).elim (out x hx _) (out x hx _)
  have deg : ∀ x ∈ Bits.waiting O paint,
      (assemble (G.spanning D) loc sep K).deg (.inl x) + 2 = Fintype.card (Fin p) := by
    intro x hx
    obtain ⟨ho,free⟩ := mem_filter.mp hx
    simp only [degree_left,off x ho,ite_true,Fintype.card_fin]
    exact done.two pp out x ho free
  obtain ⟨A,f,_,bal,labels⟩ := Bits.exterior hd hc size paint done.proper done.light
    (done.waiting_degree true G.underlying rfl)
    (done.waiting_degree false (constraint G.underlying d θ O L) rfl)
    (by rw [Fintype.card_fin]; exact scale : TotalColoring.Kempe.Scale
      (Fintype.card (Fin p)) d k n β ν θ) M F Function.Embedding.inl outside deg
  exact ⟨B,T,fin,inst,loc,sep,K,F,A,f,placed,old,bal,expand_labels A labels off,
    placed.estimates P picked i nonempty opp picks all A bal old (good A bal)⟩

end
end MultiTotal.Placement
