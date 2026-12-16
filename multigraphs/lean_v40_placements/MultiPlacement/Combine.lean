import MultiPlacement.BalancedEarly
import MultiPlacement.Spread
import MultiPlacement.Parity

/-! A common painting on the original kept edges, including
the early colors, the exterior labels and both late estimates. -/

namespace MultiTotal.Placement

open Finset Graph Bits Attach TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {P : Parts I V} {p d r : ℕ} {t bound θ ν β θ₁ η σ z : ℝ} {O : Finset V}
    {L : Finset (Finset V)} {U : Fin r → Finset E} {D : Finset E}
    {paint : V → Option (Fin r)}

def Combined (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V)
    (small : I → Prop) (U : Fin r → Finset E) (D : Finset E) (O : Finset V)
    (L : Finset (Finset V)) (d p : ℕ) (z θ₁ t bound θ ν : ℝ) (paint : V → Option (Fin r)) : Prop :=
  ∃ (M : (G.spanning D).Painting (Fin p))
    (A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p))
    (f : ↥O → Fin r ⊕ Fin p),
    Joined G (G.keptEdges P) D U G.underlying d θ ν O L paint M A f ∧
    (∀ a, P.opposite a = a → small a → Contacts.Visible G P z d a →
      t*p/2 ≤ ((Ordinary.columns (P.part a).card (A.coverage (P.part a))).card:ℝ)) ∧
    Side.Estimates P (Contacts.Pick G P z small d θ₁) M t bound ∧
    Spread P (Contacts.Pick G P z small d θ₁) M

variable {J : Type} [Fintype I] [Fintype J] [DecidableEq E] {k n : ℕ}
    {small : I → Prop}

set_option maxHeartbeats 1500000 in
theorem Early.combine (done : Early G P U D O L d p θ (β^2) ν paint)
    (i : J → I)
    (h : Colored (G.spanning D) (fun l => P.part (i l) ∪ P.part (P.opposite (i l)))
      (P.part ∘ i) (P.part ∘ P.opposite ∘ i) (fun l => P.opposite (i l) ≠ i l)
      (fun l => ((P.part (i l)).card:ℤ) - (P.part (P.opposite (i l))).card) p t bound)
    (hd : 0 < d) (hc : First.Contacts G.underlying d σ O L) (size : ∀ T ∈ L, T.card ≤ 2*d)
    (scale : TotalColoring.Kempe.Scale p d k n β ν θ)
    (nonempty : ∀ a, (P.part a).Nonempty)
    (geo : G.SmallBounds P small d θ₁ η)
    (tp : 0 < θ₁) (picks : ∀ l, Contacts.Pick G P z small d θ₁ (i l))
    (all : ∀ a, Contacts.Pick G P z small d θ₁ a → ∃ l, P.part (i l) ∪ P.part (P.opposite (i l)) =
      P.part a ∪ P.part (P.opposite a))
    (out : ∀ x ∈ O, P.exterior x) (pp : 2 ≤ p) :
    Combined G P small U D O L d p z θ₁ t bound θ ν paint := by
  let pick := Contacts.Pick G P z small d θ₁
  have opp : ∀ a, pick a → pick (P.opposite a) := fun _ h => Contacts.Pick.opposite h geo
  obtain ⟨B,T,fin,inst,loc,sep,K,F,M,f,placed,old,bal,ext,est⟩ :=
    done.balance pick i h hd hc size scale nonempty opp picks all out pp
  obtain ⟨A,join⟩ := done.join out ext
  exact ⟨expand M,A,f,join,placed.visible all join.fresh geo tp hd,est,
    placed.spread P pick i opp picks M bal old⟩

end
end MultiTotal.Placement
