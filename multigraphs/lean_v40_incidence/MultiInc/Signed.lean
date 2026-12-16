import MultiInc.SignedFlip
import MultiSide.Estimates
import MultiDivision.Labels

/-!
# Signed bounds before the exchanges in Theorem 5.6

On the merged painting the early discrepancies are those of the active
matchings and the late discrepancies are those of the expanded painting.
The reserve zones choose an orientation for each pair. The conclusion
applies with either side first.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r j k p : ℕ} {Q : G.PadGraphs P N d}
    {γ η t θ ε κ δ b scale ν : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)}
    [DecidableRel G.underlying.Adj] {small : I → Prop}
    {O : Finset V} {W : Finset (Finset V)} {f : ↥O → Fin r ⊕ Fin p}
    {M : (G.spanning (translate G P Q (uncolored Z))).Painting (Fin p)}
    {A' : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}

variable (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (sc : Attach.Scale p d (θ/100000) γ η)
    (thin : ∀ a, (induced (G.padHost P Q) (active G P N d)).Matching (Z a))
    (sep : Pairwise fun a b => Disjoint (Z a) (Z b))
    (pal : r+p = d+2) (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d) (cost : κ + 4*δ ≤ γ/10000)
    (joined : Bits.Joined G (G.keptEdges P) (translate G P Q (uncolored Z))
      (fun a => translate G P Q (Z a)) G.underlying d scale ν O W
      (paint ∘ original G P N d) M A' f)
    (h : Side.Estimates P (Pick G P small d θ) M (θ/100000) b)

include c rem sc thin sep pal tail cost joined h

set_option maxHeartbeats 2600000 in
private theorem pretrade_oriented {i : I} (pair : P.opposite i ≠ i) (a : K)
    (left : (A a).map (put (X)) = (P.part i).map Function.Embedding.inl)
    (right : (B a).map (put (X)) = (P.part (P.opposite i)).map Function.Embedding.inl) :
    Trade.bounds (A'.offset (P.part i) (P.part (P.opposite i)) (difference P i)) d
      (Walk.width (P.part i) (P.part (P.opposite i))) (10^8) ∧
    (Pick G P small d θ i → θ/100000*p/2 ≤
      Trade.mass (A'.offset (P.part i) (P.part (P.opposite i)) (difference P i))) := by
  have size : Walk.width (P.part i) (P.part (P.opposite i)) = Walk.width (A a) (B a) := by
    have ea := congrArg Finset.card left
    have eb := congrArg Finset.card right
    simp only [card_map] at ea eb
    rw [Walk.width,Walk.width,ea,eb]
  have mp : 0 < Walk.width (A a) (B a) := by
    rw [← size]
    exact lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr (c.setting.nonempty i pair)))
      (le_max_left _ _)
  have hit (T : Finset V) (l : Fin r) :
      A'.coverage T (.inl l) = hits G T (translate G P Q (Z l)) :=
    A'.coverage_matching _ (.inl l) (translate_matching G P Q (thin l))
      (fun x => joined.original x l) T
  have early : Trade.early (A'.offset (P.part i) (P.part (P.opposite i)) (difference P i)) =
      fun l => discrepancy (H₀) (Z l) (A a) (B a) := by
    funext l
    rw [Trade.early,Painting.offset,hit,hit,
      discrepancy_original G P Q c.setting.pads (Z l) (thin l) pair left right]
    simp only [difference,Int.cast_sub,Int.cast_natCast]
  have late : Trade.finalPart (A'.offset (P.part i) (P.part (P.opposite i)) (difference P i)) =
      M.offset (P.part i) (P.part (P.opposite i)) (difference P i) := by
    funext l
    have eq (T : Finset V) : A'.coverage T (.inr l) = M.coverage T l :=
      M.coverage_of_hit A' Function.Embedding.inr joined.fresh T l
    rw [Trade.finalPart,Painting.offset,Painting.offset,eq,eq]
  rw [Trade.bounds,Trade.mass,early,late,size]
  have ps : p+r = d+2 := (Nat.add_comm _ _).trans pal
  have ps' : p+Fintype.card (Fin r) = d+2 := by rw [Fintype.card_fin,ps]
  by_cases picked : Pick G P small d θ i
  · obtain ⟨z,τ,data⟩ := (h.selected i picked).2 pair
    obtain ⟨up,low⟩ := Bits.replaced_bip data sc ps' cost mp (by positivity) (rem.balance a)
    exact ⟨up,fun _ => low⟩
  · have bound := signed_original_bound G P Q c.setting.reg c.setting.geom c.setting.scale.dp
      c.setting.pads thin sep ps rem pair a left right tail
    exact ⟨h.bip i picked (Attach.spanning_sum G _ _) (Attach.spanning_sum G _ _)
      sc ps' cost mp (by positivity) (rem.balance a) bound,fun hp => (picked hp).elim⟩

set_option maxHeartbeats 1800000 in
theorem pretrade (geo : G.SmallBounds P small d θ η) {i : I} (pair : P.opposite i ≠ i) :
    Trade.bounds (A'.offset (P.part i) (P.part (P.opposite i)) (difference P i)) d
      (Walk.width (P.part i) (P.part (P.opposite i))) (10^8) ∧
    (Pick G P small d θ i → θ/100000*p/2 ≤
      Trade.mass (A'.offset (P.part i) (P.part (P.opposite i)) (difference P i))) := by
  obtain ⟨a,v,orient,hv,left,right⟩ := oriented_side c.setting pair
  have result := pretrade_oriented c rem sc thin sep pal tail cost joined h hv a left right
  rcases orient with rfl | rfl
  · exact result
  · rw [opposite_bounds,opposite_mass] at result
    exact ⟨result.1,fun hp => result.2 (hp.opposite geo)⟩

end
end MultiTotal.Stage
