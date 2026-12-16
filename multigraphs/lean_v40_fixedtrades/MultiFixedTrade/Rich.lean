import MultiPlacement.Early
import MultiTrade.Supply
import MultiContacts.Dominated

/-! The retained incidences counted on the auxiliary graph
give late edge names on the kept graph. -/

namespace MultiTotal.FixedTrade

open Placement
open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "H" => expanded C G Q
local notation "v" => orig C G N d

variable [DecidableEq V] [DecidableRel G.underlying.Adj] {r p : ℕ} {θ q ν : ℝ}
    {U : Fin r → Finset E} {Z : Finset V} {L : Finset (Finset V)}
    {paint : V → Option (Fin r)} {f : ↥Z → Fin r ⊕ Fin p}

set_option maxHeartbeats 550000 in
theorem rich (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (Y : Finset (H).EdgeType) (sub : Y ⊆ reserved C G Q univ)
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    {M : (G.spanning (names C G Q Y)).Painting (Fin p)}
    (join : Bits.Joined G (G.keptEdges P) (names C G Q Y) U G.underlying d q ν Z L paint M A f)
    (x : V) (hx : P.exterior x) (S : Finset V)
    (many : 5000*θ*p ≤ (((H).star Y (v x)).filter fun e =>
      (H).other (v x) e ∈ S.map v).card) :
    Trade.rich A S x p θ := by
  let T := ((H).star Y (v x)).filter fun e => (H).other (v x) e ∈ S.map v
  let F := (univ : Finset ↥(G.keptEdges P)).filter fun e => edge C G Q e ∈ T
  have off : v x ∉ Regions.ordinary C G N d := by
    intro h
    obtain ⟨i,_,hi⟩ := (Regions.orig_ordinary C G x).mp h
    exact hx i hi
  have incl : T ⊆ F.map (edge C G Q) := by
    intro e he
    obtain ⟨a,rfl⟩ := (original C G Q _).mp
      (Contacts.off_base C G Q pads x off Y sub (mem_filter.mp he).1)
    exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have count := card_le_card incl
  rw [card_map] at count
  refine ⟨F,many.trans (Nat.cast_le.mpr count),?_⟩
  intro e he
  obtain ⟨star,hit⟩ := mem_filter.mp (mem_filter.mp he).2
  obtain ⟨mem,inc⟩ := (H).mem_star.mp star
  have used := (at_name C G Q Y e).mpr mem
  let l := M.color ⟨e.val,used⟩
  have eq := (join.late e l).mpr ⟨used,rfl⟩
  have other : (H).other (v x) (edge C G Q e) = v (G.other x e.val) :=
    Contacts.other_lifted C G Q x e
  rw [other,mem_map'] at hit
  refine ⟨(edge_inc C G Q x e).mp inc,mem_map.mpr ⟨l,mem_univ _,eq.symm⟩,
    G.other x e.val,hit,?_⟩
  change G.Inc (G.other x e.val) e.val
  unfold Graph.other
  split
  · exact .inr rfl
  · exact .inl rfl

end
end MultiTotal.FixedTrade
