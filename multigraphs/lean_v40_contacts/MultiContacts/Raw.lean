import MultiContacts.Toward

/-! The comparison counts all parallel original names, before and after the split. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "A" => activeGraph C G Q
local notation "T" => vertices C G N d
local notation "R" => reserved C G Q
local notation "f" => G.activeOriginal P C.K C.opp Q

variable (x : V) (hx : P.exterior x)
    (O : Finset ↥(G.activePad P C.K C.opp Q)) (S : Finset V)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

include hx pads

set_option maxHeartbeats 1300000 in
theorem toward_all :
    ((((M).star (R univ) (v x)).filter fun e => (M).other (v x) e ∈ S.map v).card : ℝ) =
    G.edgeTo S x := by
  rw [toward_star C G Q x hx _ S pads,star_card G A T v,orig_val,
    G.edgeTo_star,Nat.cast_inj,← G.kept_exterior P hx]
  symm
  let send (e : E) (he : e ∈ (G.star (G.keptEdges P) x).filter (fun a => G.other x a ∈ S)) :
      ↥(G.activePad P C.K C.opp Q) :=
    f ⟨e,(G.mem_star.mp (mem_filter.mp he).1).1⟩
  refine Eq.trans ?_ (card_bij send ?_ ?_ ?_)
  · apply congrArg Finset.card
    ext e
    simp only [mem_filter]
  · intro e he
    have q : e ∈ G.keptEdges P := (G.mem_star.mp (mem_filter.mp he).1).1
    have inc := (G.mem_star.mp (mem_filter.mp he).1).2
    exact (A).mem_star.mpr ⟨(mem_keepSet _ _ _ _).mpr
      ⟨mem_filter.mpr ⟨mem_univ _,⟨e,q⟩,rfl,inc,(mem_filter.mp he).2⟩,
        base_sub C G Q (mem_map.mpr ⟨⟨e,q⟩,mem_univ _,rfl⟩)⟩,
      (G.activeOriginal_inc P C.K C.opp Q x ⟨e,q⟩).mpr inc⟩
  · intro e he e' he' eq
    exact congrArg Subtype.val ((f).injective eq)
  · intro e he
    obtain ⟨q,eq,inc,hit⟩ := (mem_filter.mp
      ((mem_keepSet _ _ _ _).mp ((A).mem_star.mp he).1).1).2
    exact ⟨q.val,mem_filter.mpr ⟨G.mem_star.mpr ⟨q.property,inc⟩,hit⟩,eq⟩

theorem toward_le :
    ((((M).star (R O) (v x)).filter fun e => (M).other (v x) e ∈ S.map v).card : ℝ) ≤
    G.edgeTo S x := by
  rw [← toward_all C G Q x hx S pads]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset_filter _
    (select_mono A T (subset_univ O)))))

end
end MultiTotal.Contacts
