import MultiLate.Translate
import MultiReserve.Side
import MultiTransfer.Discrepancy
import MultiLate.ContactChange

/-! At a paired part every incidence at an original vertex in the
active graph has a physical name. In particular the discrepancy of
a matching can be computed in the original multigraph. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "D₀" => narrow (H) (X) (univ.filter fun e => Sum.isLeft e)
local notation "f" => original G P N d

theorem translate_sum {C : Type} [Fintype C] (Y : C → Finset (H₀).EdgeType)
    (sep : Pairwise fun i j => Disjoint (Y i) (Y j)) (i : I) :
    hits G (P.part i) (translate G P Q (uncolored Y)) +
      (∑ j, hits G (P.part i) (translate G P Q (Y j))) = hits G (P.part i) (G.keptEdges P) := by
  refine Eq.trans ?_ (congrArg (hits G (P.part i)) (translate_univ G P Q))
  simp only [translate_hits,univ_inter]
  unfold hits
  rw [sum_comm (s := univ), ← sum_add_distrib]
  exact sum_congr rfl fun v _ => star_uncolored_sum (H₀) sep (D₀) v

variable (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))

include pads

theorem translate_paired (D : Finset (H₀).EdgeType) {i : I} (hi : P.opposite i ≠ i)
    {x : V} (hx : x ∈ P.part i) :
    (G.star (translate G P Q D) x).card = ((H₀).star D ((f) x)).card := by
  rw [translate_star]
  apply congrArg Finset.card
  ext e
  simp only [Graph.mem_star,mem_inter]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  have inc : (H).Inc (.inl x) e.val := (induced_inc _ _ _ _).mp h.2
  have real := (paired_active G P Q pads hi hx inc).mp e.property
  apply (mem_narrow _ _).mpr
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  generalize e.val = a at real ⊢
  rcases a with t | t
  · rfl
  · exact real.elim

theorem paired_hits_original (D : Finset (H₀).EdgeType) (thin : (H₀).Matching D)
    {i : I} (hi : P.opposite i ≠ i) :
    Walk.hits (H₀) D ((P.part i).map (f)) = (hits G (P.part i) (translate G P Q D) : ℝ) := by
  unfold Walk.hits hits
  rw [filter_map,card_map]
  apply congrArg (Nat.cast : ℕ → ℝ)
  rw [card_filter]
  refine sum_congr rfl fun x hx => ?_
  simp only [Function.comp_apply,translate_paired G P Q pads D hi hx,← card_pos]
  have bd := thin ((f) x)
  split <;> omega

theorem discrepancy_original (D : Finset (H₀).EdgeType) (thin : (H₀).Matching D)
    {i : I} (hi : P.opposite i ≠ i) {A B : Finset (↥(X))}
    (ha : A.map (put (X)) = (P.part i).map Function.Embedding.inl)
    (hb : B.map (put (X)) = (P.part (P.opposite i)).map Function.Embedding.inl) :
    discrepancy (H₀) D A B =
      (hits G (P.part i) (translate G P Q D) : ℝ) -
        hits G (P.part (P.opposite i)) (translate G P Q D) -
          ((P.part i).card - ((P.part (P.opposite i)).card : ℝ)) := by
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm hi
  have eqA : A = (P.part i).map (f) :=
    map_injective (put (X)) (ha.trans (map_original_part G P N d i).symm)
  have eqB : B = (P.part (P.opposite i)).map (f) :=
    map_injective (put (X)) (hb.trans (map_original_part G P N d _).symm)
  unfold Walk.discrepancy
  rw [eqA,eqB,card_map,card_map,paired_hits_original G P Q pads D thin hi,
    paired_hits_original G P Q pads D thin other]

end
end MultiTotal.Stage
