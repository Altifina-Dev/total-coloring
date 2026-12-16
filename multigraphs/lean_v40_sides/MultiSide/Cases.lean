import MultiSurvive.Tests
import MultiSide.Pair

/-! A selected bipartite core can use the side orientation of
its own zone. The integer size difference in this orientation
is used both in the edge count and in the prescription for
representatives. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r j k p h m : ℕ} {Q : G.PadGraphs P N d}
    {β γ η t θ ε κ δ u L : ℝ} {F : Finset E} {R R' F₀ : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "M" => narrow (H) (X) R

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {e : ↥(active G P N d) → Option K} {T : Fin r → Finset (G.padHost P Q).EdgeType}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)}

variable {small : I → Prop} {J : Type}

local notation "f" => original G P N d

variable (W : J → Finset (↥(active G P N d))) {l : J}
    (geo : G.SmallBounds P small d θ η) (sc : Attach.Scale p d (θ/100000) γ η)
    (tiny : 400*θ < γ)
    (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (thin : ∀ a, (induced (G.padHost P Q) (active G P N d)).Matching (Z a))
    (sep : Pairwise fun a b => Disjoint (Z a) (Z b))
    (psum : p+r = d+2)
    (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d) (cost : κ + 4*δ ≤ γ/10000)

local notation "D" => discard G P Q W (uncolored Z)

variable [DecidableRel G.underlying.Adj]

include geo sc tiny c rem thin sep psum tail cost

set_option maxHeartbeats 3200000 in
theorem choose_sides {i : I} (hi : Pick G P small d θ i)
    (eq : W l = (P.part i ∪ P.part (P.opposite i)).map (f))
    (cut : P.opposite i ≠ i → (p:ℝ)/50 ≤ ((H₀).boundary (W l) ∩ (D)).card) :
    ∃ b, Pick G P small d θ b ∧ W l = (P.part b ∪ P.part (P.opposite b)).map (f) ∧
      Side.LocalPlan ((H₀).spanning (D)) (W l)
        ((P.part b).map (f)) ((P.part (P.opposite b)).map (f))
        (P.opposite b ≠ b) ((P.part b).card - ((P.part (P.opposite b)).card:ℤ))
        p (θ/100000) (Side.limit d γ η) := by
  by_cases fix : P.opposite i = i
  · refine ⟨i,hi,eq,?_⟩
    rw [fix,union_idempotent] at eq
    have sub : (P.part i).map (f) ⊆ W l := eq.symm.subset
    obtain ⟨mass,cap⟩ := part_limit W (uncolored Z) geo sc tiny hi.1 sub
    apply Side.plain_plan sc (not_not.mpr fix)
    · apply card_eq_zero.mp
      rw [Graph.spanning_inside,eq]
      have empty := ordinary_clear G P Q W (uncolored Z) fix sub
      refine Eq.trans ?_ (congrArg Finset.card empty)
      apply congrArg Finset.card
      ext e
      simp only [mem_inter]
    · rw [Attach.spanning_sum,eq]
      linarith only [mass,mul_nonneg sc.en (sq_nonneg (d:ℝ))]
    · intro v hv
      rw [Graph.spanning_deg]
      exact cap v (eq ▸ hv)
  have pair := fix
  have enough := cut pair
  obtain ⟨a,b,orient,hb,left,right⟩ := oriented_side c.setting pair
  have pick : Pick G P small d θ b := orient.elim (fun h => h.symm ▸ hi)
    (fun h => h.symm ▸ hi.opposite geo)
  have sm := pick.1
  have so := geo.paired b sm
  have both : W l = (P.part b).map (f) ∪ (P.part (P.opposite b)).map (f) := by
    rw [eq,← map_union]
    rcases orient with rfl|rfl
    · rfl
    · rw [P.inv,union_comm]
  have subA : (P.part b).map (f) ⊆ W l := by rw [both]; exact subset_union_left
  have subB : (P.part (P.opposite b)).map (f) ⊆ W l := by rw [both]; exact subset_union_right
  obtain ⟨massA,capA⟩ := part_limit W (uncolored Z) geo sc tiny sm subA
  obtain ⟨massB,capB⟩ := part_limit W (uncolored Z) geo sc tiny so subB
  let s := ((P.part b).card:ℤ) - (P.part (P.opposite b)).card
  have dp := c.setting.scale.dp
  refine ⟨b,pick,by rw [map_union]; exact both,?_⟩
  refine Side.paired_plan sc hb both ?_ ?_ ?_ ?_ ?_ ?_
  · refine disjoint_left.mpr fun v ha ho => ?_
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    rw [mem_map'] at ho
    exact hb (P.unique ho hx)
  · rw [Attach.spanning_sum,Attach.spanning_sum,Nat.cast_add]
    linarith only [massA,massB]
  · change (s.natAbs:ℝ) ≤ _
    have eqs : (s.natAbs:ℝ) = |(s:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [eqs]
    simp only [s,Int.cast_sub,Int.cast_natCast]
    exact paired_small G P c.setting.reg c.setting.geom dp hb
  · intro v hv
    rw [Graph.spanning_deg]
    rw [both,mem_union] at hv
    exact hv.elim (capA v) (capB v)
  · rw [Attach.restrict_boundary]
    refine enough.trans_eq (congrArg (fun T : Finset (H₀).EdgeType => (T.card:ℝ)) ?_)
    ext e
    simp only [mem_inter]
  · rw [Attach.spanning_sum,Attach.spanning_sum,selected_total G P Q W (uncolored Z) subA,selected_total G P Q W (uncolored Z) subB]
    have bound := signed_original_bound G P Q c.setting.reg c.setting.geom dp c.setting.pads
      thin sep psum rem hb a left right tail
    refine Group.signed_small bound sc.gp sc.gl sc.tiny cost sc.pal ?_ ?_
    · exact le_max_of_le_left (Nat.cast_nonneg _)
    · have hA := congrArg Finset.card left
      have hB := congrArg Finset.card right
      simp only [card_map] at hA hB
      unfold Walk.width
      rw [hA,hB]
      exact max_le (Nat.cast_le.mpr (geo.order b sm)) (Nat.cast_le.mpr (geo.order _ so))

end
end MultiTotal.Stage
