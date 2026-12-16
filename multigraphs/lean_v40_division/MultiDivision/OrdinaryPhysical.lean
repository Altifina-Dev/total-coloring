import MultiDivision.OrdinaryQuota
import MultiSurvive.Tests

/-! The quota and exposure estimates hold for the physical late graph
before assigning any of the representatives. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

private theorem cut_le_hits {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (D : Finset E) (S : Finset V) :
    (G.boundary S ∩ D).card ≤ Group.incidences G D S := by
  rw [← Attach.restrict_boundary,← Attach.spanning_sum]
  change ((G.spanning D).boundary S).card ≤ ∑ x ∈ S, (G.spanning D).deg x
  rw [(G.spanning D).sum_inside]
  exact Nat.le_add_left _ _

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {P : Parts I V} {d N r j k p : ℕ} {Q : G.PadGraphs P N d}
    {β η t θ ε κ δ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

omit [Fintype V] [Fintype I] in
theorem no_ordinary_inside {L : Finset E} (kept : L ⊆ G.keptEdges P)
    {i : I} (fixed : P.opposite i = i) : (G.spanning L).inside (P.part i) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
  have miss := (mem_filter.mp (kept e.property)).2 i
  rw [G.retained_ordinary P i fixed] at miss
  exact miss (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)}
    [DecidableRel G.underlying.Adj] {small : I → Prop}

local notation "Y" => translate G P Q (uncolored Z)

theorem ordinary_exposed (geo : G.SmallBounds P small d θ η)
    (track : Tracks G P Q small j θ R) (budget : Budget p d N k θ (4*share j) η β)
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (large : 6 ≤ (d:ℝ)^((7:ℝ)/8)) {i : I} (hi : small i)
    (fixed : P.opposite i = i) (vis : Visible G P d i) :
    (p:ℝ)/50 ≤ (((G.spanning (Y)).boundary (P.part i)).card:ℝ) := by
  let W := fun _ : Unit => (P.part i).map (f)
  have cut := visible_cut W geo track budget rem large hi vis (l := ())
    (by rw [fixed,union_idempotent])
  have mass := (cut_le_hits (H₀) (discard G P Q W (uncolored Z)) (W ())).trans_eq
    (selected_total G P Q W (uncolored Z) (l := ()) (U := P.part i) (Subset.refl _))
  have clear := no_ordinary_inside (translate_sub G P Q (uncolored Z)) fixed
  have eq := (Attach.spanning_sum G (Y) (P.part i)).symm.trans
    (Attach.ordinary_cut (G.spanning (Y)) clear)
  refine le_trans (show (p:ℝ)/50 ≤ p/25 by linarith only [Nat.cast_nonneg (α := ℝ) p])
    (cut.trans (Nat.cast_le.mpr (mass.trans_eq eq)))

variable [Fintype K]

theorem ordinary_premises (c : Common G P Q A B S R R' F θ η (4*share j) t ε j k r)
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (geo : G.SmallBounds P small d θ η) (track : Tracks G P Q small j θ R)
    (budget : Budget p d N k θ (4*share j) η β) (large : 6 ≤ (d:ℝ)^((7:ℝ)/8))
    (pal : r+p = d+2) (tiny : 6*η ≤ θ/100000*(4*share j))
    {i : I} (hi : small i) (fixed : P.opposite i = i) :
    (G.spanning (Y)).inside (P.part i) = ∅ ∧
    Fintype.card (Fin r ⊕ Fin p) - 2*(P.part i).card ≤
      ((G.spanning (Y)).boundary (P.part i)).card ∧
    ((Fintype.card (Fin r ⊕ Fin p) - 2*(P.part i).card : ℕ) : ℝ) ≤ θ/100000*p/2 ∧
    (Visible G P d i → (p:ℝ)/50 ≤ (((G.spanning (Y)).boundary (P.part i)).card:ℝ)) := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  refine ⟨no_ordinary_inside (translate_sub G P Q (uncolored Z)) fixed,?_,
    c.setting.geom.ordinary_upper c.setting.reg c.setting.gm
      (Nat.cast_pos.mp c.setting.scale.dp) fixed budget.scale.pos.le budget.scale.pal tiny,
    ordinary_exposed geo track budget rem large hi fixed⟩
  have kept : F ⊆ (Y) := by
    rw [← translate_lift G P Q c.first.kept]
    exact translate_mono G P Q rem.keep
  rw [Attach.restrict_boundary,inter_comm]
  exact c.first.ordinary_lower fixed kept

end
end MultiTotal.Stage
