import MultiSide.LocalSupply
import MultiAttach.Twin

/-! Local assignment for a paired core, including the side of every
assigned vertex and the number of representatives on either side. -/

namespace MultiTotal.Side

open Finset MultiTotal.Group
open MultiTotal.Attach (sumAt side side_sep side_load sumAt_some sumAt_eq)
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    {p : ℕ} {θ : ℝ} {U W : Finset V} {s : ℤ}

omit [Fintype V] in
private theorem side_membership {C D : Type} [Fintype C] [Fintype D]
    (f : V → C) (g : V → D) (apart : Disjoint U W) (x : V) (hx : x ∈ U ∪ W) :
    (some (side U f g x) ∈ leftSide C D ↔ x ∈ U) ∧
    (some (side U f g x) ∈ rightSide C D ↔ x ∈ W) := by
  rcases mem_union.mp hx with a | b
  · simp [side,a,disjoint_left.mp apart a]
  · simp [side,b,disjoint_right.mp apart b]

local notation "aCount" => incidences G univ U
local notation "bCount" => incidences G univ W

theorem ready_paired (apart : Disjoint U W) (even : Even p) (pos : 0 < θ)
    (tiny : θ ≤ 1/100) (size : 100 * count ((aCount)+(bCount)) p s.natAbs ≤ p)
    (cap : ∀ v ∈ U ∪ W, (G.deg v:ℝ) ≤ p/200)
    (enough : (p:ℝ)/50 ≤ (G.boundary (U ∪ W)).card)
    (signed : 100 * |signedLate p (aCount) (bCount) s| ≤ p) :
    ∃ (C : Type) (_ : Fintype C) (f : V → C) (E : Type) (_ : Fintype E)
      (H : Graph C E) (A B : Finset C) (z : C),
      (∀ e, G.a e ∈ U ∪ W → G.b e ∈ U ∪ W → f (G.a e) ≠ f (G.b e)) ∧
      Paired H p (G.boundary (U ∪ W)).card (sumAt G (U ∪ W) f) θ s A B z ∧
      (∀ x ∈ U ∪ W, (f x ∈ A ↔ x ∈ U) ∧ (f x ∈ B ↔ x ∈ W)) ∧
      A.card ≤ count ((aCount)+(bCount)) p s.natAbs ∧
      B.card ≤ count ((aCount)+(bCount)) p s.natAbs := by
  have big := count_lower ((aCount)+(bCount)) p s.natAbs
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨l,r⟩ := side_neighbors ((aCount)+(bCount)) p s
  obtain ⟨diff,_,mi⟩ := side_counts ((aCount)+(bCount)) p s
  obtain ⟨f,g,ok,ok'⟩ := paired_classes G univ (A := U) (B := W) pp le_rfl cap s
  have h := paired _ _ (weight_total G univ U f) (weight_total G univ W g)
    ok.1 ok'.1 even size signed pos tiny
  obtain ⟨F,inst,H,data⟩ := paired_available h ok.1 ok'.1 enough
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    size (by rw [Fintype.card_fin]; exact l) (by rw [Fintype.card_fin]; exact r)
    (by rw [Fintype.card_fin,Fintype.card_fin]; exact diff)
  refine ⟨_,inferInstance,fun v => some (side U f g v),F,inst,H,leftSide _ _,rightSide _ _,none,
    side_sep G U f g apart (fun e => ok.2 e (mem_univ _))
      (fun e => ok'.2 e (mem_univ _)),?_,side_membership f g apart,?_,?_⟩
  · rw [sumAt_some,side_load G U f g apart,sumAt_eq,sumAt_eq]
    exact data
  · rw [left_card,Fintype.card_fin]
    exact l.2
  · rw [right_card,Fintype.card_fin]
    exact r.2

end
end MultiTotal.Side
