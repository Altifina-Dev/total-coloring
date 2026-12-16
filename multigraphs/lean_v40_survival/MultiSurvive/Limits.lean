import MultiSurvive.Incidence
import MultiSurvive.Small
import MultiSurvive.Budget
import MultiGroup.Original
import MultiGroup.Capacity
import MultiCut.Orbit

/-! The two local incidence tests are evaluated on the surviving
edge names. The orientation of each paired group is the one used
in the discrepancy calculation. -/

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
    (Y : Finset (↥((G.padHost P Q).inside (active G P N d))))
    (geo : G.SmallBounds P small d θ η) (sc : Attach.Scale p d (θ/100000) γ η)
    (tiny : 400*θ < γ)

local notation "D" => discard G P Q W Y

include geo sc tiny in
theorem part_limit {i : I} (hi : small i) (sub : (P.part i).map (f) ⊆ W l) :
    (Group.incidences (H₀) (D) ((P.part i).map (f)):ℝ) ≤ η*d^2 ∧
    ∀ x ∈ (P.part i).map (f), (((H₀).star (D) x).card:ℝ) ≤ p/200 := by
  have bound (x : V) (hx : x ∈ P.part i) :
      (((H₀).star (D) ((f) x)).card:ℝ) ≤ (G.star (G.keptEdges P) x).card := by
    rw [selected_star G P Q W Y (sub (mem_map.mpr ⟨x,hx,rfl⟩))]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (translate_sub G P Q Y)))
  constructor
  · rw [Group.incidences,sum_map,Nat.cast_sum]
    exact (sum_le_sum bound).trans (geo.mass i hi)
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    have dp : 0 < (d:ℝ) := by
      by_contra! h
      linarith only [sc.large,mul_nonpos_of_nonneg_of_nonpos sc.gp.le h]
    exact (Group.add_cap dp tiny sc.pal ((bound x hx).trans (geo.cap i hi x hx))).le

include geo sc tiny in
theorem ordinary_test {i : I} (hi : small i) (fix : P.opposite i = i)
    (eq : W l = (P.part i ∪ P.part (P.opposite i)).map (f)) :
    Attach.Branch (H₀) (D) (W l) p d η := by
  rw [fix,union_idempotent] at eq
  have sub : (P.part i).map (f) ⊆ W l := eq.symm.subset
  obtain ⟨mass,cap⟩ := part_limit W Y geo sc tiny hi sub
  rw [eq]
  refine .ordinary (Eq.trans ?_ (ordinary_clear G P Q W Y fix sub)) ?_ cap
  · ext e
    simp only [mem_inter]
  linarith only [mass,mul_nonneg sc.en (sq_nonneg (d:ℝ))]

omit [Fintype K] in
theorem oriented_side (setting : ReserveSetting G P Q A B S θ η γ t k)
    {i : I} (hi : P.opposite i ≠ i) :
    ∃ (a : K) (b : I), (b = i ∨ b = P.opposite i) ∧ P.opposite b ≠ b ∧
      (A a).map (put (X)) = (P.part b).map Function.Embedding.inl ∧
      (B a).map (put (X)) = (P.part (P.opposite b)).map Function.Embedding.inl := by
  obtain ⟨x,hx⟩ := setting.nonempty i hi
  obtain ⟨a,ha⟩ := setting.zones.cover _ (original_live G P setting.live_eq hi hx)
  obtain ⟨b,hb,hA,hB⟩ := setting.sides a
  refine ⟨a,b,?_,hb,hA,hB⟩
  have mem : Sum.inl x ∈ (A a ∪ B a).map (put (X)) := mem_map.mpr ⟨_,ha,rfl⟩
  rw [map_union,hA,hB] at mem
  rcases mem_union.mp mem with left | right
  · obtain ⟨y,hy,h⟩ := mem_map.mp left
    have e : y = x := Sum.inl.inj h
    subst y
    exact .inl (P.unique hy hx)
  · obtain ⟨y,hy,h⟩ := mem_map.mp right
    have e : y = x := Sum.inl.inj h
    subst y
    have eq := P.unique hx hy
    exact .inr (by rw [eq,P.inv])

end
end MultiTotal.Stage
