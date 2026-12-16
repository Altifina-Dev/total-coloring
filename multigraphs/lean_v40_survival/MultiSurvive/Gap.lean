import MultiMain.FirstProperty
import MultiTotalNext.PadMatching
import MultiStep.Zones
import TotalColoring.RestoreScalePowers

/-! The reserve on an original copy retains half the host gap.
The estimate descends to every subset of marked names on active
vertices, including after removal of all used names. -/

namespace MultiTotal.Stage

open Finset Graph Protect Walk TotalColoring.Host TotalColoring.Split TotalColoring.Reserve
open scoped Classical
noncomputable section

theorem reserve_gap_scale {β γ : ℝ} (bp : 0 < β) (gp : 0 < γ) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ k : ℕ, γ*d/5 ≤ k → 46 * err d + 3 ≤ β / 2 * k := by
  let c := 490 / (β * γ)
  obtain ⟨D,large⟩ := TotalColoring.Restore.scale_powers (max 2 c) (le_max_left _ _)
  refine Filter.eventually_atTop.mpr ⟨D,?_⟩
  intro d hd k low
  obtain ⟨_,one,_,paid,_⟩ := large d hd
  have bound : c * err d ≤ d :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans one)).trans paid
  rw [show c = 490 / (β * γ) from rfl,div_mul_eq_mul_div,div_le_iff₀ (mul_pos bp gp)] at bound
  linarith only [one,bound,mul_le_mul_of_nonneg_left low bp.le]

private theorem endpoints {V E : Type} [Fintype E] {G : Graph V E}
    {U : Finset V} {e : E} (h : e ∈ G.inside U) : G.a e ∈ U ∧ G.b e ∈ U :=
  (mem_filter.mp h).2

private theorem restrict_count {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (X : Finset V) [DecidableEq (↥(G.inside X))]
    {D : Finset (↥(G.inside X))} {R : Finset E}
    (sub : D ⊆ narrow G X R) (U : Finset (↥X)) :
    (((induced G X).inside U ∩ D).card:ℝ) ≤ Factor.count G R (U.map (put X)) := by
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ => Subtype.ext)
  intro e he
  obtain ⟨inside,mark⟩ := mem_inter.mp he
  obtain ⟨a,b⟩ := endpoints (G := induced G X) (U := U) (e := e) inside
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,(mem_narrow G X).mp (sub mark)⟩
  · exact mem_map.mpr ⟨(induced G X).a e,a,rfl⟩
  · exact mem_map.mpr ⟨(induced G X).b e,b,rfl⟩

private theorem reserve_count {V E : Type} [Fintype E] [DecidableEq E]
    {G : Graph V E} {R : Finset E} {d N j k : ℕ} {β : ℝ}
    (low : share j * d - 3 ≤ k) (high : (k : ℝ) ≤ share j * d)
    (close : ∀ Y : Finset V, Y.card ≤ N * d →
      |Factor.count G R Y - share j * Factor.count G univ Y| ≤ 23 * err d * Y.card)
    (gap : G.HostGap d N β) (bn : 0 ≤ β) (budget : 46 * err d + 3 ≤ β / 2 * k)
    (Y : Finset V) (size : Y.card ≤ N * d) :
    2 * Factor.count G R Y ≤ (1-β/2) * k * Y.card := by
  have coeff : share j * ((1-β)*d) + 46 * err d ≤ (1-β/2)*k := by
    linarith only [low,budget,mul_le_mul_of_nonneg_left high bn]
  have upper := (abs_le.mp (close Y size)).2
  have all : Factor.count G univ Y = (G.inside Y).card := by
    rw [Factor.count,inter_univ]
  rw [all] at upper
  have base := mul_le_mul_of_nonneg_left (gap Y size)
    (show 0 ≤ share j by unfold share; positivity)
  linarith only [upper,base,mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (α := ℝ) Y.card)]

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N j k p : ℕ} (Q : G.PadGraphs P N d)
    {t γ β : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

theorem reserve_gap (first : FirstProperty G P Q F R R' j k (t * γ))
    (gap : (H).HostGap d N β) (bn : 0 ≤ β) (budget : 46 * err d + 3 ≤ β / 2 * k)
    (size : p ≤ N * d) [DecidableEq (H₀).EdgeType] {D : Finset (H₀).EdgeType}
    (sub : D ⊆ narrow (H) (X) R) (U : Finset (↥(X))) (small : U.card < p) :
    2 * (((H₀).inside U ∩ D).card:ℝ) ≤ (1-β/2) * k * U.card := by
  have inside := restrict_count (H) (X) sub U
  have bound := reserve_count first.low first.high first.close gap bn budget (U.map (put (X)))
    (by rw [card_map]; exact small.le.trans size)
  rw [card_map] at bound
  exact (mul_le_mul_of_nonneg_left inside (by norm_num : (0:ℝ) ≤ 2)).trans bound

end
end MultiTotal.Stage
