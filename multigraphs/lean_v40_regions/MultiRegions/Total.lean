import MultiRegions.Base
import MultiRows.Grouped
import MultiRows.Paired
import MultiShortcut.Cut

/-! Compare the two degree sums on a rounded region. Each included
grouped core costs two shore errors, even when one shore is empty.
At all other vertices the comparison is pointwise. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

private theorem aggregate {V J I : Type} [DecidableEq V] [Fintype J] [Fintype I]
    (C : J ⊕ I → Finset V) (S : Finset V) (f : V → ℝ)
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (cover : ∀ x, x ∉ S → ∃ i, x ∈ C i)
    {e u m r : ℝ} (en : 0 ≤ e) (un : 0 ≤ u)
    (group : ∀ i, |∑ x ∈ C (.inl i), f x| ≤ u)
    (pair : ∀ i, ∀ x ∈ C (.inr i), |f x| ≤ e)
    (point : ∀ x ∈ S, |f x| ≤ e)
    (Y : Finset V) (size : (Y.card:ℝ) ≤ m)
    (whole : ∀ i, C i ⊆ Y ∨ Disjoint (C i) Y)
    (few : ((Shortcut.included C Y).card:ℝ) ≤ r) :
    |∑ x ∈ Y, f x| ≤ m*e + r*u := by
  let L := univ.filter fun i : J => C (.inl i) ⊆ Y
  let Z := L.biUnion fun i => C (.inl i)
  have sub : Z ⊆ Y := by
    intro x hx
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).2 mem
  have count : (L.card:ℝ) ≤ r := by
    refine le_trans (Nat.cast_le.mpr ?_) few
    exact card_le_card_of_injOn Sum.inl
      (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩) Sum.inl_injective.injOn
  have sep : (L : Set J).PairwiseDisjoint (fun i => C (.inl i)) :=
    fun i _ j _ ne => dis _ _ fun eq => ne (Sum.inl.inj eq)
  have other (x : V) (hx : x ∈ Y \ Z) : |f x| ≤ e := by
    by_cases vis : x ∈ S
    · exact point x vis
    obtain ⟨mem,off⟩ := mem_sdiff.mp hx
    obtain ⟨i|i,hit⟩ := cover x vis
    · have all := (whole _).resolve_right (fun h => disjoint_left.mp h hit mem)
      exact (off (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,all⟩,hit⟩)).elim
    exact pair i x hit
  rw [← sum_sdiff sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum other).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans size) en
  · rw [show Z = L.biUnion (fun i => C (.inl i)) from rfl,sum_biUnion sep]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => group i).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right count un

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}
    (h : Entry.Reserved R.frame O k N j z)

local notation "T" => vertices C G N d
local notation "G₀" => expanded C G Q
local notation "R₀" => reserved C G Q O
local notation "H" => reserved C G Q univ
local notation "v" => orig C G N d

private def rowError (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d)
    (O : Finset ↥(G.activePad P C.K C.opp Q)) (k : ℕ) (x : ↥(vertices C G N d)) : ℝ :=
  (((expanded C G Q).star (reserved C G Q O) x).card:ℝ) -
    (k:ℝ)/d*((expanded C G Q).star (reserved C G Q univ) x).card

local notation "w" => rowError C G Q O k

include h in
private theorem group_error (i : J) :
    |∑ x ∈ cores C G N d (.inl i), w x| ≤ 2*((d:ℝ)*(Real.log d)^3) := by
  have shore (b : Bool) :
      |∑ x ∈ (if b then C.L i else C.R i).map v, w x| ≤ (d:ℝ)*(Real.log d)^3 := by
    unfold rowError
    rw [sum_sub_distrib,← mul_sum,Rows.group_sum B Q reg O i b,Rows.group_sum B Q reg univ i b]
    have eq : Frame.part R.plan i b = B.shore (C.Aux G N d) i b := by
      refine Eq.trans ?_ (R.part_eq i b)
      ext x
      simp only [Frame.part,mem_filter,mem_univ]
    have bound := h.shore i b
    rw [eq] at bound
    exact bound
  rw [cores,sum_union ((zones C G N d).ab _),two_mul]
  exact (abs_add_le _ _).trans (add_le_add (shore true) (shore false))

variable (labels : R.ExactLabels) (spec : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

include h labels spec in
private theorem pair_error (i : Rep C) (x : ↥T) (hx : x ∈ cores C G N d (.inr i)) :
    |w x| ≤ a₁ p z+5+(Real.log d)^2 := by
  have point (r : C.K) (pair : C.pads.opposite r ≠ r)
      (mem : x ∈ (P.part r.val).map v) : |w x| ≤ a₁ p z+5+(Real.log d)^2 := by
    obtain ⟨y,hy,rfl⟩ := mem_map.mp mem
    unfold rowError
    rw [Rows.paired_degree B Q reg spec r pair y hy]
    exact (Rows.paired_split R h labels spec r pair y hy).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have ne : C.pads.opposite i.val ≠ i.val := fun eq => i.paired (congrArg Subtype.val eq)
  exact (mem_union.mp hx).elim (point i.val ne)
    (point (C.pads.opposite i.val) (fun eq => ne (C.pads.inv.injective eq)))

include h spec in
private theorem live_error (x : ↥T) (hx : x ∈ live C G N d) :
    |w x| ≤ a₁ p z+5+(Real.log d)^2 := by
  unfold rowError
  rw [Rows.star_live B Q reg O spec x hx,Rows.star_live B Q reg univ spec x hx]
  exact (h.rep (B.project x.val)).trans
    (add_le_add_left (add_le_add_right (by norm_num : (2:ℝ) ≤ 5) _) _)

include h labels spec in
theorem total {n l : ℝ} (zp : 0 < z)
    (budget : (N:ℝ)*d*(a₁ p z+5+(Real.log d)^2) + 2*(n/l)*d*(Real.log d)^3 ≤
      (d:ℝ)^((7:ℝ)/4))
    (Y : Finset ↥T) (size : (Y.card:ℝ) ≤ (N:ℝ)*d)
    (whole : ∀ i, cores C G N d i ⊆ Y ∨ Disjoint (cores C G N d i) Y)
    (number : ((Shortcut.included (cores C G N d) Y).card:ℝ) ≤ n/l) :
    |(∑ x ∈ Y, (((G₀).star R₀ x).card:ℝ)) -
      (k:ℝ)/d*(∑ x ∈ Y, (((G₀).star H x).card:ℝ))| ≤ (d:ℝ)^((7:ℝ)/4) := by
  have en : 0 ≤ a₁ p z+5+(Real.log d)^2 := by
    have := Plan.cost_pos p zp
    positivity
  have ln : 0 ≤ Real.log d := by
    by_cases zero : d = 0
    · simp [zero]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero)
  have Z := zones C G N d
  rw [mul_sum,← sum_sub_distrib]
  refine (aggregate (cores C G N d) (live C G N d) w Z.dis Z.cover en
    (by positivity) (group_error R h) (pair_error R h labels spec) (live_error R h spec)
    Y size whole number).trans ?_
  refine le_trans (le_of_eq ?_) budget
  ring

end
end MultiTotal.Regions
