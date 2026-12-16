import MultiTransfer.Branches
import TotalColoring.FlowZonesPartition

/-! Consecutive groups inside each paired core. There is one test
per group and color. The whole-core cap is the ceiling of the
larger side divided by the degree. Based on FlowZones in v66. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N : ℕ} {u z γ η t l T τ : ℝ} {X : System C S m T τ} {D : V → ℝ}
    (spec : PathEstimates G U R F A B S u z γ d X)
    (p : ReserveData G R D A B S d N γ η u t l) (small : 4*η ≤ 0.49*z)

def blocks (A B : I → Finset V) := univ.image fun i => A i ∪ B i

omit [Fintype V] in
theorem Zones.blocks (a : Walk.Zones A B S) :
    (Walk.blocks A B : Set (Finset V)).PairwiseDisjoint id := by
  intro L hL M hM ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hL
  obtain ⟨j,_,rfl⟩ := mem_image.mp hM
  exact a.dis i j (fun h => ne (by rw [h]))

omit [Fintype I] [Fintype V] in
theorem Zones.widthSize (a : Walk.Zones A B S) (i : I) :
    ((A i ∪ B i).card : ℝ) ≤ 2 * width (A i) (B i) := by
  rw [card_union_of_disjoint (a.ab i),Nat.cast_add,two_mul,width]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

include spec p in
theorem PathEstimates.coreRow (i : I) (c : C) :
    ∑ y ∈ A i ∪ B i, ∑ v, X.R c y v ≤ 4*η*d := by
  rw [(spec.names.2.2 c).2.1]
  exact p.core_weight i

include spec p small in
theorem PathEstimates.widthRow (i : I) (c : C) :
    ∑ y ∈ A i ∪ B i, ∑ v, X.R c y v ≤ X.t * width (A i) (B i) := by
  refine (spec.coreRow p i c).trans ?_
  rw [← spec.names.1] at small
  linarith only [mul_le_mul_of_nonneg_right small p.scale.dp.le,
    mul_le_mul_of_nonneg_left (p.pairs i).size (X.kernels c).factor_nn]

def PathEstimates.groups (spec : PathEstimates G U R F A B S u z γ d X)
    (p : ReserveData G R D A B S d N γ η u t l) (pay : 4*η ≤ 0.49*z) : X.Zones (3*X.t*d) where
  core := Group.group (blocks A B) (2*d)
  m _ := d
  k _ := 1
  same := Group.same _ _ p.zones.blocks
  sameCap _ _ _ := rfl
  away y := by
    refine disjoint_left.mpr fun v hv live => ?_
    have mem := Group.subset (blocks A B) (2*d) y hv
    rcases Group.cases_core (blocks A B) y with empty | ⟨hit,_⟩
    · simp [empty] at mem
    obtain ⟨i,_,eq⟩ := mem_image.mp hit
    exact p.zones.out v live i (by rwa [eq])
  size y := by
    have dp := Nat.cast_pos.mp p.scale.dp
    exact_mod_cast Group.size (blocks A B) (2*d) (by positivity) y
  cut c y := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Group.subset (blocks A B) (2*d) y)
      (fun v _ _ => sum_nonneg fun x _ => (X.kernels c).real_nn v x)) ?_
    rcases Group.cases_core (blocks A B) y with empty | ⟨hit,_⟩
    · rw [empty,sum_empty]
      exact mul_nonneg (X.kernels c).factor_nn (Nat.cast_nonneg _)
    obtain ⟨i,_,eq⟩ := mem_image.mp hit
    rw [← eq]
    refine (spec.coreRow p i c).trans (mul_le_mul_of_nonneg_right ?_ p.scale.dp.le)
    rw [← spec.names.1] at pay
    linarith only [pay,(X.kernels c).factor_nn]
  positive _ := Nat.one_pos
  budget _ := by simp

theorem PathEstimates.terminals {K : Trial V C m → Prop}
    (terminal : ∀ c y, ((testsAt m c (endsIn ((spec.groups p small).core y))).filter K).card ≤
        (spec.groups p small).k y)
    (i : I) (c : C) :
    ((testsAt m c (endsIn (A i ∪ B i))).filter K).card ≤ ⌈width (A i) (B i) / d⌉₊ := by
  have dp : 0 < (d:ℝ) := p.scale.dp
  refine Group.terminal_count (blocks A B) (2*d) p.zones.blocks K c (Nat.mul_pos (by decide) (Nat.cast_pos.mp dp))
    _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩) ?_ (terminal c)
  have ceil := (div_le_iff₀ dp).mp (Nat.le_ceil (width (A i) (B i) / d))
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [p.zones.widthSize i,ceil]

end
end MultiTotal.Walk
