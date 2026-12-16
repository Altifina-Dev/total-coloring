import MultiStep.Active
import MultiStep.Exceptional
import MultiMain.VirtualBlock
import MultiMain.FirstProperty

/-! No change of live-to-core entries during the exchanges.
The assigned classes avoid every short vertex. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L : ℝ} {F R : Finset (G.padHost P Q).EdgeType}
    {X : Finset (G.PadVertex P N d)} {A B : K → Finset (↥X)} {S : Finset (↥X)}
    {D : (↥X) → ℝ} {e : (↥X) → Option K}

local notation "H" => G.padHost P Q
local notation "H₀" => induced (H) X
local notation "R₀" => narrow (H) X R
private theorem bundle_end {Z W : Type} [Fintype W] {J : Graph Z W}
    {x y : Z} {e : W} (h : e ∈ J.bundle x y) : J.Inc y e :=
  (mem_filter.mp h).2.2.2

def Sides (X : Finset (G.PadVertex P N d)) (A B : K → Finset (↥X)) : Prop :=
  ∀ k, ∃ i, P.opposite i ≠ i ∧
    (A k).map (put X) = (P.part i).map Function.Embedding.inl ∧
    (B k).map (put X) = (P.part (P.opposite i)).map Function.Embedding.inl

omit [Fintype K] [Fintype V] [Fintype I] in
theorem in_pair (sides : Sides G P X A B) {k : K} {y : X} (hy : y ∈ A k ∪ B k) :
    ∃ i, P.opposite i ≠ i ∧ atBlock G P N d y.val = some i := by
  obtain ⟨i,hi,ha,hb⟩ := sides k
  rcases mem_union.mp hy with h | h
  · have hs : y.val ∈ (P.part i).map Function.Embedding.inl :=
      ha ▸ mem_map.mpr ⟨y,h,rfl⟩
    obtain ⟨x,hx,hxy⟩ := mem_map.mp hs
    exact ⟨i,hi,hxy ▸ block_original G P N d hx⟩
  · have hs : y.val ∈ (P.part (P.opposite i)).map Function.Embedding.inl :=
      hb ▸ mem_map.mpr ⟨y,h,rfl⟩
    obtain ⟨x,hx,hxy⟩ := mem_map.mp hs
    exact ⟨P.opposite i, by rw [P.inv]; exact Ne.symm hi, hxy ▸ block_original G P N d hx⟩

omit [Fintype K] in
theorem stable_mass (sides : Sides G P X A B) {F₀ : Finset E}
    {R' : Finset (H).EdgeType} {j k : ℕ} {z : ℝ}
    (first : FirstProperty G P Q F₀ R R' j k z)
    (u : ℝ) (x : X) (i : K) :
    coreMass (H₀) (R₀) A B u x i = coreMass (H₀) (narrow (H) X R') A B u x i := by
  apply sum_congr rfl
  intro y hy
  obtain ⟨a,ha,block⟩ := in_pair G P sides hy
  have eq := first.paired a ha _ ((block_pad G P _ _).mpr block)
  rw [narrow_actual, narrow_actual, actual_apply, actual_apply]
  have same : R ∩ (H).bundle x.val y.val = R' ∩ (H).bundle x.val y.val := by
    ext e
    simp only [mem_inter]
    by_cases h : e ∈ (H).bundle x.val y.val
    · have h' := bundle_end h
      have iff := Finset.ext_iff.mp eq e
      simp only [Graph.mem_star, h', and_true] at iff
      rw [iff]
    · simp [h]
  rw [same]

omit [Fintype K] in
theorem short_zero (sides : Sides G P X A B) (ss : S.map (put X) = live G P N d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (R : Finset (H).EdgeType) (u : ℝ) (x : X) (hx : x ∈ S)
    (hs : x.val ∈ (G.pruneLayout pads).short) (i : K) :
    coreMass (H₀) (narrow (H) X R) A B u x i = 0 := by
  apply sum_eq_zero
  intro y hy
  rw [narrow_actual]
  apply actual_non_neighbor
  intro adj
  obtain ⟨a,ha,block⟩ := in_pair G P sides hy
  have eq := G.short_neighbor_block P Q pads y.val x.val
    ((SimpleGraph.mem_neighborFinset _ _ _).mpr adj.symm) hs
  change atBlock G P N d x.val = atBlock G P N d y.val at eq
  have mem : x.val ∈ live G P N d := ss ▸ mem_map.mpr ⟨x,hx,rfl⟩
  exact ha ((mem_filter.mp mem).2 a (eq.trans block))

end
end MultiTotal.Stage
