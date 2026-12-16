import MultiRegions.Virtual

/-! Any induced set of virtual names injects into the padded host
on the intersection with the ordinary region. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem inside_mem {X F : Type} [Fintype F] (H : Graph X F) (S : Finset X) (e : F) :
    e ∈ H.inside S ↔ H.a e ∈ S ∧ H.b e ∈ S := by
  rw [Graph.inside,mem_filter,and_iff_right (mem_univ _)]

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (C : Grouping P J) (G : Graph V E) {N d : ℕ}
    (Q : G.PadGraphs C.pads N d) [DecidableEq (G.padHost C.pads Q).EdgeType]

local notation "H" => expanded C G Q
local notation "O" => ordinary C G N d
local notation "Z" => virtualNames C G Q
local notation "T" => vertices C G N d

theorem thin (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (S : Finset ↥T) (small : (S.card:ℝ) ≤ (N:ℝ)*d) :
    2*Factor.count H Z S ≤ 0.05*(d:ℝ)*(S ∩ O).card := by
  let L := (S ∩ O).map (Function.Embedding.subtype _)
  have size : L.card = (S ∩ O).card := card_map _
  have sm : L.card ≤ N*d := by
    rw [size]
    exact (card_le_card inter_subset_left).trans (by exact_mod_cast small)
  let W := (univ : Finset ↥(ground C G Q)).filter fun e =>
    e.val.val ∈ G.virt C.pads Q ∧ e.val.val ∈ (G.padHost C.pads Q).inside L
  have sub : (H).inside S ∩ Z ⊆ W.map Function.Embedding.inl := by
    intro e he
    obtain ⟨hit,mem⟩ := mem_inter.mp he
    obtain ⟨l,r⟩ := (inside_mem _ _ _).mp hit
    obtain ⟨a,b⟩ := virtual_ends C G Q pads e mem
    obtain ⟨z,hz,rfl⟩ := (mem_virtual C G Q e).mp mem
    exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz,(inside_mem _ _ _).mpr
      ⟨mem_map.mpr ⟨_,mem_inter.mpr ⟨l,a⟩,rfl⟩,mem_map.mpr ⟨_,mem_inter.mpr ⟨r,b⟩,rfl⟩⟩⟩,rfl⟩
  have sparse := G.virt_sparse C.pads Q pads L sm
  rw [size] at sparse
  unfold Factor.count
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by norm_num)) sparse
  refine (card_le_card sub).trans ?_
  rw [card_map]
  refine card_le_card_of_injOn (fun a : ↥(ground C G Q) => a.val.val) ?_
    (fun _ _ _ _ eq => Subtype.ext (Subtype.ext eq))
  intro e he
  simp only [mem_coe,mem_inter]
  obtain ⟨virt,inside⟩ := (mem_filter.mp he).2
  exact ⟨inside,virt⟩

end
end MultiTotal.Regions
