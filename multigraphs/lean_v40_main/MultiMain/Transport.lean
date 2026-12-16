import MultiMain.Blocks
import MultiMain.RealData
import MultiStages.LayerTests

/-! Charge sums on actual host regions, including the added vertices.
An added vertex has charge zero before the distinct-target corrections. -/

namespace MultiTotal.Protect

open Finset Graph TotalColoring.Host TotalColoring.Split
open scoped Classical
noncomputable section

theorem fee_preimage {V U : Type} [Fintype V] (ι : V ↪ U) (f : V → ℕ) (Y : Finset U) :
    ∑ y ∈ Y, (feeAt ι f y:ℝ) = ∑ x ∈ originals ι Y, (f x:ℝ) := by
  rw [← feeAt_area ι]
  symm
  have sub : (originals ι Y).map ι ⊆ Y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (mem_filter.mp hx).2
  apply sum_subset sub
  intro y hy out
  rw [feeAt_added _ _ (by
    intro x h
    exact out (mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h.symm ▸ hy⟩,h⟩)),Nat.cast_zero]

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N p : ℕ} (Q : G.PadGraphs P N d)
    {θ θ₁ η : ℝ} {X : K → Finset (G.PadVertex P N d)}

abbrev orig (N d : ℕ) := (Function.Embedding.inl : V ↪ G.PadVertex P N d)

theorem low_region (θ : ℝ) (y : G.PadVertex P N d) :
    originals (orig G P N d) ((regionNeighbors G P Q y).filter
      (fun x => x ∉ (high P d G θ).map Function.Embedding.inl ∧
        x ∉ (receivers P d).map Function.Embedding.inl)) =
      hostNeighbors (G.padHost P Q) Function.Embedding.inl (low P d G θ) y := by
  ext x
  simp only [originals,mem_filter]
  change _ ∧ Sum.inl x ∈ regionNeighbors G P Q y ∧
    Sum.inl x ∉ (high P d G θ).map (orig G P N d) ∧
    Sum.inl x ∉ (receivers P d).map (orig G P N d) ↔ _
  rw [region_orig,mem_hostNeighbors,mem_hostNeighbors]
  simp only [show Sum.inl x = orig G P N d x from rfl,Finset.mem_map' ,low,mem_sdiff,mem_univ]
  tauto

theorem under_region (y : G.PadVertex P N d) :
    originals (orig G P N d) ((regionNeighbors G P Q y).filter
      (fun x => x ∈ (receivers P d).map Function.Embedding.inl)) =
      hostNeighbors (G.padHost P Q) Function.Embedding.inl (receivers P d) y := by
  ext x
  simp only [originals,mem_filter]
  change _ ∧ Sum.inl x ∈ regionNeighbors G P Q y ∧
    Sum.inl x ∈ (receivers P d).map (orig G P N d) ↔ _
  rw [region_orig,mem_hostNeighbors,mem_hostNeighbors]
  simp only [show Sum.inl x = orig G P N d x from rfl,Finset.mem_map' ,mem_univ]
  exact ⟨fun h => ⟨h.2.2,h.2.1.2⟩,fun h => ⟨trivial,⟨receivers_sub P d h.1,h.2⟩,h.1⟩⟩

variable {G P Q} {s : Setting G P Q X p θ₁ η} {F : Finset E} {f : V → ℕ}

theorem exceptional_sum (h : (s.tests θ).Protected F f) (k : K) :
    ∑ x ∈ X k, (feeAt (orig G P N d) f x:ℝ) ≤ 6*(X k).card + err d := by
  rw [fee_preimage]
  exact (h.exceptional k).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (original_size _ _)) (by norm_num)) _)

end
end MultiTotal.Protect
