import MultiStages.Selection

/-! Transport the simultaneous charges to the padded host.
Only original vertices have a nonzero charge. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Split Replacements
open scoped Classical
noncomputable section

variable {V U : Type} [Fintype V] (ι : V ↪ U) (f : V → ℕ)

def feeAt (y : U) := ∑ x, if ι x = y then f x else 0

@[simp] theorem feeAt_orig (x : V) : feeAt ι f (ι x) = f x := by
  simp [feeAt]

theorem feeAt_added {y : U} (hy : ∀ x, ι x ≠ y) : feeAt ι f y = 0 := by
  unfold feeAt
  exact sum_eq_zero fun x _ => ite_eq_right (hy x)

theorem feeAt_single {d : ℕ} (single : ∀ x, (f x:ℝ) ≤ 2*(Real.log d)^2) (y : U) :
    (feeAt ι f y:ℝ) ≤ 2*(Real.log d)^2 := by
  by_cases a : ∃ x, ι x = y
  · obtain ⟨x,rfl⟩ := a
    rw [feeAt_orig]
    exact single x
  · push Not at a
    rw [feeAt_added _ _ a,Nat.cast_zero]
    positivity

theorem feeAt_area (S : Finset V) :
    ∑ y ∈ S.map ι, (feeAt ι f y:ℝ) = ∑ x ∈ S, (f x:ℝ) := by
  rw [sum_map]
  simp

variable {E T I J B K : Type} [Fintype E] [Fintype T] [Fintype I] [Fintype J]
    [Fintype B] [Fintype K] {G : Graph V E} {d N p : ℕ} {θ θ₁ η : ℝ}

theorem FirstData.largeWeighted (D : FirstData G I J B K d N p θ θ₁ η)
    {F : Finset E} (h : D.Protected F f) (M : Graph U T)
    (link : ∀ i, ∀ x ∈ D.high, M.edgeTo ((D.S i).map ι) (ι x) = G.edgeTo (D.S i) x) (i : I) :
    ∑ y ∈ D.high.map ι, M.edgeTo ((D.S i).map ι) y / d * feeAt ι f y ≤
      3 * η * d + err d := by
  rw [sum_map]
  refine le_trans (sum_le_sum ?_) (h.weighted i)
  intro x hx
  rw [link _ _ hx,feeAt_orig]

theorem FirstData.targets (D : FirstData G I J B K d N p θ θ₁ η) (i : I) :
    (D.S i).map ι ⊆ D.receivers.map ι :=
  map_subset_map.mpr (subset_biUnion_of_mem D.S (mem_univ i))

omit [Fintype V] in
private theorem preserve_disjoint {X Y : Finset V} (h : Disjoint X Y) :
    Disjoint (X.map ι) (Y.map ι) := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,eq⟩ := mem_map.mp hv
  exact disjoint_left.mp h hx (ι.injective eq ▸ hy)

theorem FirstData.part_sep (D : FirstData G I J B K d N p θ θ₁ η) (i j : I) (ne : i ≠ j) :
    Disjoint ((D.S i).map ι) ((D.S j).map ι) :=
  preserve_disjoint ι (D.sep i j ne)

theorem FirstData.high_sep (D : FirstData G I J B K d N p θ θ₁ η) :
    Disjoint (D.high.map ι) (D.receivers.map ι) :=
  preserve_disjoint ι D.separate

end
end MultiTotal.Protect
