import MultiMain.Blocks
import MultiMain.RestoreChargesData
import MultiTotalNext.PadOdd

/-! Initial costs on the original host. A loss caused by restricting
the first odd-degree split occurs at most once at each exceptional
vertex. The degree deficits of the restoration have independent
bounds on the same neighborhoods and padding blocks. -/

namespace MultiTotal.Stage

open Finset Graph Protect TotalColoring.Host TotalColoring.Split TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E I K : Type}

theorem padSet_union [DecidableEq V] {X Z : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
    (A : ∀ i, (X i ⊕ Z i) ↪ V) (i : I) :
    padSet A i = padSide A (i,true) ∪ padSide A (i,false) := by
  refine Subset.antisymm ?_ (union_subset (padSide_sub A (i,true)) (padSide_sub A (i,false)))
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  rcases x with x | z
  · exact mem_union_left _ (mem_map.mpr ⟨.inl x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩)
  · exact mem_union_right _ (mem_map.mpr ⟨.inr z,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩)

private theorem loss_on [DecidableEq V] {l : V → ℕ} {Y S : Finset V} {c : ℝ}
    (one : ∀ x, l x ≤ 1) (supp : ∀ x, x ∉ Y → l x = 0)
    (bound : ((Y ∩ S).card : ℝ) ≤ c) : ∑ x ∈ S, (l x : ℝ) ≤ c := by
  calc
    _ = ∑ x ∈ Y ∩ S, (l x : ℝ) := by
      symm
      refine sum_subset inter_subset_right ?_
      intro x hx out
      rw [supp x (fun hy => out (mem_inter.mpr ⟨hy,hx⟩)),Nat.cast_zero]
    _ ≤ ∑ _x ∈ Y ∩ S, (1 : ℝ) := sum_le_sum fun x _ => by exact_mod_cast one x
    _ = ((Y ∩ S).card : ℝ) := by simp
    _ ≤ c := bound

variable [Fintype V] [Fintype E] [Fintype I] (G : Graph V E) (P : Parts I V)
    {N d : ℕ} (Q : G.PadGraphs P N d) {l q : G.PadVertex P N d → ℕ}

structure InitialCosts (l : G.PadVertex P N d → ℕ) : Prop where
  region : ∀ y, ∑ x ∈ regionNeighbors G P Q y, (l x : ℝ) ≤ 2 * scale d
  block : ∀ i, ∑ x ∈ padSet (G.padEmbed P N d) i, (l x : ℝ) ≤ 2003 * N * scale d
  side : ∀ p, ∑ x ∈ padSide (G.padEmbed P N d) p, (l x : ℝ) ≤ 2003 * N * scale d

theorem initial_costs [DecidableEq (G.PadVertex P N d)] [DecidableEq (G.padHost P Q).EdgeType]
    (one : ∀ x, l x ≤ 1)
    (support : (∀ x, l x = 0) ∨ ∃ A B Y,
      (G.padHost P Q).PadDeletion (G.padEmbed P N d) N d A B Y ∧ ∀ x, x ∉ Y → l x = 0) :
    InitialCosts G P Q l := by
  rcases support with none | ⟨A,B,Y,del,supp⟩
  · constructor <;> intro i <;> simp only [none,Nat.cast_zero,sum_const_zero,scale] <;> positivity
  · refine ⟨?_,fun i => loss_on one supp (del.blocks i),fun p => loss_on one supp (del.sides p)⟩
    intro y
    apply loss_on one supp
    have sub : Y ∩ regionNeighbors G P Q y ⊆ Y ∩ ((G.padHost P Q).view univ).neighborFinset y :=
      fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (del.neighbors y)

theorem region_size (reg : ∀ x, (G.padHost P Q).deg x = d) (y) :
    (regionNeighbors G P Q y).card ≤ d :=
  (card_filter_le _ _).trans ((Nat.le_add_right _ _).trans
    (((G.padHost P Q).neighbor_load y).trans_eq (reg y)))

theorem InitialCosts.union (c : InitialCosts G P Q l) (i : I) :
    ∑ x ∈ padSide (G.padEmbed P N d) (i,true) ∪ padSide (G.padEmbed P N d) (i,false),
      (l x : ℝ) ≤ 2003 * N * scale d := by
  rw [← padSet_union (G.padEmbed P N d) i]
  exact c.block i

private theorem err_small (dp : 0 < d) : err d ≤ d := by
  have one : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from dp)
  simpa only [err,Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le one (show (3:ℝ)/4 ≤ 1 by norm_num)

variable {θ θ₁ γ η : ℝ} {X : K → Finset (G.PadVertex P N d)}
    (bounds : Bounds q d N θ θ₁ γ η (regionNeighbors G P Q) (padSet (G.padEmbed P N d)) X
      (fun i => P.opposite i ≠ i))

include bounds

theorem q_block (es : η ≤ 1) (dp : 0 < d) (i : I) :
    ∑ x ∈ padSet (G.padEmbed P N d) i, (q x : ℝ) ≤ 7*((N:ℝ)+2)*d := by
  by_cases hi : P.opposite i ≠ i
  · have cap := bounds.paired_pad i hi
    have small := mul_le_mul_of_nonneg_right es (Nat.cast_nonneg (α := ℝ) d)
    have nn : 0 ≤ (N:ℝ)*d := by positivity
    linarith only [cap,small,nn,err_small dp,Nat.cast_nonneg (α := ℝ) d]
  · exact bounds.ordinary i hi

theorem q_side (es : η ≤ 1) (dp : 0 < d) (p : I × Bool) :
    ∑ x ∈ padSide (G.padEmbed P N d) p, (q x : ℝ) ≤ 7*((N:ℝ)+2)*d :=
  (sum_le_sum_of_subset_of_nonneg (padSide_sub (G.padEmbed P N d) p)
    (fun _ _ _ => Nat.cast_nonneg _)).trans (q_block G P Q bounds es dp p.1)

theorem q_paired (i : I) (hi : P.opposite i ≠ i) :
    ∑ x ∈ padSide (G.padEmbed P N d) (i,true) ∪ padSide (G.padEmbed P N d) (i,false),
      (q x : ℝ) ≤ 6*η*d + err d := by
  rw [← padSet_union (G.padEmbed P N d) i]
  exact bounds.paired_pad i hi

theorem q_pair (i : I) (hi : P.opposite i ≠ i) :
    ∑ x ∈ padSet (G.padEmbed P N d) i ∪ padSet (G.padEmbed P N d) (P.opposite i),
      (q x : ℝ) ≤ 12*η*d + 2*err d := by
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm hi
  have dis : Disjoint (padSet (G.padEmbed P N d) i) (padSet (G.padEmbed P N d) (P.opposite i)) :=
    disjoint_left.mpr fun x hx hy => hi (Option.some.inj
      (((block_pad G P x _).mp hy).symm.trans ((block_pad G P x _).mp hx)))
  rw [sum_union dis]
  linarith only [bounds.paired_pad i hi,bounds.paired_pad (P.opposite i) other]

end
end MultiTotal.Stage
