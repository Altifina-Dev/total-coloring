import MultiFactors.Compare

/-! A high vertex contributes to the degree sum on its home group.
The cut of a union of cells is at most the sum of all representative
degrees and the regular degrees of the assigned high vertices. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
    {T : Frame P C} {j : ℕ} {b η : ℝ}

omit [Fintype E] in
theorem assigned_incidence (T : Frame P C) (i : J) :
    (∑ x ∈ assigned P i, (P.count T.A (.group x i):ℝ)) ≤
      ∑ y ∈ (T.layer T.A T.D).B i, ((G.star T.A y).card:ℝ) := by
  let B := (T.layer T.A T.D).B i
  have one (x : V) (hx : x ∈ assigned P i) :
      (P.count T.A (.group x i):ℝ) ≤ links G T.A x B := by
    rw [← T.home_count (F := T.A) (k := T.D) i hx,links_star]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro e he
    obtain ⟨hit,_,out,cell⟩ := mem_filter.mp he
    obtain ⟨real,inc⟩ := G.mem_star.mp hit
    simp only [mem_filter]
    exact ⟨G.mem_star.mpr ⟨(mem_filter.mp real).1,inc⟩,
      (T.mem_B i _).mpr ⟨out,cell.trans (mem_filter.mp hx).2⟩⟩
  calc
    _ ≤ ∑ x ∈ assigned P i, links G T.A x B := sum_le_sum one
    _ = ∑ y ∈ B, links G T.A y (assigned P i) :=
      (G.spanning T.A).sum_edgeTo_comm (assigned P i) B
    _ ≤ _ := sum_le_sum fun y _ => links_degree G T.A y (assigned P i)

theorem Ground.assigned_bound (o : T.Ground j b η)
    (load : ∀ i, (∑ x ∈ (T.layer T.A T.D).B i, ((G.star T.A x).card:ℝ)) ≤ 2*η*T.D^2)
    (i : J) : ((assigned P i).card:ℝ) ≤ 11*T.μ*η*T.D := by
  have many := sum_le_sum (o.home i)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at many
  have cost := mul_le_mul_of_nonneg_left ((assigned_incidence T i).trans (load i))
    (by positivity : 0 ≤ 16*(T.μ:ℝ))
  have nn : 0 ≤ T.μ*η*(T.D:ℝ)^2 := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) o.eta) (sq_nonneg _)
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr o.dp)).mp
  linarith only [many,cost,nn]

theorem Ground.high_cells (o : T.Ground j b η)
    (high : ∀ i, ((assigned P i).card:ℝ) ≤ 11*T.μ*η*T.D)
    (I : Finset J) (few : I.card ≤ j) :
    (((T.cells T.A T.D).high I).card:ℝ) ≤ 11*(j:ℝ)*T.μ*η*T.D := by
  have en := o.eta
  change ((I.biUnion (assigned P)).card:ℝ) ≤ _
  calc
    _ ≤ ((∑ i ∈ I, (assigned P i).card:ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _i ∈ I, 11*(T.μ:ℝ)*η*T.D := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun i _ => high i
    _ ≤ (j:ℝ) * (11*T.μ*η*T.D) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (by positivity)
    _ = _ := by ring

theorem Ground.cap_cells (o : T.Ground j b η)
    (high : ∀ i, ((assigned P i).card:ℝ) ≤ 11*T.μ*η*T.D)
    (load : ∀ i, (∑ x ∈ (T.layer T.A T.D).B i, ((G.star T.A x).card:ℝ)) ≤ 2*η*T.D^2)
    (I : Finset J) (few : I.card ≤ j) :
    cut G T.A ((T.cells T.A T.D).U I) / T.D ≤ 13*(j:ℝ)*T.μ*η*T.D := by
  let L := T.layer T.A T.D
  let Z := T.cells T.A T.D
  have en := o.eta
  have pair : (I : Set J).PairwiseDisjoint L.B := by
    intro i _ l _ ne
    exact disjoint_left.mpr fun x hi hl => ne
      ((T.groups (F := T.A) (k := T.D)).unique i l x hi hl)
  have total : (∑ x ∈ L.reps I, ((G.star T.A x).card:ℝ)) ≤ (j:ℝ) * (2*η*T.D^2) := by
    rw [reps,sum_biUnion pair]
    refine (sum_le_sum (fun i _ => load i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (by positivity)
  have sub : Z.high I ⊆ P.W := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  have dis : Disjoint (L.reps I) (Z.high I) := by
    refine disjoint_left.mpr ?_
    intro x hx wx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact ((T.mem_B i x).mp hi).1 (sub wx)
  have degrees : (∑ x ∈ Z.high I, ((G.star T.A x).card:ℝ)) = (Z.high I).card * (T.D:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => Nat.cast_inj.mpr (o.regular x (mem_union_right _ (sub hx)))
  have many := mul_le_mul_of_nonneg_right (o.high_cells high I few) (Nat.cast_nonneg (α := ℝ) T.D)
  have mp : (1:ℝ) ≤ T.μ := by exact_mod_cast o.mp
  have scale := mul_le_mul_of_nonneg_left mp (by positivity : 0 ≤ (j:ℝ)*(2*η*T.D^2))
  rw [div_le_iff₀ (Nat.cast_pos.mpr o.dp),cut_eq]
  refine (sub_le_self _ (sum_nonneg fun x _ => links_nonneg G T.A x _)).trans ?_
  rw [Cells.U,sum_union dis,degrees]
  linarith only [total,many,scale]

theorem Ground.original_high (o : T.Ground j b η)
    (high : ∀ i, ((assigned P i).card:ℝ) ≤ 11*T.μ*η*T.D)
    (room : 11*(j:ℝ)*T.μ*η*T.D ≤ T.h) :
    ∀ I X, Region (T.copies T.A T.D) I X → (((T.cells T.A T.D).high I).card:ℝ) ≤ T.h :=
  fun I _ r => (o.high_cells high I (r.few.trans o.many)).trans room

theorem Ground.original_cap (o : T.Ground j b η)
    (high : ∀ i, ((assigned P i).card:ℝ) ≤ 11*T.μ*η*T.D)
    (load : ∀ i, (∑ x ∈ (T.layer T.A T.D).B i, ((G.star T.A x).card:ℝ)) ≤ 2*η*T.D^2)
    (room : 13*(j:ℝ)*T.μ*η*T.D ≤ T.cap) :
    ∀ I X, Region (T.copies T.A T.D) I X → cut G T.A ((T.cells T.A T.D).U I)/T.D ≤ T.cap :=
  fun I _ r => (o.cap_cells high load I (r.few.trans o.many)).trans room

end MultiTotal.Division.Frame
