import MultiSplit.Plan

/-!
The high exterior vertices of Proposition 14.3. We choose a home
among the at most 4μ cores witnessing that the vertex is high.
The whole contribution to that core pays for the size of its
assigned set. Only the larger of the two shores is needed for
the reserve.
-/

namespace MultiTotal.Division

open Finset
open scoped Classical
noncomputable section

variable {V I : Type}

def high (X : Finset V) (a : V → I → Bool → ℕ) (D μ : ℕ) :=
  X.filter fun x => ∃ J : Finset I, J.card ≤ 4*μ ∧
    0.75*(D:ℝ) ≤ ∑ i ∈ J, ((a x i true:ℝ) + a x i false)

section Fibers

variable {H : Finset V} (home : ↥H → I)

def homeVertices (i : I) := H.filter fun x => ∃ hx : x ∈ H, home ⟨x,hx⟩ = i

theorem mem_homeVertices (i : I) (x : V) :
    x ∈ homeVertices home i ↔ ∃ hx : x ∈ H, home ⟨x,hx⟩ = i := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨hx,eq⟩
  exact mem_filter.mpr ⟨hx,hx,eq⟩

theorem homeVertices_disjoint : Pairwise fun i j => Disjoint (homeVertices home i)
    (homeVertices home j) := by
  intro i j ne
  refine disjoint_left.mpr ?_
  intro x hi hj
  obtain ⟨hx,a⟩ := (mem_homeVertices home i x).mp hi
  obtain ⟨_,b⟩ := (mem_homeVertices home j x).mp hj
  exact ne (a.symm.trans b)

theorem homeVertices_cover [Fintype I] [DecidableEq V] :
    univ.biUnion (homeVertices home) = H := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hx
    obtain ⟨hit,_⟩ := (mem_homeVertices home i x).mp mem
    exact hit
  · intro hx
    exact mem_biUnion.mpr ⟨home ⟨x,hx⟩,mem_univ _,(mem_homeVertices home _ x).mpr ⟨hx,rfl⟩⟩

end Fibers

variable (X : Finset V) (a : V → I → Bool → ℕ) (D μ : ℕ)

theorem high_sub : high X a D μ ⊆ X := filter_subset _ _

theorem low_links (x : V) (hx : x ∈ X) (low : x ∉ high X a D μ)
    (J : Finset I) (small : J.card ≤ 4*μ) :
    (∑ i ∈ J, ((a x i true:ℝ) + a x i false)) < 0.75*D :=
  lt_of_not_ge fun h => low (mem_filter.mpr ⟨hx,J,small,h⟩)

private theorem pick_home (dp : 0 < D) (mp : 0 < μ) (x : ↥(high X a D μ)) :
    ∃ (i : I) (b : Bool), 3*(D:ℝ)/(16*μ) ≤ (a x.val i true:ℝ) + a x.val i false ∧
      3*(D:ℝ)/(32*μ) ≤ a x.val i b := by
  obtain ⟨_,J,few,many⟩ := mem_filter.mp x.property
  have pos : J.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at many
    linarith only [many,Nat.cast_pos (α := ℝ) |>.mpr dp]
  let f (i : I) := (a x.val i true:ℝ) + a x.val i false
  obtain ⟨i,_,best⟩ := J.exists_max_image f pos
  have bound : 0.75*(D:ℝ) ≤ 4*μ*f i := by
    calc
      _ ≤ ∑ j ∈ J, f j := many
      _ ≤ ∑ _j ∈ J, f i := sum_le_sum best
      _ = J.card * f i := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by unfold f; positivity)
  obtain ⟨b,_,maximal⟩ := (univ : Finset Bool).exists_max_image
    (fun s => (a x.val i s:ℝ)) univ_nonempty
  have twice : f i ≤ 2 * (a x.val i b:ℝ) := by
    rw [two_mul]
    exact add_le_add (maximal true (mem_univ _)) (maximal false (mem_univ _))
  refine ⟨i,b,?_,?_⟩
  · change 3*(D:ℝ)/(16*μ) ≤ f i
    rw [div_le_iff₀ (by positivity)]
    linarith only [bound]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [bound,mul_le_mul_of_nonneg_left twice (Nat.cast_nonneg (α := ℝ) μ)]

theorem assign_home {η : ℝ} (dp : 0 < D) (mp : 0 < μ)
    (total : ∀ i, (∑ x ∈ X, ((a x i true:ℝ) + a x i false)) ≤ 2*η*D^2) :
    ∃ (home : ↥(high X a D μ) → I) (side : ↥(high X a D μ) → Bool),
      (∀ x, 3*(D:ℝ)/(16*μ) ≤ (a x.val (home x) true:ℝ) + a x.val (home x) false) ∧
      (∀ x, 3*(D:ℝ)/(32*μ) ≤ a x.val (home x) (side x)) ∧
      (∀ i, ((homeVertices home i).card:ℝ) ≤ 11*μ*η*D) ∧
      ∀ x ∈ X, x ∉ high X a D μ → ∀ J : Finset I, J.card ≤ 4*μ →
        (∑ i ∈ J, ((a x i true:ℝ) + a x i false)) < 0.75*D := by
  choose home side both shore using pick_home X a D μ dp mp
  refine ⟨home,side,both,shore,?_,low_links X a D μ⟩
  intro i
  have sub : homeVertices home i ⊆ X := (filter_subset _ _).trans (high_sub X a D μ)
  have pay : ((homeVertices home i).card:ℝ) * (3*D/(16*μ)) ≤ 2*η*D^2 := by
    calc
      _ = ∑ _x ∈ homeVertices home i, 3*(D:ℝ)/(16*μ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ homeVertices home i, ((a x i true:ℝ) + a x i false) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨mem,eq⟩ := (mem_homeVertices home i x).mp hx
        simpa only [eq] using both ⟨x,mem⟩
      _ ≤ ∑ x ∈ X, ((a x i true:ℝ) + a x i false) :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
      _ ≤ _ := total i
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at pay
  have sharp : 3*((homeVertices home i).card:ℝ) ≤ 32*μ*η*D := by
    apply (mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr dp)).mp
    linarith only [pay]
  linarith only [sharp,Nat.cast_nonneg (α := ℝ) (homeVertices home i).card]

end
end MultiTotal.Division
