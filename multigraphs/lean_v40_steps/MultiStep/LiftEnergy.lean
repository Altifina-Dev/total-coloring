import MultiStep.Lift
import MultiWalk.Flow

/-!
## Energy tests on the active vertices

A power applied to the indicator of an embedded set vanishes at all
inactive vertices. At time zero this follows from the support of the
indicator itself. Thus the squared norms agree for every exponent.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (Q : Matrix V V ℝ)

theorem liftKernel_normSq (n : ℕ) (X : Finset V) :
    normSq ((liftKernel f Q ^ n) *ᵥ fun y => if y ∈ X.map f then 1 else 0) =
      normSq ((Q ^ n) *ᵥ fun y => if y ∈ X then 1 else 0) := by
  have off (x : W) (hx : x ∉ univ.map f) (y : V) :
      (liftKernel f Q ^ n) x (f y) = 0 := by
    cases n with
    | zero =>
      have ne : x ≠ f y := fun eq => hx (mem_map.mpr ⟨y, mem_univ _, eq.symm⟩)
      simp [ne]
    | succ k =>
      apply liftKernel_pow_zero_left f Q (Nat.succ_pos k) _ (f y)
      rintro ⟨z, rfl⟩
      exact hx (mem_map.mpr ⟨z, mem_univ _, rfl⟩)
  simp only [normSq, mulVec, dotProduct, mul_ite, mul_one, mul_zero,
    sum_ite_mem, univ_inter, sum_map]
  calc
    _ = ∑ x ∈ univ.map f, (∑ y ∈ X, (liftKernel f Q ^ n) x (f y)) ^ 2 := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro x _ hx
      simp [off x hx]
    _ = _ := by simp only [sum_map, liftKernel_pow]

variable {Q} {T : Finset V} {h d : ℕ} {g γ l : ℝ}

theorem liftKernel_energy (e : Energy (liftKernel f Q) (T.map f) h d g γ l) :
    Energy Q T h d g γ l := by
  intro X hx
  have est := e (X.map f) (map_subset_map.mpr hx)
  have first := liftKernel_normSq f Q 1 X
  simp only [pow_one] at first
  rw [first, liftKernel_normSq, card_map] at est
  exact est

theorem liftKernel_energy_iff :
    Energy (liftKernel f Q) (T.map f) h d g γ l ↔ Energy Q T h d g γ l := by
  refine ⟨liftKernel_energy f, ?_⟩
  intro e Y hy
  let X := T.filter fun x => f x ∈ Y
  have eq : Y = X.map f := by
    ext y
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_map.mp (hy h)
      exact mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩, rfl⟩
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hx).2
  have first := liftKernel_normSq f Q 1 X
  simp only [pow_one] at first
  rw [eq, first, liftKernel_normSq, card_map]
  exact e X (filter_subset _ _)

end MultiTotal.Walk
