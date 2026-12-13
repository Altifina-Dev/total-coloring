import TotalColoring.FlowMinimum

/-! If a row uses a more heavily loaded column, it has exhausted
its capacity at every strictly lighter column. -/

namespace TotalColoring.Flow

open Finset
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

open scoped Classical

def shift (f : X → Y → ℝ) (x : X) (y z : Y) (a : ℝ) (i : X) (j : Y) :=
  f i j + if i = x then (if j = z then a else 0) - (if j = y then a else 0) else 0

variable {c f : X → Y → ℝ} {x : X} {y z : Y} {a : ℝ}

omit [Fintype X] in
theorem shift_rows (hf : f ∈ rows c) (ha : 0 ≤ a)
    (lo : a ≤ f x y) (hi : a ≤ c x z - f x z) (ne : y ≠ z) :
    shift f x y z a ∈ rows c := by
  have box (i : X) (j : Y) : 0 ≤ shift f x y z a i j ∧ shift f x y z a i j ≤ c i j := by
    have low : 0 ≤ f i j := hf.1.1 i j
    have high : f i j ≤ c i j := hf.1.2 i j
    by_cases h : i = x
    · subst i
      by_cases q : j = z
      · subst j
        simp only [shift, ite_true, ite_eq_right ne.symm]
        constructor <;> linarith
      by_cases p : j = y
      · subst j
        simp only [shift, ite_true, ite_eq_right ne]
        constructor <;> linarith
      simpa only [shift, ite_true, ite_eq_right q, ite_eq_right p, sub_zero, add_zero] using And.intro low high
    simpa only [shift, ite_eq_right h, add_zero] using And.intro low high
  refine ⟨⟨fun i j => (box i j).1,fun i j => (box i j).2⟩, ?_⟩
  intro i
  by_cases h : i = x
  · simp only [shift, ite_eq_left h, sum_add_distrib, sum_sub_distrib, hf.2 i]
    simp
  simp only [shift, ite_eq_right h, add_zero, hf.2 i]

omit [Fintype Y] in
theorem load_shift (f : X → Y → ℝ) (x : X) (y z : Y) (a : ℝ) (j : Y) :
    load (shift f x y z a) j =
      load f j + ((if j = z then a else 0) - (if j = y then a else 0)) := by
  simp [load, shift, sum_add_distrib]

theorem cheaper (f : X → Y → ℝ) (x : X) (ne : y ≠ z) (ha : 0 < a)
    (tiny : a < load f y - load f z) : cost (shift f x y z a) < cost f := by
  have eq (j : Y) : load (shift f x y z a) j ^ 2 = load f j ^ 2 +
      ((if j = z then 2*a*load f z + a^2 else 0) +
       (if j = y then a^2 - 2*a*load f y else 0)) := by
    rw [load_shift]
    by_cases h : j = z
    · subst j
      simp only [ite_true, ite_eq_right ne.symm]
      ring
    by_cases k : j = y
    · subst j
      simp only [ite_true, ite_eq_right ne]
      ring
    simp [h,k]
  simp only [cost, eq, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  linarith only [mul_pos ha (sub_pos.mpr tiny)]

theorem full (hf : f ∈ rows c) (opt : ∀ g ∈ rows c, cost f ≤ cost g)
    (used : 0 < f x y) (lt : load f z < load f y) : f x z = c x z := by
  by_contra h
  have room := sub_pos.mpr (lt_of_le_of_ne (hf.1.2 x z) h)
  let a := min (f x y) (min (c x z - f x z) ((load f y - load f z)/2))
  have pos : 0 < a := lt_min used (lt_min room (half_pos (sub_pos.mpr lt)))
  have tiny : a < load f y - load f z :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self (sub_pos.mpr lt))
  have ne : y ≠ z := fun e => lt.ne (congrArg (load f) e.symm)
  exact (cheaper f x ne pos tiny).not_ge (opt _ (shift_rows hf pos.le (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ne))

end
end TotalColoring.Flow
