import TotalColoring.KernelRoundSets

/-! Move the high exterior vertices to their home cores. Removed
vertices pay with outgoing rows of the cut. For added vertices,
charge the reverse edges from unchanged rows, avoiding any overlap. -/

namespace MultiTotal.Shortcut

open Finset TotalColoring.StoppedWalk
open scoped symmDiff

variable {V I : Type} [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}

private theorem change_cost (h : Kernel Q) (T Y : Finset V) {r : ℝ}
    (removed : ∀ x ∈ T \ Y, r ≤ ∑ y ∈ Tᶜ, Q x y)
    (added : ∀ x ∈ Y \ T, r ≤ ∑ y ∈ T \ (T \ Y), Q x y) :
    ((T ∆ Y).card:ℝ)*r ≤ cut Q T := by
  have first : ((T \ Y).card:ℝ)*r ≤ ∑ x ∈ T \ Y, ∑ y ∈ Tᶜ, Q x y := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum removed
  have second : ((Y \ T).card:ℝ)*r ≤ ∑ y ∈ T \ (T \ Y), ∑ x ∈ Tᶜ, Q y x := by
    have sub : Y \ T ⊆ Tᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum added).trans ?_
    rw [sum_comm (f := fun x y => Q x y)]
    refine sum_le_sum fun y _ => ?_
    calc
      _ = ∑ x ∈ Y \ T, Q y x := sum_congr rfl fun x _ => h.flip x y
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun x _ _ => h.nn y x
  have split : Disjoint (T \ Y) (Y \ T) := disjoint_sdiff.mono_left sdiff_subset
  rw [Finset.symmDiff_def,card_union_of_disjoint split,Nat.cast_add,add_mul,cut_sum]
  refine (add_le_add first second).trans ?_
  rw [← sum_union disjoint_sdiff]
  exact sum_le_sum_of_subset_of_nonneg (union_subset sdiff_subset sdiff_subset)
    fun x _ _ => sum_nonneg fun y _ => h.nn x y

theorem home_round (h : Kernel Q) (C : I → Finset V) (H : Finset V) (home : V → Option I)
    (assigned : ∀ x ∈ H, ∃ i, home x = some i) (sep : ∀ i, Disjoint H (C i))
    {μ : ℝ} (mp : 0 < μ)
    (heavy : ∀ x ∈ H, ∀ i, home x = some i → 7/(40*μ) ≤ ∑ y ∈ C i, Q x y)
    (T : Finset V) (whole : ∀ i, C i ⊆ T ∨ Disjoint (C i) T) :
    ∃ Y : Finset V, (∀ i, C i ⊆ Y ∨ Disjoint (C i) Y) ∧
      (∀ x ∉ H, x ∈ Y ↔ x ∈ T) ∧
      (∀ x ∈ H, ∀ i, home x = some i → (x ∈ Y ↔ C i ⊆ Y)) ∧
      ((T ∆ Y).card:ℝ) ≤ 6*μ*cut Q T ∧ cut Q Y ≤ (1+6*μ)*cut Q T := by
  classical
  let Y := univ.filter fun x =>
    (x ∈ H ∧ ∃ i, home x = some i ∧ C i ⊆ T) ∨ (x ∉ H ∧ x ∈ T)
  have out (x : V) (hx : x ∉ H) : x ∈ Y ↔ x ∈ T := by simp [Y,hx]
  have atCore (i : I) (x : V) (hx : x ∈ C i) : x ∈ Y ↔ x ∈ T :=
    out x (fun a => disjoint_left.mp (sep i) a hx)
  have same (i : I) : C i ⊆ Y ↔ C i ⊆ T :=
    ⟨fun sub x hx => (atCore i x hx).mp (sub hx),
      fun sub x hx => (atCore i x hx).mpr (sub hx)⟩
  have place (x : V) (hx : x ∈ H) (i : I) (hi : home x = some i) : x ∈ Y ↔ C i ⊆ T := by
    simp [Y,hx,hi]
  have price : ((T ∆ Y).card:ℝ)*(7/(40*μ)) ≤ cut Q T := by
    apply change_cost h
    · intro x hx
      obtain ⟨inT,off⟩ := mem_sdiff.mp hx
      have hh : x ∈ H := by_contra fun a => off ((out x a).mpr inT)
      obtain ⟨i,hi⟩ := assigned x hh
      have away := (whole i).resolve_left (fun sub => off ((place x hh i hi).mpr sub))
      have sub : C i ⊆ Tᶜ := fun _ hy => mem_compl.mpr (disjoint_left.mp away hy)
      exact (heavy x hh i hi).trans (sum_le_sum_of_subset_of_nonneg sub fun y _ _ => h.nn x y)
    · intro x hx
      obtain ⟨inY,off⟩ := mem_sdiff.mp hx
      have hh : x ∈ H := by_contra fun a => off ((out x a).mp inY)
      obtain ⟨i,hi⟩ := assigned x hh
      have sub := (place x hh i hi).mp inY
      have safe : C i ⊆ T \ (T \ Y) := by
        intro y hy
        exact mem_sdiff.mpr ⟨sub hy,fun hit => (mem_sdiff.mp hit).2 ((same i).mpr sub hy)⟩
      exact (heavy x hh i hi).trans (sum_le_sum_of_subset_of_nonneg safe fun y _ _ => h.nn x y)
  have changes : ((T ∆ Y).card:ℝ) ≤ 6*μ*cut Q T := by
    have nn : 0 ≤ cut Q T := by
      rw [← sum_cutRow]
      exact sum_nonneg fun x _ => h.cutRow_nonneg T x
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at price
    linarith only [price,mul_nonneg mp.le nn]
  refine ⟨Y,?_,out,fun x hx i hi => (place x hx i hi).trans (same i).symm,changes,?_⟩
  · intro i
    exact (whole i).imp (same i).mpr (fun away => disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp away hx ((atCore i x hx).mp hy))
  · exact (h.cut_change T Y).trans ((add_le_add le_rfl changes).trans_eq (by ring))

end MultiTotal.Shortcut
