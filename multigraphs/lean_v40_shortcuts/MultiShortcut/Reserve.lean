import MultiShortcut.Clique
import MultiShortcut.Numbers

/-! The shortcut reserve depends only on the reserve, before
any matching is chosen. It has no diagonal at an ordinary core. -/

namespace MultiTotal.Shortcut

open Finset Matrix TotalColoring.StoppedWalk Walk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (A B : I → Finset V) (S : Finset V) (R : Matrix V V ℝ)

def extra (A B : I → Finset V) (b : V → ℝ) := short A B b + clique A B b 0

def reserve := R + extra A B (remain R)

omit [Fintype V] [DecidableEq V] in
theorem extra_nonneg (b : V → ℝ) (nn : ∀ x, 0 ≤ b x) (x y : V) :
    0 ≤ extra A B b x y :=
  add_nonneg (short_nonneg A B b nn x y)
    (clique_nonneg A B b 0 nn (fun _ _ => sum_nonneg fun x _ => nn x) x y)

omit [Fintype V] [DecidableEq V] in
theorem extra_sym (b : V → ℝ) : (extra A B b)ᵀ = extra A B b := by
  rw [extra,transpose_add,short_sym,clique_sym]

omit [Fintype V] in
theorem extra_off (b : V → ℝ) {x : V} (out : ∀ i, x ∉ A i ∪ B i) (y : V) :
    extra A B b x y = 0 := by
  rw [extra,Matrix.add_apply,short_outside A B b out,clique_outside A B b 0 out,zero_add]

omit [Fintype V] in
theorem extra_single (b : V → ℝ) (z : Zones A B S) {i : I} (ord : B i = ∅)
    {x : V} (hx : x ∈ A i) (y : V) :
    extra A B b x y = clique A B b 0 x y := by
  rw [extra,Matrix.add_apply,short_left A B b z.ab z.dis hx]
  simp [ord]

omit [Fintype V] in
theorem extra_pair (b : V → ℝ) (z : Zones A B S) {i : I} (pair : (B i).Nonempty)
    {x : V} (hx : x ∈ A i ∪ B i) (y : V) :
    extra A B b x y = short A B b x y := by
  rw [extra,Matrix.add_apply,clique_paired A B b 0 z.dis pair hx,add_zero]

theorem reserve_live (z : Zones A B S) {x : V} (hx : x ∈ S) (y : V) :
    reserve A B R x y = R x y := by
  rw [reserve,Matrix.add_apply,extra_off A B _ (z.out x hx),add_zero]

theorem reserve_diag (z : Zones A B S) (x : V) : reserve A B R x x = R x x := by
  rw [reserve,extra,Matrix.add_apply,Matrix.add_apply,clique_diag,short_diag A B _ z.ab,
    add_zero,add_zero]

theorem completed (z : Zones A B S) (h : Kernel R) {δ : ℝ}
    (live : ∀ x ∈ S, 1-δ ≤ ∑ y, R x y)
    (pos : ∀ i, 0 < max (∑ x ∈ A i, remain R x) (∑ x ∈ B i, remain R x))
    (ordinary : ∀ i, B i = ∅ → 1 ≤ δ*(∑ x ∈ A i, remain R x))
    (gap : ∀ i, (B i).Nonempty →
      |(∑ x ∈ A i, remain R x) - (∑ x ∈ B i, remain R x)| ≤
        δ * max (∑ x ∈ A i, remain R x) (∑ x ∈ B i, remain R x)) :
    Kernel (reserve A B R) ∧ ∀ x, 1-δ ≤ ∑ y, reserve A B R x y := by
  have bn (x : V) : 0 ≤ remain R x := sub_nonneg.mpr (h.row x)
  have bu (x : V) : remain R x ≤ 1 :=
    sub_le_self _ (sum_nonneg fun y _ => h.nn x y)
  have both (x : V) :
      1-δ ≤ ∑ y, reserve A B R x y ∧ (∑ y, reserve A B R x y) ≤ 1 := by
    by_cases hx : x ∈ S
    · simp only [reserve_live A B S R z hx]
      exact ⟨live x hx,h.row x⟩
    obtain ⟨i,hi⟩ := z.cover x hx
    have eq : ∑ y, R x y = 1 - remain R x := by simp [remain]
    simp only [reserve,Matrix.add_apply,sum_add_distrib,eq]
    rcases (B i).eq_empty_or_nonempty with ord | pair
    · have a : x ∈ A i := by simpa only [ord,union_empty] using hi
      have wp := pos i
      rw [ord,sum_empty,max_eq_left (sum_nonneg fun y _ => bn y)] at wp
      simp only [extra_single A B S _ z ord a,clique_row A B _ 0 z.dis ord a,sub_zero]
      exact ordinary_row wp (ordinary i ord) (bn x) (bu x)
    simp only [extra_pair A B S _ z pair hi]
    rcases mem_union.mp hi with a | b
    · rw [short_row_left A B _ z.ab z.dis a]
      exact row_fraction (pos i) (gap i pair) (bn x) (bu x)
    · rw [short_row_right A B _ z.ab z.dis b]
      exact row_fraction_rev (pos i) (gap i pair) (bn x) (bu x)
  exact ⟨⟨fun x y => add_nonneg (h.nn x y) (extra_nonneg A B _ bn x y),
    by rw [reserve,transpose_add,h.sym,extra_sym],fun x => (both x).2⟩,fun x => (both x).1⟩

end
end MultiTotal.Shortcut
