import MultiType.Scale
import MultiTotal.Lists

/-! The palette tolerances depend on a type and the odd walk
length, never on a vertex, a graph, or its order. -/

namespace MultiTotal.Assemble

open Finset Slots
open scoped Classical
noncomputable section

def base : CoreScale := ⟨2,1/10,3,by decide,by norm_num,by decide,le_rfl⟩

def scale (j L : ℕ) (hj : 3 ≤ j) (odd : Odd L) (hl : 3 ≤ L) : CoreScale :=
  ⟨2,1/(j:ℝ),L,by decide,by
    have : 0 < j := by omega
    positivity,odd,hl⟩

def lengthScale (j L : ℕ) : CoreScale :=
  if h : 3 ≤ j ∧ Odd L ∧ 3 ≤ L then scale j L h.1 h.2.1 h.2.2 else base

structure Choices (a : ℝ) (q : ℕ → ℝ) : Prop where
  positive : 0 < a
  tiny : a ≤ 1/10000
  row : 10^9*a*((charge:ℝ)+10) ≤ 1
  first : 4*a ≤ base.tolerance theorem_2_4
  pos : ∀ i, 0 < q i
  small : ∀ i, q i ≤ 1/10
  later : ∀ j L, L ≤ j → 3*q j ≤ (lengthScale j L).tolerance theorem_2_4

theorem choices : ∃ (a : ℝ) (q : ℕ → ℝ), Choices a q := by
  let a := min (1/10000:ℝ) (min (1/(10^9*((charge:ℝ)+10))) (base.tolerance theorem_2_4/4))
  have pos := base.tolerance_pos theorem_2_4
  have ap : 0 < a := by unfold a; positivity
  have ha : a ≤ 1/10000 ∧ a ≤ 1/(10^9*((charge:ℝ)+10)) ∧ a ≤ base.tolerance theorem_2_4/4 :=
    ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have choose (j : ℕ) : ∃ u : ℝ, 0 < u ∧ u ≤ 1/10 ∧
      ∀ L ≤ j, 3*u ≤ (lengthScale j L).tolerance theorem_2_4 := by
    obtain ⟨k,_,least⟩ := exists_min_image (range (j+1))
      (fun L => (lengthScale j L).tolerance theorem_2_4) (⟨0,by simp⟩)
    let t := (lengthScale j k).tolerance theorem_2_4
    have tp : 0 < t := (lengthScale j k).tolerance_pos _
    refine ⟨min (1/10) (t/3),by positivity,min_le_left _ _,fun L hl => ?_⟩
    exact le_trans (by linarith only [min_le_right (1/10:ℝ) (t/3)] :
      3*min (1/10) (t/3) ≤ t) (least L (mem_range.mpr (by omega)))
  choose q qp qs tol using choose
  exact ⟨a,q,ap,ha.1,by linarith only [(le_div_iff₀ (by positivity)).mp ha.2.1],
    by linarith only [ha.2.2],qp,qs,tol⟩

structure Large (N J D : ℕ) (a z : ℝ) (q : ℕ → ℝ) : Prop where
  room : 4 ≤ a*D
  initial : (base.minOrder theorem_2_4:ℝ) ≤ 0.49*D
  order : ∀ j ≤ J, ∀ L ≤ j, ((lengthScale j L).minOrder theorem_2_4:ℝ) ≤ 0.49*D
  cost : ∀ j ≤ J, 4*(Typed.limit N (z^2)+2) ≤ q j*D

variable {a z : ℝ} {q : ℕ → ℝ} {N J D : ℕ}

theorem Choices.eventually (ch : Choices a q) (N J : ℕ) (z : ℝ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, Large N J D a z q := by
  let M (j : ℕ) := (range (j+1)).sup (fun L => (lengthScale j L).minOrder theorem_2_4)
  let F (j : ℕ) := max (3*M j) ⌈4*(Typed.limit N (z^2)+2)/q j⌉₊
  let B := max ⌈4/a⌉₊ (3*base.minOrder theorem_2_4)
  refine ⟨max B ((range (J+1)).sup F),fun D hd => ?_⟩
  obtain ⟨left,right⟩ := max_le_iff.mp hd
  have h (j : ℕ) (hj : j ≤ J) : F j ≤ D :=
    (le_sup (f := F) (mem_range.mpr (show j < J+1 by omega))).trans right
  have ord (m : ℕ) (hm : 3*m ≤ D) : (m:ℝ) ≤ 0.49*D := by
    have cast : 3*(m:ℝ) ≤ D := by exact_mod_cast hm
    linarith only [cast,Nat.cast_nonneg (α := ℝ) D]
  obtain ⟨price,low⟩ := max_le_iff.mp left
  refine ⟨(div_le_iff₀' ch.positive).mp (Nat.le_of_ceil_le price),ord _ low,?_,?_⟩
  · intro j hj L hl
    have le : (lengthScale j L).minOrder theorem_2_4 ≤ M j :=
      le_sup (f := fun l => (lengthScale j l).minOrder theorem_2_4)
        (mem_range.mpr (show L < j+1 by omega))
    exact ord _ ((Nat.mul_le_mul_left 3 le).trans (max_le_iff.mp (h j hj)).1)
  · intro j hj
    exact (div_le_iff₀' (ch.pos j)).mp (Nat.le_of_ceil_le (max_le_iff.mp (h j hj)).2)

end
end MultiTotal.Assemble
