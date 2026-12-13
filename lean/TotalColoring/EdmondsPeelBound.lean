import TotalColoring.EdmondsData
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Tauto

/-! The maximum amount removable along a supported perfect matching. -/

namespace TotalColoring.Edmonds.Peeling

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {l r : E → V} {w : E → ℝ} {M : Finset E}

private theorem interior (hm : Perfect l r w M) {S : Finset V}
    (many : 1 < (M ∩ cross l r S).card) :
    1 < S.card ∧ S.card + 1 < Fintype.card V := by
  have large (T : Finset V) (big : 1 < (M ∩ cross l r T).card) : 1 < T.card := by
    by_contra! h
    rcases (show T.card = 0 ∨ T.card = 1 by omega) with z | one
    · obtain rfl := card_eq_zero.mp z
      have empty : cross l r (∅ : Finset V) = ∅ := by ext e; simp
      simp [empty] at big
    · obtain ⟨v, rfl⟩ := card_eq_one.mp one
      rw [hm.2 v] at big
      omega
  have comp : cross l r Sᶜ = cross l r S := by
    ext e
    simp only [mem_cross, mem_compl]
    tauto
  have p := large Sᶜ (by rw [comp]; exact many)
  rw [card_compl] at p
  exact ⟨large S many, by omega⟩

structure Bound (l r : E → V) (w : E → ℝ) (M : Finset E) (a : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ 1
  edge : ∀ e ∈ M, a ≤ w e
  cut : ∀ S : Finset V, Odd S.card →
    a * (((M ∩ cross l r S).card : ℝ) - 1) ≤ wt w (cross l r S) - 1
  hit : a = 1 ∨ (∃ e ∈ M, w e = a) ∨ ∃ S : Finset V,
    Odd S.card ∧ 1 < S.card ∧ S.card + 1 < Fintype.card V ∧
    a * (((M ∩ cross l r S).card : ℝ) - 1) = wt w (cross l r S) - 1

theorem limit (h : Feasible l r w)
    (loose : ∀ S : Finset V, Odd S.card → 1 < S.card → S.card + 1 < Fintype.card V →
      1 < wt w (cross l r S)) (hm : Perfect l r w M) :
    ∃ a : ℝ, Bound l r w M a := by
  let active := univ.filter fun S : Finset V => Odd S.card ∧ 1 < (M ∩ cross l r S).card
  let fee (S : Finset V) := (wt w (cross l r S) - 1) / (((M ∩ cross l r S).card : ℝ) - 1)
  let costs := insert (1 : ℝ) (M.image w ∪ active.image fee)
  have one : (1 : ℝ) ∈ costs := mem_insert_self _ _
  let a := costs.min' ⟨1, one⟩
  have mem : a ∈ costs := min'_mem _ _
  have le (z : ℝ) (hz : z ∈ costs) : a ≤ z := min'_le _ z hz
  have den (S : Finset V) (many : 1 < (M ∩ cross l r S).card) :
      0 < ((M ∩ cross l r S).card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast many)
  have pos : 0 < a := by
    rcases mem_insert.mp mem with eq | rest
    · rw [eq]; exact zero_lt_one
    rcases mem_union.mp rest with edge | cut
    · obtain ⟨e, he, eq⟩ := mem_image.mp edge
      exact (hm.1 e he).trans_eq eq
    · obtain ⟨S, hS, eq⟩ := mem_image.mp cut
      obtain ⟨_, odd, big⟩ := mem_filter.mp hS
      obtain ⟨u, v⟩ := interior hm big
      exact (div_pos (sub_pos.mpr (loose S odd u v)) (den S big)).trans_eq eq
  refine ⟨a, pos, le _ one, ?_, ?_, ?_⟩
  · intro e he
    exact le _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem w he)))
  · intro S odd
    by_cases big : 1 < (M ∩ cross l r S).card
    · have hS : S ∈ active := mem_filter.mpr ⟨mem_univ _, odd, big⟩
      have ha : a ≤ fee S :=
        le _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem fee hS)))
      exact (le_div_iff₀ (den S big)).mp ha
    · have small : ((M ∩ cross l r S).card : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt big
      exact (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr small)).trans
        (sub_nonneg.mpr (h.cut S odd))
  · rcases mem_insert.mp mem with eq | rest
    · exact Or.inl eq
    rcases mem_union.mp rest with edge | cut
    · exact Or.inr (Or.inl (mem_image.mp edge))
    · obtain ⟨S, hS, eq⟩ := mem_image.mp cut
      obtain ⟨_, odd, big⟩ := mem_filter.mp hS
      obtain ⟨u, v⟩ := interior hm big
      exact Or.inr (Or.inr ⟨S, odd, u, v, (eq_div_iff (den S big).ne').mp eq.symm⟩)

end
end TotalColoring.Edmonds.Peeling
