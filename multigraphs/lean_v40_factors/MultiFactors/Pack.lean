import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assign vertices of a grouped core to representatives one shore
at a time. The weight records all boundary incidences, including
parallel names. Only adjacency in the simple support forbids a
shared representative. -/

namespace MultiTotal.Division

open Finset
open scoped Classical

variable {V : Type} {b g u : ℝ} {r : ℕ}

private theorem few_neighbors (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V}
    (live : S.Nonempty) (edges : (∑ x ∈ S, ((S.filter (H.Adj x)).card:ℝ)) ≤ g) :
    ∃ x ∈ S, ((S.filter (H.Adj x)).card:ℝ) ≤ Real.sqrt g := by
  obtain ⟨x,hx,least⟩ := exists_min_image S (fun x => (S.filter (H.Adj x)).card) live
  refine ⟨x,hx,Real.le_sqrt_of_sq_le ?_⟩
  rw [sq]
  calc
    _ ≤ (S.card:ℝ) * (S.filter (H.Adj x)).card :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)
    _ = ∑ _y ∈ S, ((S.filter (H.Adj x)).card:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (sum_le_sum (fun y hy => Nat.cast_le.mpr (least y hy))).trans edges

private theorem available (A D : Finset V) (w : V → ℝ) (f : V → Fin r)
    (up : 0 < u) (nn : ∀ x ∈ A, 0 ≤ w x) (total : ∑ x ∈ A, w x ≤ b)
    (few : (D.card:ℝ) ≤ Real.sqrt g)
    (room : Real.sqrt g + b/(6*u) < (r:ℝ)) :
    ∃ i : Fin r, (∑ x ∈ A.filter (fun x => f x = i), w x) ≤ 6*u ∧
      ∀ y ∈ D, f y ≠ i := by
  let load (i : Fin r) := ∑ x ∈ A.filter (fun x => f x = i), w x
  let heavy := univ.filter fun i => 6*u < load i
  have count : (heavy.card:ℝ) ≤ b/(6*u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = ∑ _i ∈ heavy, 6*u := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ heavy, load i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, load i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => sum_nonneg fun x hx => nn x (mem_filter.mp hx).1
      _ ≤ b := by unfold load; rw [sum_fiberwise]; exact total
  have size : ((D.image f ∪ heavy).card:ℝ) < r := by
    refine lt_of_le_of_lt (le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_) room
    rw [Nat.cast_add]
    exact add_le_add ((Nat.cast_le.mpr card_image_le).trans few) count
  have miss : ¬ (univ : Finset (Fin r)) ⊆ D.image f ∪ heavy := by
    intro inc
    have le := card_le_card inc
    rw [card_univ,Fintype.card_fin] at le
    exact size.not_ge (Nat.cast_le.mpr le)
  obtain ⟨i,_,out⟩ := not_subset.mp miss
  refine ⟨i,le_of_not_gt (fun h => out (mem_union_right _
    (mem_filter.mpr ⟨mem_univ _,h⟩))),?_⟩
  exact fun y hy eq => out (mem_union_left _ (mem_image.mpr ⟨y,hy,eq⟩))

variable [DecidableEq V]

private theorem pack_update {S : Finset V} {x : V} (hx : x ∈ S)
    (w : V → ℝ) (f : V → Fin r) (i j : Fin r) :
    (∑ y ∈ S.filter (fun y => Function.update f x i y = j), w y) =
      (if i = j then w x else 0) + ∑ y ∈ (S.erase x).filter (fun y => f y = j), w y := by
  rw [sum_filter,sum_filter,← add_sum_erase S _ hx,Function.update_self]
  exact congrArg (_ + ·) (sum_congr rfl fun y hy => by
    rw [Function.update_of_ne (mem_erase.mp hy).1])

theorem pack_separate (S : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj] (w : V → ℝ)
    (bn : 0 ≤ b) (up : 0 < u) (wt : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 2*u)
    (total : ∑ x ∈ S, w x ≤ b) (edges : (∑ x ∈ S, ((S.filter (H.Adj x)).card:ℝ)) ≤ g)
    (room : Real.sqrt g + b/(6*u) < (r:ℝ)) :
    ∃ f : V → Fin r, (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → f x ≠ f y) ∧
      ∀ i, ∑ x ∈ S.filter (fun x => f x = i), w x ≤ 8*u := by
  have rp : 0 < r := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) room)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty | live
    · subst S
      exact ⟨fun _ => ⟨0,rp⟩,by simp,by intro i; simp only [filter_empty,sum_empty]; positivity⟩
    obtain ⟨x,hx,few⟩ := few_neighbors H live edges
    have sub := erase_subset x S
    have cost : ∑ y ∈ S.erase x, w y ≤ b :=
      (sum_le_sum_of_subset_of_nonneg sub fun y hy _ => (wt y hy).1).trans total
    have sparse : (∑ y ∈ S.erase x, (((S.erase x).filter (H.Adj y)).card:ℝ)) ≤ g := by
      refine le_trans (sum_le_sum (fun y _ =>
        Nat.cast_le.mpr (card_le_card (filter_subset_filter (H.Adj y) sub)))) ?_
      exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans edges
    obtain ⟨f,proper,load⟩ := ih (S.erase x) (erase_ssubset hx)
      (fun y hy => wt y (sub hy)) cost sparse
    obtain ⟨i,low,avoid⟩ := available (S.erase x) (S.filter (H.Adj x)) w f up
      (fun y hy => (wt y (sub hy)).1) cost few room
    refine ⟨Function.update f x i,?_,?_⟩
    · intro y hy z hz adj
      by_cases ye : y = x
      · subst y
        rw [Function.update_self,Function.update_of_ne adj.ne.symm]
        exact (avoid z (mem_filter.mpr ⟨hz,adj⟩)).symm
      by_cases ze : z = x
      · subst z
        rw [Function.update_of_ne ye,Function.update_self]
        exact avoid y (mem_filter.mpr ⟨hy,adj.symm⟩)
      rw [Function.update_of_ne ye,Function.update_of_ne ze]
      exact proper y (mem_erase.mpr ⟨ye,hy⟩) z (mem_erase.mpr ⟨ze,hz⟩) adj
    · intro j
      rw [pack_update hx]
      by_cases eq : i = j
      · subst j
        rw [ite_eq_left rfl]
        linarith only [low,(wt x hx).2]
      rw [ite_eq_right eq,zero_add]
      exact load j

theorem pack (S : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj] (w : V → ℝ)
    (bn : 0 ≤ b) (up : 0 < u) (wt : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 2*u)
    (total : ∑ x ∈ S, w x ≤ b) (edges : (∑ x ∈ S, ((S.filter (H.Adj x)).card:ℝ)) ≤ b)
    (room : Real.sqrt (2*b) + b/(6*u) < (r:ℝ)) :
    ∃ f : V → Fin r, (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → f x ≠ f y) ∧
      ∀ i, ∑ x ∈ S.filter (fun x => f x = i), w x ≤ 8*u :=
  pack_separate S H w bn up wt total (edges.trans (by linarith only [bn] : b ≤ 2*b)) room

theorem pack_ordinary (S : Finset V) (w : V → ℝ)
    (bn : 0 ≤ b) (up : 0 < u) (wt : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 2*u)
    (total : ∑ x ∈ S, w x ≤ b) (room : b/(6*u) < (r:ℝ)) :
    ∃ f : V → Fin r, ∀ i, ∑ x ∈ S.filter (fun x => f x = i), w x ≤ 8*u := by
  obtain ⟨f,_,load⟩ := pack_separate (g := 0) (r := r) S ⊥ w bn up wt total
    (by simp) (by simpa using room)
  exact ⟨f,load⟩

end MultiTotal.Division
