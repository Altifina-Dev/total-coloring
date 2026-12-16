import MultiBalance.Regional
import MultiBalance.StripPainting

/-!
The names in D are the actual edges in the fixed union of the
early matchings. All other names are auxiliary pairs. Recoloring
preserves the incidence total on D. In each color, auxiliary pairs
contribute an even coverage at an ordinary core and equal coverage
on the two sides of a bipartite core.
-/

namespace MultiTotal.GroupBalance

open Finset Graph
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {r : ℕ} (A B : G.Painting (Fin r))

def count (S : Finset V) (D : Finset E) (i : Fin r) : ℕ :=
  ∑ x ∈ S, ((G.star D x).filter fun e => A.color e = i).card

theorem count_sum (S : Finset V) (D : Finset E) :
    (∑ i, count A S D i) = ∑ x ∈ S, (G.star D x).card := by
  unfold count
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [card_filter]
  rw [sum_comm]
  simp

theorem count_total (S : Finset V) (D : Finset E) :
    (∑ i, count A S D i) = ∑ i, count B S D i :=
  (count_sum A S D).trans (count_sum B S D).symm

private theorem by_edges (S : Finset V) (D : Finset E) (i : Fin r) :
    count A S D i = ∑ e ∈ D.filter (fun e => A.color e = i),
      ((if G.a e ∈ S then 1 else 0) + (if G.b e ∈ S then 1 else 0)) := by
  rw [← G.sum_inc]
  refine sum_congr rfl fun x _ => congrArg card ?_
  ext e
  simp only [mem_filter,G.mem_star]
  tauto

variable [Fintype E]

theorem count_all (S : Finset V) (i : Fin r) :
    count A S univ i = A.coverage S i := by
  unfold count Painting.coverage
  conv_rhs => rw [card_filter]
  refine sum_congr rfl fun x _ => ?_
  split
  next hit =>
    obtain ⟨e,inc,col⟩ := hit
    refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr
      ⟨e,mem_filter.mpr ⟨G.mem_star.mpr ⟨mem_univ _,inc⟩,col⟩⟩)
    intro f hf g hg
    obtain ⟨sf,cf⟩ := mem_filter.mp hf
    obtain ⟨sg,cg⟩ := mem_filter.mp hg
    exact A.proper (G.mem_star.mp sf).2 (G.mem_star.mp sg).2 (cf.trans cg.symm)
  next miss =>
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro e he
    obtain ⟨star,col⟩ := mem_filter.mp he
    exact miss ⟨e,(G.mem_star.mp star).2,col⟩

theorem count_split [DecidableEq E] (S : Finset V) (D : Finset E) (i : Fin r) :
    A.coverage S i = count A S D i + count A S (univ \ D) i := by
  rw [← count_all]
  unfold count
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have total : G.star D x ∪ G.star (univ \ D) x = G.star univ x := by
    unfold Graph.star
    rw [← filter_union,union_comm,sdiff_union_of_subset (subset_univ D)]
  rw [← total,filter_union]
  refine card_union_of_disjoint (disjoint_left.mpr ?_)
  intro e he he'
  exact (mem_sdiff.mp (G.mem_star.mp (mem_filter.mp he').1).1).2
    (G.mem_star.mp (mem_filter.mp he).1).1

theorem count_le (S : Finset V) (D : Finset E) (i : Fin r) :
    count A S D i ≤ A.coverage S i := by
  rw [count_split A S D]
  exact Nat.le_add_right _ _

theorem count_even (S : Finset V) (D : Finset E)
    (aux : ∀ e ∉ D, G.a e ∈ S ↔ G.b e ∈ S) (i : Fin r) :
    ∃ t : ℕ, A.coverage S i = count A S D i + 2*t := by
  let T := (univ \ D).filter (fun e => A.color e = i)
  refine ⟨∑ e ∈ T, if G.a e ∈ S then 1 else 0,?_⟩
  rw [count_split A S D]
  apply congrArg (count A S D i + ·)
  rw [by_edges,mul_sum]
  refine sum_congr rfl fun e he => ?_
  simp only [two_mul,aux e (mem_sdiff.mp (mem_filter.mp he).1).2]

theorem count_pair [DecidableEq V] (L R : Finset V) (D : Finset E)
    (opp : ∀ e ∉ D, (G.a e ∈ L ∧ G.b e ∈ R) ∨ (G.a e ∈ R ∧ G.b e ∈ L) ∨
      (G.a e ∉ L ∪ R ∧ G.b e ∉ L ∪ R)) (sep : Disjoint L R) (i : Fin r) :
    ∃ t : ℕ, A.coverage L i = count A L D i + t ∧ A.coverage R i = count A R D i + t := by
  refine ⟨count A R (univ \ D) i,?_,count_split A R D i⟩
  rw [count_split A L D]
  apply congrArg (count A L D i + ·)
  rw [by_edges,by_edges]
  refine sum_congr rfl fun e he => ?_
  rcases opp e (mem_sdiff.mp (mem_filter.mp he).1).2 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · simp [a,b,disjoint_left.mp sep a,disjoint_left.mp sep.symm b]
  · simp [a,b,disjoint_left.mp sep.symm a,disjoint_left.mp sep b]
  · simp only [mem_union,not_or] at a b
    simp [a.1,a.2,b.1,b.2]

end
end MultiTotal.GroupBalance
