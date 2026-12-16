import MultiMain.Imbalance
import MultiMain.StageDirected

/-! The erasure identities at a single regular vertex and on any
tested set. Representatives need no regularity assumption. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [eqE : DecidableEq E] {G : Graph V E}
    {A D : Finset E} {Q : V → Finset E} {m : V → ℕ} {d : ℕ}
    (h : Stage.Erasure G A D m d Q)

include h

theorem erased_subset : univ.biUnion Q ⊆ A ∩ D := by
  intro e he
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp he
  exact (G.mem_star.mp (h.eligible x hx)).1

theorem erased_regular {x : V} {t : ℕ} (reg : (G.star A x).card = t + m x) :
    (G.star (A \ univ.biUnion Q) x).card + (incoming G Q x \ Q x).card = t := by
  have total := Factor.star_sub G ((erased_subset h).trans inter_subset_left) x
  rw [← h.erased_star,reg,← add_assoc] at total
  exact Nat.add_right_cancel total

theorem erased_total (Y : Finset V) :
    (∑ x ∈ Y, ((G.star (univ.biUnion Q) x).card:ℝ)) ≤
      (tally Q (enter G D Y):ℝ) + ∑ x ∈ Y, (m x:ℝ) := by
  have sub (x) : Q x ⊆ G.star D x := by
    intro e he
    obtain ⟨hit,inc⟩ := G.mem_star.mp (h.eligible x he)
    exact G.mem_star.mpr ⟨(mem_inter.mp hit).2,inc⟩
  have paid : (∑ x ∈ Y, (incoming G Q x).card) ≤ tally Q (enter G D Y) := by
    have eq : eqE = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    rw [eq]
    exact incoming_tally (G := G) (B := D) (Q := Q) sub Y
  rw [← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_add,Nat.cast_le]
  refine le_trans ?_ (Nat.add_le_add_right paid _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← h.erased_star x]
  exact Nat.add_le_add_right (card_le_card sdiff_subset) _

theorem erase_bound (x : V) (small : (m x:ℝ) ≤ 18*err d) :
    ((G.star (univ.biUnion Q) x).card:ℝ) ≤ 20*err d := by
  have le : ((incoming G Q x \ Q x).card:ℝ) ≤ (incoming G Q x).card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  rw [← h.erased_star,Nat.cast_add]
  linarith only [le,h.bound x,small]

end MultiTotal.Restore
