import MultiRounding.Sample
import MultiRounding.Usage

/-!
For the bipartite test in Lemma 14.5, each auxiliary name meeting
the tested core contributes once on each side. Its contribution
to the signed total cancels both in a sample and in expectation.
The remaining discrepancy is the difference of the two miss errors.
-/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E C : Type}

section Marginals

variable [DecidableEq E]

private theorem at_star [Fintype E] (G : Graph V E) (M : Finset E) (x : V) (r : ℝ) :
    (∑ e ∈ G.star univ x, if e ∈ M then r else 0) = (G.star M x).card * r := by
  have eq : G.star univ x ∩ M = G.star M x := by
    ext e
    simp [and_comm]
  rw [← sum_filter,filter_mem_eq_inter,eq,sum_const,nsmul_eq_mul]

private theorem ends (G : Graph V E) (M : Finset E) (hm : G.Matching M) (x : V) (r : ℝ) :
    (G.star M x).card * r + (if G.star M x = ∅ then r else 0) = r := by
  by_cases empty : G.star M x = ∅
  · simp [empty]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have one := le_antisymm (hm x) pos
  simp [empty,one]

theorem Law.degree [Fintype E] {G : Graph V E} {F : Finset E} {w : E → ℝ} {b : V → ℝ}
    (law : Law G F w b) (x : V) :
    (∑ e ∈ G.star univ x, w e) + b x = 1 := by
  obtain ⟨p,⟨nn,total,edge⟩,good,miss⟩ := law.dist
  rw [← miss x,← total]
  simp_rw [← edge]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [at_star]
  rcases (nn M).eq_or_lt with zero | pos
  · simp [← zero]
  exact ends G M (good M pos).2 x _

end Marginals

section Auxiliary

variable [DecidableEq V]

private theorem contributions (G : Graph V E) (e : E) (r : ℝ) (S : Finset V) :
    (∑ x ∈ S, if G.Inc x e then r else 0) =
      (if G.a e ∈ S then r else 0) + (if G.b e ∈ S then r else 0) := by
  have both (x : V) : (if G.Inc x e then r else 0) =
      (if G.a e = x then r else 0) + (if G.b e = x then r else 0) := by
    by_cases h : G.a e = x
    · have h' : G.b e ≠ x := fun f => G.ne e (h.trans f.symm)
      simp [Graph.Inc,h,h']
    · simp [Graph.Inc,h]
  simp_rw [both]
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]

private theorem auxiliary (G : Graph V E) (L R : Finset V) (A : Finset E)
    (opp : ∀ e ∈ A, (G.a e ∈ L ∧ G.b e ∈ R) ∨ (G.a e ∈ R ∧ G.b e ∈ L) ∨
      (G.a e ∉ L ∪ R ∧ G.b e ∉ L ∪ R)) (sep : Disjoint L R) (q : E → ℝ) :
    (∑ x ∈ L, ∑ e ∈ G.star A x, q e) = ∑ x ∈ R, ∑ e ∈ G.star A x, q e := by
  simp only [Graph.star,sum_filter]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [contributions,contributions]
  rcases opp e he with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · simp [a,b,disjoint_left.mp sep a,disjoint_left.mp sep.symm b]
  · simp [a,b,disjoint_left.mp sep.symm a,disjoint_left.mp sep b]
  · simp only [mem_union,not_or] at a b
    simp [a.1,a.2,b.1,b.2]

end Auxiliary

variable [Fintype C] [DecidableEq E] (G : Graph V E) (F : C → Finset E) (w : C → E → ℝ)
  (b : C → V → ℝ) (M : C → Finset E) (L R : Finset V) (A : Finset E)

def signedUsage [Fintype E] :=
  (∑ x ∈ L, usage M (G.star (univ \ A) x)) - ∑ x ∈ R, usage M (G.star (univ \ A) x)

def signedTarget [Fintype E] :=
  (∑ x ∈ L, target w (G.star (univ \ A) x)) - ∑ x ∈ R, target w (G.star (univ \ A) x)

private def discrepancy (e : E) := ∑ c, ((if e ∈ M c then (1:ℝ) else 0) - w c e)

private theorem discrepancy_sum (T : Finset E) :
    usage M T - target w T = ∑ e ∈ T, discrepancy w M e := by
  unfold usage target discrepancy
  rw [← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_sub_distrib,sum_boole,filter_mem_eq_inter,inter_comm]

variable [Fintype E]

private theorem side_gap (laws : ∀ c, Law G (F c) (w c) (b c))
    (hm : ∀ c, G.Matching (M c)) (S : Finset V) :
    (∑ x ∈ S, usage M (G.star (univ \ A) x)) -
      (∑ x ∈ S, target w (G.star (univ \ A) x)) +
      (∑ x ∈ S, ∑ e ∈ G.star A x, discrepancy w M e) =
      goal b S - ∑ c, losses (G.view (M c)) S := by
  unfold goal
  rw [← sum_sub_distrib,← sum_add_distrib,← MultiTotal.Round.missed_sum]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have dis : Disjoint (G.star (univ \ A) x) (G.star A x) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (G.mem_star.mp h).1).2 (G.mem_star.mp h').1
  have total : G.star (univ \ A) x ∪ G.star A x = G.star univ x := by
    unfold Graph.star
    rw [← filter_union,sdiff_union_of_subset (subset_univ A)]
  rw [discrepancy_sum,← sum_union dis,total]
  have miss : (MultiTotal.Round.missed G M x : ℝ) =
      ∑ c, if G.star (M c) x = ∅ then (1:ℝ) else 0 := by
    simp only [MultiTotal.Round.missed,sum_boole]
    congr!
  unfold discrepancy
  rw [miss,← sum_sub_distrib,sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_sub_distrib,at_star]
  linarith only [ends G (M c) (hm c) x 1,(laws c).degree x]

theorem signed_gap [DecidableEq V]
    (opp : ∀ e ∈ A, (G.a e ∈ L ∧ G.b e ∈ R) ∨ (G.a e ∈ R ∧ G.b e ∈ L) ∨
      (G.a e ∉ L ∪ R ∧ G.b e ∉ L ∪ R)) (sep : Disjoint L R)
    (laws : ∀ c, Law G (F c) (w c) (b c)) (hm : ∀ c, G.Matching (M c)) :
    signedUsage G M L R A - signedTarget G w L R A =
      (goal b L - ∑ c, losses (G.view (M c)) L) -
      (goal b R - ∑ c, losses (G.view (M c)) R) := by
  unfold signedUsage signedTarget
  rw [← side_gap G F w b M A laws hm L,← side_gap G F w b M A laws hm R,
    auxiliary G L R A opp sep (discrepancy w M)]
  ring

end
end MultiTotal.Rounding
