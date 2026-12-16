import MultiAttach.Twin
import MultiAttach.Restrict
import MultiGroup.Sizes

/-! Local tests on the graph of surviving names. No vertex
assignment or additional edges need be supplied. -/

namespace MultiTotal.Attach

open Finset MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    {p : ℕ} {θ : ℝ} {S A B : Finset V}

structure Scale (p d : ℕ) (θ γ η : ℝ) : Prop where
  even : Even p
  pos : 0 < θ
  small : θ ≤ 1/200
  room : 4 ≤ θ*p
  gp : 0 < γ
  gl : γ ≤ 1
  en : 0 ≤ η
  tiny : η ≤ γ^4/10^12
  large : 200200 ≤ γ*d
  pal : γ*d ≤ p

variable {γ η : ℝ} {d : ℕ} (D : Finset E)

inductive Branch (S : Finset V) (p d : ℕ) (η : ℝ) : Prop where
  | ordinary (empty : G.inside S ∩ D = ∅)
      (mass : (incidences G D S:ℝ) ≤ 2*η*d^2)
      (cap : ∀ x ∈ S, ((G.star D x).card:ℝ) ≤ p/200)
  | paired (A B : Finset V) (s : ℤ) (eq : S = A ∪ B) (dis : Disjoint A B)
      (mass : ((incidences G D A + incidences G D B : ℕ):ℝ) ≤ 2*η*d^2)
      (size : (s.natAbs:ℝ) ≤ η*d)
      (cap : ∀ x ∈ S, ((G.star D x).card:ℝ) ≤ p/200)
      (enough : (p:ℝ)/50 ≤ (G.boundary S ∩ D).card)
      (signed : 100 * |signedLate p (incidences G D A) (incidences G D B) s| ≤ p)

omit [Fintype V] [Fintype E] in
theorem spanning_sum (A : Finset V) :
    incidences (G.spanning D) univ A = incidences G D A := by
  exact sum_congr rfl fun x _ => G.spanning_deg D x

variable {G D}

theorem Branch.ready (h : Branch G D S p d η) (sc : Scale p d θ γ η) :
    Ready (G.spanning D) S p θ := by
  have tiny : θ ≤ 1/100 := by linarith only [sc.small]
  cases h with
  | ordinary empty mass cap =>
    refine ready_ordinary _ ?_ sc.even sc.pos tiny ?_ ?_
    · apply card_eq_zero.mp
      rw [G.spanning_inside,empty,card_empty]
    · rw [spanning_sum]
      exact count_upper sc.gp sc.gl sc.en sc.tiny sc.large sc.pal mass
        (by rw [Nat.cast_zero]; exact mul_nonneg sc.en (Nat.cast_nonneg _))
    · intro v hv
      rw [G.spanning_deg]
      exact cap v hv
  | paired A B s eq dis mass size cap enough signed =>
    subst S
    refine ready_paired _ (s := s) dis sc.even sc.pos tiny ?_ ?_ ?_ ?_
    · rw [spanning_sum,spanning_sum]
      exact count_upper sc.gp sc.gl sc.en sc.tiny sc.large sc.pal mass size
    · intro v hv
      rw [G.spanning_deg]
      exact cap v hv
    · rw [restrict_boundary]
      exact enough
    · rw [spanning_sum,spanning_sum]
      exact signed

end
end MultiTotal.Attach
