import MultiSplit.Labels
import MultiTotalNext.RoundSets
import Mathlib.Data.Fintype.Sum

/-!
Test the edge weights, the individual incidence labels above X
and the internal counts on small subsets of X simultaneously.
-/

namespace MultiTotal.Division

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E T I : Type} [DecidableEq I] (G : Graph V E) (X : Finset V)
  (lab : V → E → I) (w : T → E → ℝ) (N : ℕ)

abbrev Queries (T I : Type) (X : Finset V) (N : ℕ) :=
  T ⊕ (↥X × I) ⊕ {S : Finset V // S ⊆ X ∧ S.card ≤ N}

def weight : Queries T I X N → E → ℝ
  | .inl i => w i
  | .inr (.inl (x,i)) => fun e => if G.Inc x.val e ∧ lab x.val e = i then 1 else 0
  | .inr (.inr S) => fun e => if inSet G S.val e then 1 else 0

def cost [Fintype I] (K s : ℝ) : Queries T I X N → ℝ
  | .inl _ => 2 * K
  | .inr (.inl _) => 1
  | .inr (.inr S) => (s ^ 3 + 4 * Fintype.card I) * S.val.card

theorem weight_label (F : Finset E) (x : ↥X) (i : I) :
    ∑ e ∈ F, weight G X lab w N (.inr (.inl (x,i))) e =
      (classCount G lab F x.val i:ℝ) := by
  simp only [weight,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold classCount
  apply congrArg (fun A : Finset E => (A.card:ℝ))
  ext e
  simp only [mem_filter,Graph.mem_star,and_assoc]

theorem weight_inside (F : Finset E) (S : {S : Finset V // S ⊆ X ∧ S.card ≤ N}) :
    ∑ e ∈ F, weight G X lab w N (.inr (.inr S)) e = mass F (inSet G S.val) := by
  simp only [weight,← sum_filter,sum_const,nsmul_eq_mul,mul_one,mass]

end
end MultiTotal.Division
