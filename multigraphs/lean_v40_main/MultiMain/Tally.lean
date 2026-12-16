import MultiMain.Imbalance
import MultiTotalNext.RoundPick

/-! Boundary incidences, counted with both ends and with all parallel
names. Subtract the short-side coverage from the long-side coverage
and cancel each edge crossing between the two sides. -/

namespace MultiTotal.Stage

open Finset Graph
open scoped Classical
noncomputable section

variable {V E : Type} {r : ℕ} (G : Graph V E) (M : Fin r → Finset E)

def hits (S : Finset V) (A : Finset E) := ∑ x ∈ S, (G.star A x).card

theorem hits_opposite (S Z : Finset V) (A : Finset E)
    (cross : ∀ e ∈ A, (G.a e ∈ S ↔ G.b e ∈ Z) ∧ (G.a e ∈ Z ↔ G.b e ∈ S)) :
    hits G S A = hits G Z A := by
  rw [hits,hits,G.sum_inc,G.sum_inc]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨left,right⟩ := cross e he
  simp only [left,right,add_comm]

theorem coverage (thin : ∀ i, G.Matching (M i)) (x : V) :
    (∑ i, (G.star (M i) x).card) + Round.missed G M x = r := by
  have item (i) : (G.star (M i) x).card + (if G.star (M i) x = ∅ then 1 else 0) = 1 := by
    have := thin i x
    split
    · next h => rw [h,card_empty,zero_add]
    · next h => have := card_pos.mpr (nonempty_iff_ne_empty.mpr h); omega
  have eq := Finset.sum_congr (rfl : (univ : Finset (Fin r)) = univ) (fun i _ => item i)
  simpa only [sum_add_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,Nat.cast_id,Round.missed] using eq

theorem hits_total (thin : ∀ i, G.Matching (M i)) (S : Finset V) :
    (∑ i, hits G S (M i)) + (∑ x ∈ S, Round.missed G M x) = r*S.card := by
  unfold hits
  rw [sum_comm,← sum_add_distrib]
  simp only [coverage G M thin,sum_const,smul_eq_mul,mul_comm]

variable [DecidableEq E]

theorem hits_split (S : Finset V) (A B : Finset E) :
    hits G S A = hits G S (A \ B) + hits G S (A ∩ B) := by
  unfold hits
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => (Factor.retained G A B x).symm

theorem hits_balance (thin : ∀ i, G.Matching (M i)) (L Z : Finset V) (B : Finset E)
    (cross : ∀ i, Opposite G (M i) B L Z)
    (empty : ∀ i, hits G Z (M i ∩ B) = 0) :
    (∑ i, hits G L (M i ∩ B)) + r*Z.card + (∑ x ∈ L, Round.missed G M x) =
      r*L.card + (∑ x ∈ Z, Round.missed G M x) := by
  have eq (i) : hits G L (M i) = hits G Z (M i) + hits G L (M i ∩ B) := by
    rw [hits_split G L (M i) B,hits_split G Z (M i) B,empty i,add_zero]
    exact congrArg (· + hits G L (M i ∩ B)) (hits_opposite G L Z _
      (fun e he => cross i e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2))
  have a := hits_total G M thin L
  have b := hits_total G M thin Z
  simp only [eq,sum_add_distrib] at a
  omega

end
end MultiTotal.Stage
