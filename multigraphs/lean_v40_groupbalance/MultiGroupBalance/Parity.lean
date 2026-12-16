import MultiGroupBalance.Incidence
import MultiGroupBalance.Miss

/-! Auxiliary pairs cover two representatives or one on each
side. Removing them preserves the parity or the signed difference
used in Lemma 14.6. -/

namespace MultiTotal.GroupBalance

open Finset Graph
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Graph V E} {r : ℕ} (A B : G.Painting (Fin r))

def wrong (S : Finset V) (D : Finset E) (m : ℕ) :=
  univ.filter fun i => count A S D i % 2 ≠ m % 2

def signed (L R : Finset V) (D : Finset E) (i : Fin r) :=
  (count A L D i:ℝ) - count A R D i - ((L.card:ℝ) - R.card)

theorem at_most (S : Finset V) (D : Finset E) (i : Fin r) : count A S D i ≤ S.card :=
  (count_le A S D i).trans (card_filter_le _ _)

theorem parity (S : Finset V) (D : Finset E) (m : ℕ)
    (same : S.card % 2 = m % 2)
    (aux : ∀ e ∉ D, G.a e ∈ S ↔ G.b e ∈ S)
    (bound : (∑ x ∈ S, (A.freeCount x:ℝ)) ≤ 1.4*m) :
    ((wrong B S D m).card:ℝ) ≤ 1.4*m := by
  have le : (wrong B S D m).card ≤ ∑ i, missed B S i := by
    rw [wrong, card_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · obtain ⟨t,eq⟩ := count_even B S D aux i
      have := covered B S i
      omega
    · exact Nat.zero_le _
  rw [miss_total A B] at le
  exact (show ((wrong B S D m).card:ℝ) ≤ ∑ x ∈ S, (A.freeCount x:ℝ) by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr le).trans bound

variable [DecidableEq V]

def Across (G : Graph V E) (L R : Finset V) (D : Finset E) :=
  ∀ e ∉ D, (G.a e ∈ L ∧ G.b e ∈ R) ∨ (G.a e ∈ R ∧ G.b e ∈ L) ∨
    (G.a e ∉ L ∪ R ∧ G.b e ∉ L ∪ R)

theorem signed_eq (L R : Finset V) (D : Finset E)
    (opp : Across G L R D) (sep : Disjoint L R) (i : Fin r) :
    signed A L R D i = score A L R i := by
  obtain ⟨t,h,k⟩ := count_pair A L R D opp sep i
  rw [signed,score,h,k,Nat.cast_add,Nat.cast_add]
  ring

theorem grouped_pair (F : PairedParts V) (good : F.Balanced B)
    (L R : Finset V) (D : Finset E) (left : L ∈ F.parts) (right : F.mate L = R)
    (opp : Across G L R D) (sep : Disjoint L R) (m : ℕ) {t : ℝ}
    (cap : |∑ i, signed A L R D i| ≤ t) (small : t < r)
    (bound : (∑ x ∈ L, (A.freeCount x:ℝ)) + (∑ x ∈ R, (A.freeCount x:ℝ)) ≤ 2.9*m) :
    (∀ i, |signed B L R D i| ≤ 2) ∧ (∑ i, |signed B L R D i|) ≤ min (r:ℝ) (2.9*m) ∧
      |∑ i, signed B L R D i| ≤ t := by
  simp only [signed_eq A L R D opp sep] at cap
  simp only [signed_eq B L R D opp sep]
  obtain ⟨pt,sum,tot⟩ := balanced_score A B F good L R left right cap small
  exact ⟨pt,le_min sum ((score_sum A B L R).trans bound),tot⟩

end
end MultiTotal.GroupBalance
