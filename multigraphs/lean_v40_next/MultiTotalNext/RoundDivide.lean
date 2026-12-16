import MultiTotalNext.RoundBlocks
import MultiTotalNext.RoundLabels
import TotalColoring.SplitScale
import TotalColoring.SplitError

/-!
# Lemma 7.4 of v40. Regular division with incidence labels

Decompose a named bipartite graph into short even pieces and a sparse
remainder using v66 SplitPieces. A ball-growth argument for the latter
applies to arbitrary edge names. In particular a pair of parallel names
can itself be a short even piece. No multiplicity bound is needed.
-/

namespace MultiTotal.Factor

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} (G : Graph V E)

theorem sparse_count (l r : E → Bool × V × I) (apart : ∀ e f, l e ≠ r f)
    (ends : ∀ e, G.Joins e (l e).2.1 (r e).2.1)
    (A : Finset E) (short : Sparse (incidence l r) A m)
    (len : 4 * n ≤ m) (S : Finset V) (size : 2 * Fintype.card I * S.card < 2 ^ n) :
    mass A (inSet G S) / 2 ≤ 2 * (Fintype.card I : ℝ) * S.card := by
  let T := (univ : Finset Bool) ×ˢ (S ×ˢ (univ : Finset I))
  have card : T.card = 2 * Fintype.card I * S.card := by
    simp only [T, card_product, card_univ, Fintype.card_bool]
    ring
  have sparse : Sparse (incidence l r) (part G A S) m :=
    fun U sub => short U (sub.trans (filter_subset _ _))
  have inside (e) (he : e ∈ part G A S) (x) (hx : incidence l r x e) : x ∈ T := by
    obtain ⟨_, a, b⟩ := mem_filter.mp he
    have j := ends e
    unfold Graph.Joins at j
    rcases hx with rfl | rfl
    · exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨by grind, mem_univ _⟩⟩
    · exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨by grind, mem_univ _⟩⟩
  have le := sparse.density (fun e _ => ⟨_, _, incidence_ends l r apart e⟩)
    inside len (card.trans_lt size)
  rw [card] at le
  rw [mass_part, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ)]
  exact_mod_cast le

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem balanced {A : Finset E} {d k N : ℕ} {s : ℝ}
    (reg : ∀ x, (G.star A x).card = k) (le : k ≤ d)
    (hd : 4 ≤ d) (one : 1 ≤ s) (scale : s ^ 4 = k)
    (classes : 2 * (Fintype.card I : ℝ) ≤ s ^ 3) (pos : 0 < n) (tiny : 4 * n ≤ d)
    (size : 2 * Fintype.card I * N < 2 ^ n)
    (rate : 10 * Real.log d + 2 ≤ s ^ 2 / (2 * (4 * n : ℝ)))
    (l r : E → Bool × V × I) (apart : ∀ e f, l e ≠ r f)
    (ends : ∀ e, G.Joins e (l e).2.1 (r e).2.1)
    (even : EvenSet (incidence l r) A) :
    ∃ U, Half (incidence l r) A U ∧ ∀ S : Finset V, S.card ≤ N →
      |deviation A U (inSet G S)| ≤ 2 * s ^ 3 * S.card := by
  obtain ⟨D⟩ := decompose l r apart A even (4 * n)
  obtain ⟨f, good⟩ := control (N := N) G D reg le hd one scale (by omega) tiny
    (by push_cast; exact rate)
  obtain ⟨U, half, close⟩ := D.choose f
  refine ⟨U, half, dev_all G half.1 ?_⟩
  intro S hit card conn
  have main := good S (by
    simp only [connectedTests, mem_filter]
    exact ⟨mem_univ _, hit, card, conn⟩)
  have few := sparse_count G l r apart ends D.rest D.sparse le_rfl S
    ((Nat.mul_le_mul_left _ card).trans_lt size)
  have tail := (close (inSet G S)).trans (few.trans
    (mul_le_mul_of_nonneg_right classes (Nat.cast_nonneg _)))
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp main).1, (abs_le.mp tail).1],
    by linarith only [(abs_le.mp main).2, (abs_le.mp tail).2]⟩)

structure Child (lab : V → E → I) (A U : Finset E) (k N : ℕ) : Prop where
  reg : ∀ x, (G.star U x).card = k / 2
  classes : ∀ x i, |(classCount G lab U x i : ℝ) - (classCount G lab A x i : ℝ) / 2| ≤ 1
  dev : ∀ S : Finset V, S.card ≤ N →
    |((G.inside S ∩ U).card : ℝ) - ((G.inside S ∩ A).card : ℝ) / 2| ≤ 2 * err k * S.card

def Divides (I : Type) [DecidableEq I] (L : ℝ) (d : ℕ) :=
  ∀ k N : ℕ, (N : ℝ) ≤ L * d → (Real.log d) ^ 5 ≤ k → k ≤ d → 4 ∣ k →
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (A : Finset E), (∀ x, (G.star A x).card = k) → ∀ lab : V → E → I,
    ∃ U ⊆ A, Child G lab A U k N ∧ Child G lab A (A \ U) k N

theorem division (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (L : ℝ) (pos : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, Divides I L d := by
  obtain ⟨D, ready⟩ := scale_threshold (Fintype.card I) L pos
  refine ⟨D, ?_⟩
  intro d hd' k N cap low le four V E _ _ _ _ G A reg lab
  obtain ⟨s, n, hd, one, scale, bound, big, tiny, size, rate⟩ :=
    ready d hd' k low (by exact_mod_cast le)
  have enough : 2 * Fintype.card I * N < 2 ^ n := by
    have z := mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 2 * (Fintype.card I : ℝ))
    rw [← mul_assoc] at z
    exact_mod_cast z.trans_lt size
  obtain ⟨a, b, join, out, inc⟩ := orient G reg (by rw [Nat.even_iff]; omega)
  obtain ⟨l, r, apart, ends, even, recover⟩ := labels G A a b join
    (fun x => by rw [out, Nat.even_iff]; omega) (fun x => by rw [inc, Nat.even_iff]; omega) lab
  obtain ⟨U, half, close⟩ := balanced G reg le hd one scale bound big tiny enough rate
    l r apart ends even
  have child (B) (hb : Half (incidence l r) A B)
      (errB : ∀ S : Finset V, S.card ≤ N → |deviation A B (inSet G S)| ≤ 2 * s ^ 3 * S.card) :
      Child G lab A B k N := by
    obtain ⟨degree, counts⟩ := recover B hb
    refine ⟨fun x => ?_, counts, ?_⟩
    · have h := degree x
      rw [reg] at h
      omega
    · intro S hs
      have h := errB S hs
      rw [deviation, mass_card, mass_card, ← err_fourth one scale] at h
      exact h
  exact ⟨U, half.1, child U half close, child _ half.flip (fun S hs => by
    rw [dev_flip half.1, abs_neg]
    exact close S hs)⟩

end
end MultiTotal.Factor
