import MultiTotalNext.RoundPick

/-!
# Lemma 7.3 of v40. Rounding distributions of named matchings

At scale d, n₀ can be any positive integer at most N d. In the paper
n₀ = N d and the test size is at most 1000 n₀. The proof works with
1001 n₀ and needs no degree bound beyond the bound on the number of
colors. The total marginal of an edge e is the sum of w c e over the
colors c. Disjointness and Law.outside make all but at most one term zero.
-/

namespace MultiTotal.Round

open Finset TotalColoring TotalColoring.Round
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] {N d p n₀ : ℕ}

def tests (T : Finset (Finset V)) := T ∪ univ.image (fun x : V => ({x} : Finset V))

theorem singles (T : Finset (Finset V)) (x : V) : {x} ∈ tests T :=
  mem_union.mpr (.inr (mem_image.mpr ⟨x, mem_univ _, rfl⟩))

theorem enlarged_incidence {T : Finset (Finset V)}
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) (two : 2 ≤ d) (x : V) :
    ((tests T).filter fun S => x ∈ S).card ≤ d ^ (p + 1) := by
  let R := T.filter fun S => x ∈ S
  have sub : (tests T).filter (fun S => x ∈ S) ⊆ insert {x} R := by
    intro S hs
    obtain ⟨mem, hx⟩ := mem_filter.mp hs
    rcases mem_union.mp mem with old | new
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨old, hx⟩))
    obtain ⟨y, _, rfl⟩ := mem_image.mp new
    rw [mem_singleton.mp hx]
    exact mem_insert_self _ _
  have one := Nat.one_le_pow p d (by omega)
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  rw [pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_left (d ^ p) two)
  have := few x
  change R.card ≤ d ^ p at this
  omega

omit [Fintype V] [DecidableEq V] in
theorem miss_budget (card : Fintype.card C ≤ d) (np : 0 < n₀)
    {A : Finset V} (small : A.card ≤ 1001 * n₀) :
    goalMiss C (1 / (n₀ : ℝ)) A ≤ 1001 * d := by
  have pos : (0 : ℝ) < n₀ := by exact_mod_cast np
  have est : (1 / (n₀ : ℝ)) * A.card ≤ 1001 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ pos]
    exact_mod_cast small
  unfold goalMiss
  refine (mul_le_mul_of_nonneg_left est (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card) (by norm_num)

end
end MultiTotal.Round

namespace MultiTotal.Graph

open Finset Round
open scoped Classical

/-- Select one matching from each of the spanning subgraphs. The
discrepancy on every test and on every small induced multigraph
holds for the same choice of the edge names. -/
theorem round_matchings (p N : ℕ) (np : 0 < N) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ N * d →
      ∀ {V E C : Type} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V]
        [DecidableEq E] [DecidableEq C] (G : Graph V E)
        (F : C → Finset E) (w : C → E → ℝ) (T : Finset (Finset V)),
      Fintype.card C ≤ d → G.mu ≤ 2 →
      (Pairwise fun i j => Disjoint (F i) (F j)) →
      (∀ c, Law G (F c) (w c) (1 / (n₀ : ℝ))) →
      (∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) →
      (∀ S ∈ T, S.card ≤ 1001 * n₀) →
      ∃ M : C → Finset E, (∀ c, M c ⊆ F c ∧ G.Matching (M c)) ∧
        (∀ A ∈ T, |(∑ x ∈ A, (missed G M x : ℝ)) - Fintype.card C * (A.card : ℝ) / n₀| ≤
          17 * (d : ℝ) ^ ((3 : ℝ) / 4)) ∧
        ∀ U : Finset V, U.card ≤ n₀ →
          |((G.inside U ∩ univ.biUnion M).card : ℝ) - ∑ e ∈ G.inside U, ∑ c, w c e| ≤
            7 * Real.sqrt N * (d : ℝ) ^ ((7 : ℝ) / 8) * U.card := by
  obtain ⟨D, ready⟩ := TotalColoring.Round.ready (p + 1) N (Nat.cast_pos.mpr np)
  refine ⟨max D (3003 * N), ?_⟩
  intro d hd n₀ pos cap V E C _ _ _ _ _ _ G F w T card mu disj laws few size
  obtain ⟨large, limit⟩ := max_le_iff.mp hd
  have two : 2 ≤ d := by omega
  have bound (S) (hs : S ∈ tests T) : S.card ≤ 1001 * n₀ := by
    rcases mem_union.mp hs with old | new
    · exact size S old
    obtain ⟨x, _, rfl⟩ := mem_image.mp new
    rw [card_singleton]
    omega
  have small (S) (hs : S ∈ tests T) : 3 * S.card ≤ d ^ 2 := by
    calc
      _ ≤ 3 * (1001 * (N * d)) := Nat.mul_le_mul_left _ ((bound S hs).trans
        (Nat.mul_le_mul_left _ cap))
      _ = 3003 * N * d := by ring
      _ ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ limit
  obtain ⟨M, ok, miss, vol⟩ := Round.pick G (ready d large) card mu disj laws small
    (enlarged_incidence few two) (singles T) (fun S hs => miss_budget card pos (bound S hs))
  refine ⟨M, ok, ?_, ?_⟩
  · intro A hA
    have est := miss A (mem_union.mpr (.inl hA))
    rw [TotalColoring.Round.goalMiss, div_mul_eq_mul_div, one_mul, ← mul_div_assoc] at est
    exact est
  · intro U hU
    exact vol U (by exact_mod_cast hU.trans cap)

end MultiTotal.Graph
