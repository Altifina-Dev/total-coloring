import TotalColoring.RoundDown

/-!
# Rounding lists with at most two colors per pair

Adapt the v66 recurrence in `RoundDown` and `RoundLast` to an arbitrary
expected internal count. At a list length k the paired entries of a
single color contribute at most k/2 to the load at a given unordered
pair. Thus two colors are allowed by the same halving estimate.
-/

namespace MultiTotal.Round

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype C] {F : C → SimpleGraph V} {T : Finset (Finset V)}
    {target : Finset V → ℝ} {b L : ℝ} {d m p : ℕ}

def Overlap (F : C → SimpleGraph V) : Prop :=
  ∀ x y, (univ.filter fun c => (F c).Adj x y).card ≤ 2

theorem paired_load (M : C → Fin (2 ^ (m + 1)) → SimpleGraph V)
    (sub : ∀ c i, M c i ≤ F c) (overlap : Overlap F) (x y : V) :
    load (stack (side M true)) (stack (side M false)) x y ≤ 2 ^ (m + 1) := by
  let R := univ.filter fun c => (F c).Adj x y
  have cap : (R ×ˢ (univ : Finset (Fin (2 ^ m)))).card ≤ 2 ^ (m + 1) := by
    rw [card_product, card_univ, Fintype.card_fin, pow_succ']
    exact Nat.mul_le_mul_right _ (overlap x y)
  refine le_trans (card_le_card ?_) cap
  intro i hi
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
  rcases (mem_filter.mp hi).2 with a | b
  · exact side_le M F sub true i a.2
  · exact side_le M F sub false i b.2

structure Accurate (F : C → SimpleGraph V) (T : Finset (Finset V)) (d : ℕ)
    (target : Finset V → ℝ) (b L : ℝ) (m : ℕ)
    (M : C → Fin (2 ^ m) → SimpleGraph V) : Prop where
  sub : ∀ c i, M c i ≤ F c
  thin : ∀ c i, Thin (M c i)
  miss : ∀ S ∈ T, |countMiss M S - ((2 ^ m : ℕ) : ℝ) * goalMiss C b S| ≤
    ((2 ^ m : ℕ) : ℝ) + 16 * err (d * 2 ^ m)
  edge : ∀ S : Finset V, (S.card : ℝ) ≤ L * d →
    |countEdges M S - ((2 ^ m : ℕ) : ℝ) * target S| ≤
    ((2 ^ m : ℕ) : ℝ) + (20 / 3) * Real.sqrt L * eighth (d * 2 ^ m) * S.card

theorem Accurate.budget {M : C → Fin (2 ^ m) → SimpleGraph V}
    (h : Accurate F T d target b L m M) (r : Ready d p L) {S : Finset V} (hs : S ∈ T)
    (bound : goalMiss C b S ≤ 1001 * d) :
    countMiss M S ≤ 2000 * ((d * 2 ^ m : ℕ) : ℝ) := by
  let k := 2 ^ m
  have pos : 0 < k := by unfold k; positivity
  have main := (abs_le.mp (h.miss S hs)).2
  have old := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) k)
  have spare := mul_le_mul_of_nonneg_left r.reserve (Nat.cast_nonneg (α := ℝ) k)
  have pow := err_super d k pos
  change countMiss M S - (k : ℝ) * goalMiss C b S ≤ (k : ℝ) + 16 * err (d * k) at main
  change countMiss M S ≤ 2000 * ((d * k : ℕ) : ℝ)
  rw [Nat.cast_mul]
  linarith only [main, old, spare, pow]

variable [Fintype V] [DecidableEq V] [DecidableEq C]

theorem Accurate.shorten {M : C → Fin (2 ^ (m+1)) → SimpleGraph V}
    (h : Accurate F T d target b L (m+1) M) (r : Ready d p L)
    (card : Fintype.card C ≤ d) (overlap : Overlap F)
    (small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (singles : ∀ x, {x} ∈ T) (bound : ∀ S ∈ T, goalMiss C b S ≤ 1001 * d) :
    ∃ J : C → Fin (2 ^ m) → SimpleGraph V, Accurate F T d target b L m J := by
  let k := 2 ^ (m+1)
  have kp : 0 < k := by unfold k; positivity
  have eq : k = 2 * 2 ^ m := pow_succ' _ _
  have count : 2 * Fintype.card (C × Fin (2 ^ m)) ≤ d * k := by
    rw [Fintype.card_prod, Fintype.card_fin, eq, Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_right _ card
  have cap (S) (hs : S ∈ T) := h.budget r hs (bound S hs)
  simp only [countMiss, tally_sides] at cap
  have thin (b : Bool) (x) : Thin (side M b x) := by
    obtain ⟨i, e⟩ := side_mem M b x
    rw [e]
    exact h.thin _ _
  have entry (x y) : load (stack (side M true)) (stack (side M false)) x y ≤ k :=
    paired_load M h.sub overlap x y
  have more := Nat.le_mul_of_pos_right d kp
  obtain ⟨N, inside, miss, vol⟩ :=
    HalfAt.flat (r.halves k kp) (side M true) (side M false) T kp (thin true) (thin false) count entry
      (fun x => (few x).trans (Nat.pow_le_pow_left more _)) cap
      (fun S hs => (small S hs).trans (Nat.pow_le_pow_left more _)) singles
  let J (c : C) (i : Fin (2 ^ m)) := N (c, i)
  have value (w : SimpleGraph V → ℝ) : tally J w = ∑ i, w (N i) := by
    rw [Fintype.sum_prod_type]
    rfl
  refine ⟨J, fun c i => (inside (c,i)).1.trans (sup_le (side_le M _ h.sub _ _)
    (side_le M _ h.sub _ _)), fun c i => (inside (c,i)).2, ?_, ?_⟩
  · intro S hs
    have old := h.miss S hs
    rw [pow_succ'] at old
    refine miss_step r.pos (by positivity) old ?_
    have h0 : ((0 : ℕ) : ℝ) ≤ L * d := by
      rw [Nat.cast_zero]
      exact mul_nonneg r.lp.le (Nat.cast_nonneg _)
    have fee := (r.allowance k 0 kp h0).1
    rw [← eq, countMiss, value, countMiss, tally_sides]
    exact (miss S hs).trans (by linarith only [fee])
  · intro S hs
    have old := h.edge S hs
    rw [pow_succ'] at old
    refine edge_step r.pos (by positivity) (Nat.cast_nonneg _) old ?_
    rw [← eq, countEdges, value, countEdges, tally_sides]
    have fee := mul_le_mul_of_nonneg_right (r.allowance k _ kp hs).2
      (Nat.cast_nonneg (α := ℝ) S.card)
    have z := (vol S).trans fee
    linarith only [z]

section Finish

omit [Fintype V] [DecidableEq V] in
private theorem no_edges (G : SimpleGraph V) : Split.edges G ∅ = 0 := by
  have eq := Extraction.sum_degreeTo_self G ∅
  rw [sum_empty] at eq
  unfold Split.edges
  linarith only [eq]

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
private theorem last_sum (M : C → Fin (2 ^ 0) → SimpleGraph V) (w : SimpleGraph V → ℝ) :
    tally M w = ∑ c, w (M c 0) := by
  apply sum_congr rfl
  intro c _
  exact Fin.sum_univ_one (fun i => w (M c i))

theorem Accurate.finish (zero : target ∅ = 0)
    {M : C → Fin (2 ^ m) → SimpleGraph V} (h : Accurate F T d target b L m M)
    (r : Ready d p L) (card : Fintype.card C ≤ d) (overlap : Overlap F)
    (small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (singles : ∀ x, {x} ∈ T) (bound : ∀ S ∈ T, goalMiss C b S ≤ 1001 * d) :
    ∃ J : C → SimpleGraph V, (∀ c, J c ≤ F c ∧ Thin (J c)) ∧
      (∀ S ∈ T, |(∑ c, losses (J c) S) - goalMiss C b S| ≤ 17 * err d) ∧
      ∀ S : Finset V, (S.card : ℝ) ≤ L * d →
        |(∑ c, edges (J c) S) - target S| ≤ 7 * Real.sqrt L * eighth d * S.card := by
  induction m with
  | succ m ih =>
    obtain ⟨N, next⟩ := h.shorten r card overlap small few singles bound
    exact ih next
  | zero =>
    refine ⟨fun c => M c 0, fun c => ⟨h.sub c 0, h.thin c 0⟩, ?_, ?_⟩
    · intro S hs
      have est := h.miss S hs
      rw [pow_zero, Nat.cast_one, one_mul, mul_one, countMiss, last_sum] at est
      exact est.trans (by linarith only [r.one])
    · intro S hs
      rcases eq_empty_or_nonempty S with empty | nonempty
      · subst S
        simp [zero, no_edges]
      have est := h.edge S hs
      rw [pow_zero, Nat.cast_one, one_mul, mul_one, countEdges, last_sum] at est
      have low : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr nonempty
      have slack := mul_le_mul_of_nonneg_right r.big (Nat.cast_nonneg (α := ℝ) S.card)
      exact est.trans (by linarith only [low, slack])

end Finish
end
end MultiTotal.Round
