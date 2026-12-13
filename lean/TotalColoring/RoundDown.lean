import TotalColoring.RoundInvariant
import TotalColoring.RoundFlat
import TotalColoring.RoundAllowance
import TotalColoring.RoundRecurrence

/-! Uniform bounds for every list length. The test size condition
allows any fixed constant times the original degree for large d. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

structure Ready (d p : ℕ) (L : ℝ) : Prop where
  pos : 0 < d
  lp : 0 < L
  one : 1 ≤ err d
  reserve : 1 + 16 * err d ≤ 999 * d
  big : 3 ≤ Real.sqrt L * eighth d
  halves : ∀ k : ℕ, 0 < k → HalfAt (d * k) p
  allowance : ∀ k s : ℕ, 0 < k → (s : ℝ) ≤ L * d →
    2 * (cost p : ℝ) ≤ err (d * k) ∧
    Real.sqrt (2 * ((d*k : ℕ) : ℝ)) + Real.sqrt (s * ((k:ℝ) * err (d*k))) + 2 * cost p ≤
      2 * (3/5) * Real.sqrt L * eighth (d*k)

theorem ready (p : ℕ) (L : ℝ) (lp : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, Ready d p L := by
  obtain ⟨i, hi⟩ := reserve L lp
  obtain ⟨j, hj⟩ := halving p
  obtain ⟨k, hk⟩ := allowance (cost p) L lp
  refine ⟨max (max i j) (max k 1), ?_⟩
  intro d hd
  obtain ⟨ij, kl⟩ := max_le_iff.mp hd
  obtain ⟨one, small, big⟩ := hi d ((le_max_left _ _).trans ij)
  refine ⟨(le_max_right _ _).trans kl, lp, one, small, big, ?_, hk d ((le_max_left _ _).trans kl)⟩
  exact fun t ht => hj _ ((le_max_right _ _).trans (ij.trans (Nat.le_mul_of_pos_right _ ht)))

variable {V C : Type} [Fintype C] {F : C → SimpleGraph V} {T : Finset (Finset V)}
    {a b L : ℝ} {d m p : ℕ}

theorem Good.budget {M : C → Fin (2 ^ m) → SimpleGraph V}
    (h : Good F T d a b L m M) (r : Ready d p L) {S : Finset V} (hs : S ∈ T)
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

theorem Good.shorten {M : C → Fin (2 ^ (m+1)) → SimpleGraph V}
    (h : Good F T d a b L (m+1) M) (r : Ready d p L)
    (card : Fintype.card C ≤ d) (sep : Pairwise fun i j => Disjoint (F i) (F j))
    (small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (singles : ∀ x, {x} ∈ T) (bound : ∀ S ∈ T, goalMiss C b S ≤ 1001 * d) :
    ∃ J : C → Fin (2 ^ m) → SimpleGraph V, Good F T d a b L m J := by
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
    (side_load M F h.sub sep x y).trans (by omega)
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

end
end TotalColoring.Round
