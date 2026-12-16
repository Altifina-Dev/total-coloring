import MultiRounding.Accurate
import MultiRounding.Flat

/-! The invariant survives halving with the same constants as
Lemma 7.3. Apply the scalar recurrence twice, for misses and for
the usage of individual tests. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype C] [Fintype V] [Fintype E] [DecidableEq E]
  [DecidableEq V] [DecidableEq C] {G : Graph V E} {F : C → Finset E}
  {w : C → E → ℝ} {b : C → V → ℝ} {T : Finset (Finset V)} {W : Finset (Finset E)}
  {X : Finset V} {d m p μ : ℕ} {L : ℝ}

structure Conditions (G : Graph V E) (F : C → Finset E) (b : C → V → ℝ)
    (T : Finset (Finset V)) (W : Finset (Finset E)) (X : Finset V) (d p μ : ℕ) : Prop where
  card : Fintype.card C ≤ d
  overlap : Overlap G F X μ
  small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2
  few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p
  singles : ∀ x, {x} ∈ T
  bound : ∀ S ∈ T, goal b S ≤ 1001 * d
  size : ∀ R ∈ W, 3 * (scope G R).card ≤ d ^ 2
  readers : ∀ x, (W.filter fun R => x ∈ scope G R).card ≤ d ^ p
  single : ∀ R ∈ W, ∀ c, ∀ A ⊆ F c, G.Matching A → (A ∩ R).card ≤ 1

theorem Accurate.shorten {M : C → Fin (2 ^ (m+1)) → Finset E}
    (h : Accurate G F w b T W X d L (m+1) M) (r : Ready d (p+1) L)
    (halves : ∀ k : ℕ, 0 < k → HalfAt (d*k) p μ)
    (a : Conditions G F b T W X d p μ) :
    ∃ J : C → Fin (2 ^ m) → Finset E, Accurate G F w b T W X d L m J := by
  let k := 2 ^ (m+1)
  have kp : 0 < k := by unfold k; positivity
  have eq : k = 2 * 2 ^ m := pow_succ' _ _
  have count : 2 * Fintype.card (C × Fin (2 ^ m)) ≤ d * k := by
    rw [Fintype.card_prod, Fintype.card_fin, eq, Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_right _ a.card
  have cap (S) (hs : S ∈ T) := h.budget r hs (a.bound S hs)
  simp only [listSum_parts] at cap
  have thin (u : Bool) (x) : G.Matching (part M u x) := by
    obtain ⟨i, e⟩ := part_mem M u x
    rw [e]
    exact h.thin _ _
  have one (u : Bool) (R) (hr : R ∈ W) (x) : (part M u x ∩ R).card ≤ 1 :=
    a.single R hr x.1 _ (part_le M F h.sub u x) (thin u x)
  have more := Nat.le_mul_of_pos_right d kp
  obtain ⟨N, inside, miss, used, vol⟩ :=
    HalfAt.flat (halves k kp) G (part M true) (part M false) X T W kp
      (thin true) (thin false) count (paired_load M h.sub a.overlap)
      (fun x => (a.few x).trans (Nat.pow_le_pow_left more _)) cap
      (fun x => (a.readers x).trans (Nat.pow_le_pow_left more _)) (one true) (one false)
      (fun S hs => (a.small S hs).trans (Nat.pow_le_pow_left more _))
      (fun R hr => (a.size R hr).trans (Nat.pow_le_pow_left more _)) a.singles
  let J (c : C) (i : Fin (2 ^ m)) := N (c, i)
  have value (f : Finset E → ℝ) : listSum J f = ∑ i, f (N i) := by
    rw [Fintype.sum_prod_type]
    rfl
  have h0 : ((0 : ℕ) : ℝ) ≤ L * d := by
    rw [Nat.cast_zero]
    exact mul_nonneg r.lp.le (Nat.cast_nonneg _)
  have fee := (r.allowance k 0 kp h0).1
  refine ⟨J, fun c i => (inside (c,i)).1.trans (union_subset (part_le M _ h.sub _ _)
    (part_le M _ h.sub _ _)), fun c i => (inside (c,i)).2, ?_, ?_, ?_⟩
  · intro S hs
    have old := h.miss S hs
    rw [pow_succ'] at old
    refine miss_step r.pos (by positivity) old ?_
    rw [← eq, value, listSum_parts]
    exact (miss S hs).trans (by linarith only [fee])
  · intro R hr
    have old := h.use R hr
    rw [pow_succ'] at old
    refine miss_step r.pos (by positivity) old ?_
    rw [← eq, value, listSum_parts]
    exact (used R hr).trans (by linarith only [fee])
  · intro S sub hs
    have old := h.edge S sub hs
    rw [pow_succ'] at old
    refine edge_step r.pos (by positivity) (Nat.cast_nonneg _) old ?_
    rw [← eq, value, listSum_parts]
    have room := mul_le_mul_of_nonneg_right (r.allowance k _ kp hs).2
      (Nat.cast_nonneg (α := ℝ) S.card)
    have z := (vol S sub).trans room
    linarith only [z]

end
end MultiTotal.Rounding
