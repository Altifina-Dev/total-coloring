import MultiMain.StageDirected

/-! The two neighborhood tests account for multiplicity. The tests may
use the original neighborhoods even after some names have been removed.
For a boundary test, the size bound is the original boundary degree,
including the auxiliary matching, counted with multiplicity. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {D : Finset E}

def toward (G : Graph V E) (D : Finset E) (x y : V) :=
  (G.star D x).filter fun e => G.other x e = y

def Covers (G : Graph V E) (D : Finset E) (T : Finset (Finset V)) (y : V) (s : ℕ) :=
  ∃ A ∈ T, ∃ B ∈ T, A.card + B.card ≤ s ∧
    ∀ x, (toward G D x y).card ≤ (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0)

def pointRate (d N r : ℕ) (γ : ℝ) :=
  12 * (r:ℝ) / (N * γ * d) + 102 * err d / (γ * d)

variable [Fintype V] {m : V → ℕ} {S : V → Finset E}
    {d N r s : ℕ} {γ b : ℝ} {T : Finset (Finset V)}

theorem enter_mean (D : Finset E) (Y : Finset V)
    (inc : ∀ x, ∀ e ∈ S x, G.Inc x e) (bp : 0 < b) :
    expected S m b (enter G D Y) ≤
      (∑ y ∈ Y, ∑ x, (m x : ℝ) * (toward G D x y).card) / b := by
  rw [expected, le_div_iff₀ bp, sum_mul, sum_comm (s := Y)]
  refine sum_le_sum fun x _ => ?_
  have split : ((S x).filter (enter G D Y x)).card ≤ ∑ y ∈ Y, (toward G D x y).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := Y) (t := toward G D x))
    intro e he
    obtain ⟨hs, hd, hy⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨_, hy, mem_filter.mpr ⟨G.mem_star.mpr ⟨hd, inc _ _ hs⟩, rfl⟩⟩
  rw [mul_right_comm, div_mul_cancel₀ _ bp.ne', ← mul_sum, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr split) (by positivity)

theorem leave_mean (D : Finset E) (Y : Finset V) (c : V → ℕ)
    (inc : ∀ x, ∀ e ∈ S x, G.Inc x e) (bp : 0 < b)
    (bound : ∀ x ∈ Y, (G.star D x).card ≤ c x) :
    expected S m b (leave D Y) ≤ (∑ x ∈ Y, (m x : ℝ) * c x) / b := by
  rw [expected, le_div_iff₀ bp, sum_mul, ← Fintype.sum_ite_mem Y]
  apply sum_le_sum
  intro x _
  by_cases hx : x ∈ Y
  · have sub : (S x).filter (leave D Y x) ⊆ G.star D x := by
      intro e he
      obtain ⟨hs, hd, _⟩ := mem_filter.mp he
      exact G.mem_star.mpr ⟨hd, inc _ _ hs⟩
    simp only [hx, ↓reduceIte]
    rw [mul_right_comm, div_mul_cancel₀ _ bp.ne']
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card sub).trans (bound x hx)))
      (by positivity)
  · have out : (S x).filter (leave D Y x) = ∅ :=
      eq_empty_of_forall_notMem fun _ h => hx (mem_filter.mp h).2.2
    simp [out, hx]

def MissBound (T : Finset (Finset V)) (m : V → ℕ) (r N d : ℕ) :=
  ∀ A ∈ T, ∑ x ∈ A, (m x : ℝ) ≤ r * (A.card : ℝ) / ((N * d : ℕ) : ℝ) + 17 * err d

theorem Covers.sum {y : V} (cover : Covers G D T y s) (miss : MissBound T m r N d) :
    ∑ x, (m x : ℝ) * (toward G D x y).card ≤
      r * (s : ℝ) / ((N * d : ℕ) : ℝ) + 34 * err d := by
  obtain ⟨A, ha, B, hb, size, row⟩ := cover
  have cmp : ∑ x, (m x : ℝ) * (toward G D x y).card ≤
      (∑ x ∈ A, (m x : ℝ)) + ∑ x ∈ B, (m x : ℝ) := by
    rw [← Fintype.sum_ite_mem A, ← Fintype.sum_ite_mem B, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (row x))
      (Nat.cast_nonneg (α := ℝ) (m x))
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simpa [hA, hB, mul_two] using h
  have size' : (A.card : ℝ) + B.card ≤ s := by exact_mod_cast size
  have cap := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left size' (Nat.cast_nonneg (α := ℝ) r))
      (Nat.cast_nonneg (α := ℝ) (N*d))
  rw [mul_add, add_div] at cap
  linarith only [cmp, cap, miss A ha, miss B hb]

theorem test_mean (Y : Finset V) (inc : ∀ x, ∀ e ∈ S x, G.Inc x e)
    (gp : 0 < γ) (dp : 0 < d) (np : 0 < N) (miss : MissBound T m r N d)
    (cov : ∀ y ∈ Y, Covers G D T y d) :
    expected S m (γ*d/3) (enter G D Y) ≤ pointRate d N r γ * Y.card := by
  apply (enter_mean D Y inc (by positivity)).trans
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (fun y hy => (cov y hy).sum miss)) (by positivity)) ?_
  rw [sum_const, nsmul_eq_mul, mul_div_assoc, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold pointRate
  push_cast
  field_simp
  nlinarith only [show 0 ≤ (r:ℝ) * d by positivity]

variable [Fintype E] [DecidableEq E] {A : Finset E} {t j : ℕ} {M : Fin r → Finset E}

omit [Fintype V] in
theorem Picked.missBound (pick : Picked G A T d N j t r γ M) :
    MissBound T (Round.missed G M) r N d := by
  intro Y hy
  linarith only [(abs_le.mp (pick.misses Y hy)).2]

end
end MultiTotal.Stage
