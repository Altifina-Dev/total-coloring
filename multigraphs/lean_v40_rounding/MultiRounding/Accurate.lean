import MultiRounding.Sample
import MultiRounding.Lists

/-! Simultaneous estimates on a list of length 2^m in each color.
The initial error is at most one unit after division by list length. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype C] [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {F : C → Finset E} {w : C → E → ℝ} {b : C → V → ℝ}
  {T : Finset (Finset V)} {W : Finset (Finset E)} {X : Finset V}
  {d m p : ℕ} {L : ℝ}

structure Accurate (G : Graph V E) (F : C → Finset E) (w : C → E → ℝ) (b : C → V → ℝ)
    (T : Finset (Finset V)) (W : Finset (Finset E)) (X : Finset V) (d : ℕ) (L : ℝ)
    (m : ℕ) (M : C → Fin (2 ^ m) → Finset E) : Prop where
  sub : ∀ c i, M c i ⊆ F c
  thin : ∀ c i, G.Matching (M c i)
  miss : ∀ S ∈ T, |listSum M (fun A => losses (G.view A) S) -
    ((2 ^ m : ℕ) : ℝ) * goal b S| ≤ ((2 ^ m : ℕ) : ℝ) + 16 * err (d * 2 ^ m)
  use : ∀ R ∈ W, |listSum M (fun A => ((A ∩ R).card:ℝ)) -
    ((2 ^ m : ℕ) : ℝ) * target w R| ≤ ((2 ^ m : ℕ) : ℝ) + 16 * err (d * 2 ^ m)
  edge : ∀ S ⊆ X, (S.card : ℝ) ≤ L * d →
    |listSum M (fun A => edges (G.view A) S) - ((2 ^ m : ℕ) : ℝ) * target w (G.inside S)| ≤
      ((2 ^ m : ℕ) : ℝ) + (20 / 3) * Real.sqrt L * eighth (d * 2 ^ m) * S.card

theorem start_lists (laws : ∀ c, Law G (F c) (w c) (b c)) (T : Finset (Finset V))
    (W : Finset (Finset E)) (X : Finset V) (d : ℕ) (L : ℝ) :
    ∃ (m : ℕ) (M : C → Fin (2 ^ m) → Finset E), Accurate G F w b T W X d L m M := by
  let v : ℝ := Fintype.card V
  let e : ℝ := Fintype.card E
  let D := (Fintype.card C : ℝ) * (v + e) + 1
  let ε := 1 / D
  have vn : 0 ≤ v := Nat.cast_nonneg _
  have en : 0 ≤ e := Nat.cast_nonneg _
  have dp : 0 < D := by unfold D; positivity
  have ep : 0 < ε := one_div_pos.mpr dp
  have fit (z : ℝ) (hz : z ≤ v + e) : (Fintype.card C : ℝ) * z * ε ≤ 1 := by
    unfold ε
    rw [← mul_div_assoc, mul_one, div_le_one dp]
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  choose n ready using fun c => samples (laws c) ep
  let m := univ.sup n
  choose M bounds using fun c => ready c m (le_sup (f := n) (mem_univ c))
  have kp : 0 ≤ (2 : ℝ) ^ m := by positivity
  have used (R : Finset E) :
      |listSum M (fun A => ((A ∩ R).card:ℝ)) - 2 ^ m * target w R| ≤ 2 ^ m :=
    initial_sum (fun c => usage (M c) R) (fun c => ∑ f ∈ R, w c f)
      kp (fit e (le_add_of_nonneg_left vn)) (fun c => (bounds c).2.2 R)
  refine ⟨m, M, fun c i => ((bounds c).1 i).1, fun c i => ((bounds c).1 i).2, ?_, ?_, ?_⟩
  · intro S _
    have est := initial_sum (fun c => ∑ i, losses (G.view (M c i)) S) (fun c => ∑ x ∈ S, b c x)
      kp (fit v (le_add_of_nonneg_right en)) (fun c => (bounds c).2.1 S)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact est.trans (le_add_of_nonneg_right (by unfold Split.err; positivity))
  · intro R _
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (used R).trans (le_add_of_nonneg_right (by unfold Split.err; positivity))
  · intro S _ _
    have row (c i) : edges (G.view (M c i)) S = ((M c i ∩ G.inside S).card:ℝ) := by
      rw [G.view_edges ((bounds c).1 i).2]
      apply congrArg (fun Z : Finset E => (Z.card:ℝ))
      ext f
      simp only [mem_inter, and_comm]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    unfold listSum
    simp_rw [row]
    exact (used (G.inside S)).trans (le_add_of_nonneg_right (by unfold eighth; positivity))

omit [Fintype V] in
theorem Accurate.budget {M : C → Fin (2 ^ m) → Finset E}
    (h : Accurate G F w b T W X d L m M) (r : Ready d p L) {S : Finset V} (hs : S ∈ T)
    (bound : goal b S ≤ 1001 * d) :
    listSum M (fun A => losses (G.view A) S) ≤ 2000 * ((d * 2 ^ m : ℕ) : ℝ) := by
  let k := 2 ^ m
  have pos : 0 < k := by unfold k; positivity
  have main := (abs_le.mp (h.miss S hs)).2
  have old := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) k)
  have spare := mul_le_mul_of_nonneg_left r.reserve (Nat.cast_nonneg (α := ℝ) k)
  have pow := err_super d k pos
  change listSum M (fun A => losses (G.view A) S) - (k : ℝ) * goal b S ≤ (k : ℝ) + 16 * err (d * k) at main
  change listSum M (fun A => losses (G.view A) S) ≤ 2000 * ((d * k : ℕ) : ℝ)
  rw [Nat.cast_mul]
  linarith only [main, old, spare, pow]

end
end MultiTotal.Rounding
