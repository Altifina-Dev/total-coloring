import MultiTotalNext.RoundTrace

/-!
# Starting the dyadic rounding

Approximate events on sets of named edges before passing to simple
supports. This allows different probabilities for every edge, including
parallel copies. The dyadic estimates are adapted from v66 RoundApprox
and RoundInitial.
-/

namespace MultiTotal.Round

open Finset TotalColoring TotalColoring.Round
open scoped Classical
noncomputable section

variable {m : ℕ} {ε : ℝ}

private theorem frequency_sum {X : Type} [Fintype X] (p : Fin (2 ^ m) → X → Prop)
    (q : X → ℝ) (nn : 0 ≤ ε) (close : ∀ x, |freq (m := m) (fun i => p i x) - q x| ≤ ε)
    (T : Finset X) :
    |(∑ i, ∑ x ∈ T, if p i x then (1 : ℝ) else 0) - 2 ^ m * (∑ x ∈ T, q x)| ≤
      2 ^ m * ((Fintype.card X : ℝ) * ε) := by
  have pos : 0 < (2 : ℝ) ^ m := by positivity
  have point (x : X) :
      |(∑ i, if p i x then (1 : ℝ) else 0) - 2 ^ m * q x| ≤ 2 ^ m * ε := by
    calc
      _ = |(2 : ℝ) ^ m * (freq (m := m) (fun i => p i x) - q x)| := by
        rw [sum_boole, mul_sub, freq, mul_div_cancel₀ _ pos.ne']
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos pos]
        exact mul_le_mul_of_nonneg_left (close x) pos.le
  rw [sum_comm, Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => point x).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ T)) nn) pos.le

variable {V C E : Type} [Fintype C] [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {F : C → Finset E} {w : C → E → ℝ} {b : ℝ}

structure Law (G : Graph V E) (F : Finset E) (w : E → ℝ) (b : ℝ) : Prop where
  dist : ∃ p : Finset E → ℝ, Edmonds.Marginals w p ∧
    (∀ M, 0 < p M → M ⊆ F ∧ G.Matching M) ∧
    ∀ x, (∑ M, if G.star M x = ∅ then p M else 0) = b

def expected (G : Graph V E) (w : C → E → ℝ) (S : Finset V) : ℝ :=
  ∑ c, ∑ e ∈ G.inside S, w c e

theorem samples {U : Finset E} {u : E → ℝ} (law : Law G U u b) (ep : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ M : Fin (2 ^ m) → SimpleGraph V,
      (∀ i, M i ≤ G.view U ∧ Thin (M i)) ∧
      (∀ S : Finset V, |(∑ i, losses (M i) S) - 2 ^ m * (b * S.card)| ≤
        2 ^ m * ((Fintype.card V : ℝ) * ε)) ∧
      ∀ S : Finset V, |(∑ i, Split.edges (M i) S) - 2 ^ m * (∑ e ∈ G.inside S, u e)| ≤
        2 ^ m * ((Fintype.card E : ℝ) * ε) := by
  obtain ⟨p, ⟨nn, total, edges⟩, good, miss⟩ := law.dist
  obtain ⟨n, ready⟩ := dyadic p nn total ep
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨M, active, close⟩ := ready m hm
  have ok (i) := good _ (active i)
  refine ⟨fun i => G.view (M i), fun i => ⟨G.view_mono (ok i).1, G.view_thin (ok i).2⟩, ?_, ?_⟩
  · intro S
    have est (x : V) :
        |freq (m := m) (fun i => free (G.view (M i)) x) - b| ≤ ε := by
      have z := close (univ.filter fun L => G.star L x = ∅)
      rw [sum_filter, miss] at z
      simpa [freq, G.view_free] using z
    have q := frequency_sum (m := m) (fun i => free (G.view (M i))) (fun _ => b) ep.le est S
    rw [sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ) b] at q
    simpa only [losses, sum_boole] using q
  · intro S
    have est (e : E) :
        |freq (m := m) (fun i => e ∈ M i) - u e| ≤ ε := by
      have z := close (univ.filter fun L => e ∈ L)
      rw [sum_filter, edges] at z
      simp [freq] at z ⊢
      convert z using 1
      congr!
    have q := frequency_sum (m := m) (fun i e => e ∈ M i) u ep.le est (G.inside S)
    have row (i) : Split.edges (G.view (M i)) S =
        ∑ e ∈ G.inside S, if e ∈ M i then (1 : ℝ) else 0 := by
      rw [G.view_edges (ok i).2, sum_boole, filter_mem_eq_inter]
      congr!
    simp_rw [row]
    convert q using 1
    congr!

private theorem initial_sum (f g : C → ℝ) {k z ε : ℝ} (pos : 0 ≤ k)
    (small : (Fintype.card C : ℝ) * z * ε ≤ 1)
    (point : ∀ c, |f c - k * g c| ≤ k * (z * ε)) :
    |(∑ c, f c) - k * (∑ c, g c)| ≤ k := by
  rw [Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => point c).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, mul_left_comm, ← mul_assoc (Fintype.card C : ℝ)]
  exact mul_le_of_le_one_right pos small

theorem start_lists (laws : ∀ c, Law G (F c) (w c) b) (T : Finset (Finset V)) (d : ℕ) (L : ℝ) :
    ∃ (m : ℕ) (M : C → Fin (2 ^ m) → SimpleGraph V),
      Accurate (fun c => G.view (F c)) T d (expected G w) b L m M := by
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
  refine ⟨m, M, fun c i => ((bounds c).1 i).1, fun c i => ((bounds c).1 i).2, ?_, ?_⟩
  · intro S _
    have est := initial_sum (fun c => ∑ i, losses (M c i) S) (fun _ => b * S.card)
      kp (fit v (le_add_of_nonneg_right en)) (fun c => (bounds c).2.1 S)
    rw [sum_const, nsmul_eq_mul, card_univ] at est
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact est.trans (le_add_of_nonneg_right (by unfold Split.err; positivity))
  · intro S _
    have est := initial_sum (fun c => ∑ i, Split.edges (M c i) S) (fun c => ∑ f ∈ G.inside S, w c f)
      kp (fit e (le_add_of_nonneg_left vn)) (fun c => (bounds c).2.2 S)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact est.trans (le_add_of_nonneg_right (by unfold eighth; positivity))

end
end MultiTotal.Round
