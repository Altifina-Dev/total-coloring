import TotalColoring.RoundGap
import TotalColoring.RoundRemainder

/-! Reserve one factor of the trimmed even graph. Its complement
inherits the same counting error, with the opposite deviation from
the trimmed total. Both estimates include the loss from trimming. -/

namespace TotalColoring.Reserve

open Finset Split Round SimpleGraph
open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {d N t : ℕ} {L : ℝ}

omit [DecidableEq V] in
private theorem class_trim (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (sub : T ≤ G) (lab : V → V → I) (x : V) (i : I) (j : ℕ)
    (trimmed : G.degree x ≤ T.degree x + 2 * 2 ^ j) :
    |(classCount T lab x i : ℝ) / 2 ^ j - (classCount G lab x i : ℝ) / 2 ^ j| ≤ 2 := by
  let p (y : V) := lab x y = i
  have inc : T.neighborFinset x ⊆ G.neighborFinset x :=
    fun y hy => (G.mem_neighborFinset x y).mpr (sub ((T.mem_neighborFinset x y).mp hy))
  have low : classCount T lab x i ≤ classCount G lab x i :=
    card_le_card (filter_subset_filter p inc)
  have high : classCount G lab x i ≤ classCount T lab x i + 2 * 2 ^ j := by
    have a := card_filter_add_card_filter_not (s := G.neighborFinset x) p
    have b := card_filter_add_card_filter_not (s := T.neighborFinset x) p
    have c := card_le_card (filter_subset_filter (fun y => ¬ p y) inc)
    rw [card_neighborFinset_eq_degree] at a b
    change ((G.neighborFinset x).filter p).card ≤ ((T.neighborFinset x).filter p).card + 2 * 2 ^ j
    omega
  have lo : (classCount T lab x i : ℝ) ≤ classCount G lab x i := by exact_mod_cast low
  have hi : (classCount G lab x i : ℝ) ≤ classCount T lab x i + 2 * 2 ^ j := by exact_mod_cast high
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ j),
    div_le_iff₀ (by positivity), abs_of_nonpos (sub_nonpos.mpr lo)]
  linarith only [hi]

private theorem counts {a b x y e : ℝ} {j : ℕ} (mono : b ≤ a) (loss : a - b ≤ e / 2)
    (sum : y + x = b) (near : |x - b / 2 ^ j| ≤ 43 / 2 * e) :
    |x - (1 / (2 : ℝ) ^ j) * a| ≤ 22 * e ∧
    |y - (1 - 1 / (2 : ℝ) ^ j) * a| ≤ 22 * e := by
  have nn : 0 ≤ (a - b) / 2 ^ j := div_nonneg (sub_nonneg.mpr mono) (by positivity)
  have le : (a - b) / 2 ^ j ≤ a - b :=
    div_le_self (sub_nonneg.mpr mono) (one_le_pow₀ (by norm_num))
  obtain ⟨low, high⟩ := abs_le.mp near
  rw [abs_le, abs_le]
  simp only [div_eq_mul_inv] at nn le low high ⊢
  constructor <;> constructor <;> linarith only [low, high, nn, le, loss, sum, mono]

theorem jump_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree t) (even : Even t) (split : Divides I L d)
    (cap : (N : ℝ) ≤ L * d) (high : t ≤ d) (lab : V → V → I) (j k : ℕ)
    (ke : Even k) (pos : 0 < k) (lo : 2 ^ j * k ≤ t) (hi : t < 2 ^ j * (k + 2))
    (lg : (Real.log d) ^ 5 ≤ k) (budget : 2 * ((2 ^ j : ℕ) : ℝ) ≤ err d / 2) :
    ∃ (R H : SimpleGraph V) (_ : DecidableRel R.Adj) (_ : DecidableRel H.Adj),
      R ≤ G ∧ H ≤ G ∧ Disjoint R H ∧ R.IsRegularOfDegree k ∧ H.IsRegularOfDegree (2 ^ j * k - k) ∧
      (∀ x i, |(classCount R lab x i : ℝ) - (classCount G lab x i : ℝ) / 2 ^ j| ≤ 4) ∧
      (∀ S : Finset V, S.card ≤ N →
        |edges R S - (1 / (2 : ℝ) ^ j) * edges G S| ≤ 22 * err d * S.card) ∧
      (∀ S : Finset V, S.card ≤ N →
        |edges H S - (1 - 1 / (2 : ℝ) ^ j) * edges G S| ≤ 22 * err d * S.card) := by
  obtain ⟨T, dt, sub, rt⟩ := trim G reg even (ke.mul_left _) lo
  obtain ⟨C, inst, F, df, card, part, cov, _⟩ :=
    split.many cap j pos ke lg (lo.trans high) T rt lab
  obtain ⟨c⟩ : Nonempty C := Fintype.card_pos_iff.mp (by rw [card]; positivity)
  let R := F c
  have inc : R ≤ T := fun x y h => (cov x y).mpr ⟨c, h⟩
  have rr : R.IsRegularOfDegree k := (part c).1
  have rh : (T \ R).IsRegularOfDegree (2 ^ j * k - k) := by
    intro x
    have eq := degree_sub T R inc x
    rw [rr x, rt x] at eq
    omega
  refine ⟨R, T \ R, df c, inferInstance, inc.trans sub, fun _ _ h => sub h.1,
    SimpleGraph.disjoint_left.mpr (fun _ _ h e => e.2 h), rr, rh, ?_, ?_⟩
  · intro x i
    have trimmed : G.degree x ≤ T.degree x + 2 * 2 ^ j := by
      rw [reg x, rt x]
      rw [Nat.mul_add] at hi
      omega
    obtain ⟨low, upper⟩ := abs_le.mp (class_trim G T sub lab x i j trimmed)
    have close := abs_le.mp ((part c).2.1 x i)
    unfold R
    exact abs_le.mpr ⟨by linarith only [low, close.1], by linarith only [upper, close.2]⟩
  · have kd : k ≤ d := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ j)).trans (lo.trans high)
    have both (S : Finset V) (hs : S.card ≤ N) := by
      have sn := Nat.cast_nonneg (α := ℝ) S.card
      have loss : edges G S - edges T S ≤ err d * S.card / 2 := by
        refine (trim_loss G T sub reg rt hi.le S).trans ?_
        have bound : ((2 ^ j : ℕ) : ℝ) ≤ err d / 2 := by
          linarith only [budget, Nat.cast_nonneg (α := ℝ) (2 ^ j)]
        linarith only [mul_le_mul_of_nonneg_right bound sn]
      have near : |edges R S - edges T S / 2 ^ j| ≤ 43 / 2 * (err d * S.card) := by
        refine ((part c).2.2 S hs).trans ?_
        linarith only [mul_le_mul_of_nonneg_right (err_mono kd) sn]
      exact counts (edges_mono sub S) loss (edges_sub T R inc S) near
    refine ⟨fun S hs => ?_, fun S hs => ?_⟩
    · simpa only [mul_assoc] using (both S hs).1
    · simpa only [mul_assoc] using (both S hs).2

end TotalColoring.Reserve
