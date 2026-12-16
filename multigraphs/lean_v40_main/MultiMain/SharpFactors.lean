import MultiMain.SharpRaw

/-! The construction of RoundReserve.factors with its extra estimate
retained. In particular the sharp bound and the induced estimates
belong to the same piece of the partition. -/

namespace MultiTotal.Factor

open Finset TotalColoring TotalColoring.Split TotalColoring.Reserve
open scoped Classical
noncomputable section

private theorem sharp_estimates {a b x y e : ℝ} {j : ℕ} (mono : b ≤ a) (loss : a - b ≤ e / 2)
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

theorem sharp_factors (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (j : ℕ) (hj : 2 ≤ j) (β L : ℝ) (bp : 0 < β) (le : β ≤ 1) (lp : 0 < L) :
    ∃ B : ℕ, ∀ d ≥ B, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E) (A : Finset E) (lab : V → E → I) {t N : ℕ},
      (∀ x, (G.star A x).card = t) → Even t → t ≤ d → d ≤ t + 1 → (N : ℝ) ≤ L*d →
      Initial G A d N β →
      ∃ (R H : Finset E) (k h : ℕ), Factors G A R H lab d N j k h β ∧ Sharp G A R lab j := by
  obtain ⟨B, split⟩ := MultiTotal.Factor.division I L lp
  obtain ⟨C, scale'⟩ := Reserve.scale j β bp
  refine ⟨max B C, ?_⟩
  intro d hd V E _ _ _ _ G A lab t N reg even td dt cap start
  obtain ⟨db, dc⟩ := max_le_iff.mp hd
  obtain ⟨k, ke, lo, hi⟩ := TotalColoring.Round.even_floor t j
  obtain ⟨lg, pos, budget, limit⟩ := scale' d dc t k dt lo hi
  obtain ⟨T, sub, rt⟩ := trim G reg even (ke.mul_left _) lo
  obtain ⟨P, inst, F, card, part, cov, _⟩ :=
    Divides.many (split d db) cap j pos ke lg (lo.trans td) G rt lab
  obtain ⟨c⟩ : Nonempty P := Fintype.card_pos_iff.mp (by rw [card]; positivity)
  let R := F c
  have inc : R ⊆ T := fun e he => (cov e).mpr ⟨c, he⟩
  let H := T \ R
  have rr : ∀ x, (G.star R x).card = k := (part c).reg
  have rh (x) : (G.star H x).card = 2 ^ j * k - k := by
    have eq := star_sub G inc x
    rw [rr x, rt x] at eq
    unfold H
    omega
  have extra (x) : (G.star (A \ T) x).card < 2 * 2 ^ j := by
    have h := star_sub G sub x
    rw [rt, reg] at h
    rw [Nat.mul_add] at hi
    omega
  have kd : k ≤ d := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ j)).trans (lo.trans td)
  have both (S : Finset V) (hs : S.card ≤ N) := by
    have sn := Nat.cast_nonneg (α := ℝ) S.card
    have sum := count_sub G sub S
    have mono : count G T S ≤ count G A S := by
      exact Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl sub))
    have loss : count G A S - count G T S ≤ err d * S.card / 2 := by
      have z := count_cap G (A \ T) S (fun x _ => (extra x).le)
      rw [Nat.cast_mul, Nat.cast_ofNat] at z
      have e := mul_le_mul_of_nonneg_right budget sn
      linarith only [z, e, sum, mul_nonneg (show 0 ≤ err d by unfold err; positivity) sn]
    have near : |count G R S - count G T S / 2 ^ j| ≤ 43 / 2 * (err d * S.card) := by
      refine ((part c).dev S hs).trans ?_
      linarith only [mul_le_mul_of_nonneg_right (err_mono kd) sn]
    exact sharp_estimates mono loss (count_sub G inc S) near
  have smallR (S : Finset V) (hs : S.card ≤ N) :
      |count G R S - share j * count G A S| ≤ 22 * err d * S.card := by
    simpa only [share, mul_assoc] using (both S hs).1
  have smallH (S : Finset V) (hs : S.card ≤ N) :
      |count G H S - (1 - share j) * count G A S| ≤ 22 * err d * S.card := by
    simpa only [H, share, mul_assoc] using (both S hs).2
  have ds := degrees hj ke td dt lo hi
  obtain ⟨sp, sl⟩ := share_small hj
  have sharp : Sharp G A R lab j := (part c).sharp sub reg rt hi
  refine ⟨R,H,k,2^j * k - k,?_,sharp⟩
  refine ⟨ds, inc.trans sub, sdiff_subset.trans sub, apart_diff T R,
    rr, rh, ?_, sharp.classes, smallR, smallH, ?_, ?_⟩
  · intro x
    unfold H
    rw [union_sdiff_of_subset inc]
    exact extra x
  · have one : (1:ℝ) ≤ ((2^j:ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ (2:ℕ)^j by exact Nat.one_le_pow _ _ (by decide))
    exact inherit_gap G (σ := share j) start bp le sp.le (by linarith only [sl]) le_rfl
      (by linarith only [ds.low, one]) limit smallR
  · exact inherit_gap G start bp le (show 0 ≤ 1 - share j by linarith only [sl])
      (by linarith only [sp]) ds.kh (by linarith only [ds.restLow]) limit smallH

end
end MultiTotal.Factor
