import TotalColoring.FlowTailRate

/-! The paper's contact cutoff works simultaneously for the link
and for the two contact estimates. This choice precedes the entry
bound, the schedule and the graph degree. -/

namespace TotalColoring.Flow

open Real Selection

structure TailBase (w θ ν : ℝ) : Prop where
  wp : 0 < w
  pos : 0 < ν
  ht : 0 < θ
  tiny : 100*w ≤ θ^3/100
  beta : w^2 ≤ θ
  small : w^2 ≤ 1
  few : 40*θ ≤ ν
  close : 12800*θ ≤ ν^2
  mean : 2*(100*w) ≤ ν/4
  size : 100*w ≤ 1
  avg : 8*(200*w)*(log (1/(w^2/10000000000000))+2) ≤ ν/(16 * exp 1)
  decay : exp (-(1*ν)/(16*θ)) / θ ≤
    (w^2)^2 / (200 * lambdaBeta ((w^2)^2) (w^2/10000000000000))

theorem tail_small {ν : ℝ} (hp : 0 < ν) (hl : ν ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 0 < w → w ≤ c → TailBase w (tailTheta w) ν := by
  let B := min (1/10^32 : ℝ) ((ν/(16 * exp 1))/(1600*(10000000000000+3)))
  obtain ⟨c, cp, bound⟩ := tail_log_small (12800/ν^2) B (by unfold B; positivity)
  refine ⟨c, cp, ?_⟩
  intro w wp wc
  let t := log (1/w^2)
  obtain ⟨one, big, small⟩ := bound w wp wc
  obtain ⟨low, avg⟩ := le_min_iff.mp small
  have tp : 0 < t := zero_lt_one.trans_le one
  have pay : 12800 ≤ ν^2*t := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp big
  have sq : ν^2 ≤ ν := by nlinarith only [hp,hl]
  have step (k : ℕ) (hk : 1 ≤ k) : t ≤ t^k :=
    (pow_one t).symm.trans_le (pow_le_pow_right₀ one hk)
  have wide : 144 ≤ ν*t^7 := (show (144:ℝ) ≤ 12800 by norm_num).trans
    (pay.trans (mul_le_mul sq (step _ (by decide)) tp.le hp.le))
  have ratio : 12800 * tailTheta w ≤ ν^2 := by
    change 12800 * (1/t^8) ≤ ν^2
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    exact pay.trans (mul_le_mul_of_nonneg_left (step _ (by decide)) (sq_nonneg _))
  have thr : 0 < tailTheta w := by change 0 < 1/t^8; positivity
  have close : w ≤ tailTheta w := by
    change w ≤ 1/t^8
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide : 8 ≤ 24)) wp.le).trans
      (low.trans (by norm_num))
  have wl : w ≤ 1 := by linarith only [close, ratio, sq, hl, thr]
  have w2 : w^2 ≤ w := by nlinarith only [wp, wl]
  refine ⟨wp, hp, thr, ?_, w2.trans close, w2.trans wl, ?_, ratio, ?_, ?_,
    tail_mean wp one rfl avg, tail_rate wp one rfl wide low⟩
  · change 100*w ≤ (1/t^8)^3/100
    rw [div_pow, one_pow, ← pow_mul, le_div_iff₀ (by norm_num),
      le_div_iff₀ (by positivity)]
    change w*t^24 ≤ 1/10^32 at low
    change 100*w*100*t^24 ≤ 1
    linarith only [low]
  · linarith only [ratio, sq, thr]
  · linarith only [close, ratio, sq, thr]
  · linarith only [close, ratio, sq, hl, thr]

end TotalColoring.Flow
