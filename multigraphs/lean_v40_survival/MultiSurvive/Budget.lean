import MultiSurvive.Gap
import MultiSurvive.Loss
import MultiAttach.Branch

/-! A common size threshold for the reserve estimates and the
odd-set argument. It can be increased after the host gap is fixed. -/

namespace MultiTotal.Stage

open Filter TotalColoring.Split

noncomputable def price (d : ℕ) : ℝ := 2 + 7*(d:ℝ)^((7:ℝ)/8)

structure Budget (p d N k : ℕ) (θ γ η β : ℝ) : Prop where
  scale : Attach.Scale p d (θ/100000) γ η
  pos : 0 < θ
  small : θ ≤ 1
  bp : 0 < β
  bs : β ≤ 1/2
  size : (p:ℝ) ≤ 2*γ*d
  order : p ≤ N*d
  gap : 46 * err d + 3 ≤ β / 2 * k
  outer : 16 + 3*(d:ℝ)^((7:ℝ)/8) ≤ θ*γ*d/40
  power : 2 ≤ β*k/2 - price d
  room : 16*(θ/100000)*p + (k:ℝ)/10000 + 7 ≤ k - price d
  spare : (k:ℝ) - price d ≤ p

theorem budget_eventually {N : ℕ} (size : 2 ≤ N) {θ γ η β : ℝ}
    (tp : 0 < θ) (ts : θ ≤ 1) (gp : 0 < γ) (gl : γ ≤ 1)
    (en : 0 ≤ η) (tiny : η ≤ γ^4/10^12) (bp : 0 < β) (bs : β ≤ 1/2) :
    ∀ᶠ d : ℕ in atTop, ∀ p k : ℕ, Even p → γ*d ≤ p → (p:ℝ) ≤ 2*γ*d →
      γ*d/5 ≤ k → (k:ℝ) ≤ γ*d/4 → Budget p d N k θ γ η β := by
  obtain ⟨A,big⟩ := exists_nat_ge (200200/γ)
  obtain ⟨B,high⟩ := exists_nat_ge (400000/(θ*γ))
  filter_upwards [survival_scale tp gp, survival_scale bp gp,
    reserve_gap_scale bp gp, eventually_ge_atTop A, eventually_ge_atTop B]
    with d hs hb cut hd he
  intro p k even low upper kl kh
  have large := (div_le_iff₀' gp).mp (big.trans (Nat.cast_le.mpr hd))
  have room := (div_le_iff₀' (mul_pos tp gp)).mp (high.trans (Nat.cast_le.mpr he))
  have dd := Nat.cast_nonneg (α := ℝ) d
  have nn := Nat.cast_nonneg (α := ℝ) k
  have pow : 2 ≤ β*k/2 - price d := by
    unfold price
    linarith only [hb.2,hb.1,mul_le_mul_of_nonneg_left kl bp.le]
  have pad : p ≤ N*d := by
    have ns : (2:ℝ) ≤ N := by exact_mod_cast size
    have eq : (p:ℝ) ≤ (N:ℝ)*d := by
      linarith only [upper,mul_le_mul_of_nonneg_right gl dd,mul_le_mul_of_nonneg_right ns dd]
    exact_mod_cast eq
  refine ⟨⟨even,by positivity,by linarith only [ts],?_,gp,gl,en,tiny,large,low⟩,
    tp,ts,bp,bs,upper,pad,cut k kl,hs.2,pow,?_,?_⟩
  · linarith only [room,mul_le_mul_of_nonneg_left low tp.le]
  · linarith only [pow,mul_le_mul_of_nonneg_right bs nn,upper,kl,large,
      mul_le_mul_of_nonneg_right ts (Nat.cast_nonneg (α := ℝ) p)]
  · unfold price
    linarith only [hs.1,kh,low,large]

end MultiTotal.Stage
