import MultiEntry.First
import TotalColoring.RestoreScalePowers

/-! Initial allowances in Proposition 14.3. The bound for the number of
representatives is affine in the degree. Only its slope contributes to
the limiting allowance, along with the charges for the original imbalance
and the assigned high vertices. -/

namespace MultiTotal.Entry

open Division Filter TotalColoring.Split
open scoped Topology
noncomputable section

def numberRate (μ : ℕ) (η θ : ℝ) : ℝ :=
  12000 * (μ:ℝ) * (2*η + 2*Real.sqrt η + 2*η/θ) + 2*η

def allowanceLimit (μ : ℕ) (η θ : ℝ) : ℝ :=
  2*η + numberRate μ η θ + 33*(μ:ℝ)*η

theorem number_linear (μ : ℕ) {η θ : ℝ} (tp : 0 < θ) (en : 0 ≤ η)
    {s : ℕ} (sp : 0 < s) :
    numberBound μ s (2*η*s^2) θ = 24000*(μ:ℝ) + numberRate μ η θ * s := by
  have pos : 0 < (s:ℝ) := Nat.cast_pos.mpr sp
  have root : Real.sqrt (2*(2*η*(s:ℝ)^2)) = 2*Real.sqrt η*s := by
    rw [show 2*(2*η*(s:ℝ)^2) = (2*Real.sqrt η*s)^2 by
      rw [mul_pow,mul_pow,Real.sq_sqrt en]; ring]
    exact Real.sqrt_sq (by positivity)
  have pay : 2*η*(s:ℝ)^2/s = 2*η*s := by
    rw [div_eq_iff pos.ne']
    ring
  have reps : 2*η*(s:ℝ)^2/(θ*s) = 2*η/θ*s := by
    rw [div_eq_iff (mul_pos tp pos).ne']
    field_simp
  rw [numberBound,root,pay,reps,numberRate]
  ring

theorem allowance_small (μ : ℕ) {θ b : ℝ} (tp : 0 < θ) (bp : 0 < b) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 ≤ η → η ≤ η₀ → allowanceLimit μ η θ < 2*b/3 := by
  let c := 4 + 33*(μ:ℝ) + 12000*(μ:ℝ)*(4 + 2/θ)
  have cp : 0 < c := by unfold c; positivity
  refine ⟨min 1 ((b/3/c)^2),by positivity,?_⟩
  intro η en small
  obtain ⟨el,es⟩ := le_min_iff.mp small
  have low : η ≤ Real.sqrt η := Real.le_sqrt_of_sq_le (by nlinarith only [en,el])
  have upper : Real.sqrt η ≤ b/3/c := Real.sqrt_le_iff.mpr ⟨by positivity,es⟩
  have div := div_le_div_of_nonneg_right low tp.le
  calc
    allowanceLimit μ η θ ≤ c * Real.sqrt η := by
      unfold allowanceLimit numberRate c
      simp only [div_eq_mul_inv] at div ⊢
      linarith only [low,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) μ),
        mul_le_mul_of_nonneg_left div (Nat.cast_nonneg (α := ℝ) μ)]
    _ ≤ b/3 := (le_div_iff₀' cp).mp upper
    _ < 2*b/3 := by linarith only [bp]

private theorem allowance_eq (μ : ℕ) {η θ : ℝ} (tp : 0 < θ) (en : 0 ≤ η)
    {s : ℕ} (sp : 0 < s) :
    allowance μ s η (numberBound μ s (2*η*s^2) θ) =
      (allowanceLimit μ η θ * s + 24000*μ + 40*μ*err s) / ((s:ℝ)-1) := by
  rw [allowance,fee,number_linear μ tp en sp,Nat.cast_sub sp,Nat.cast_one,allowanceLimit]
  unfold TotalColoring.EvenHost.error err
  ring

theorem allowance_tendsto (μ : ℕ) {η θ : ℝ} (tp : 0 < θ) (en : 0 ≤ η) :
    Tendsto (fun s : ℕ => allowance μ s η (numberBound μ s (2*η*s^2) θ))
      atTop (𝓝 (allowanceLimit μ η θ)) := by
  have nn : 0 ≤ allowanceLimit μ η θ := by unfold allowanceLimit numberRate; positivity
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    refine eventually_atTop.mpr ⟨2,fun s hs => ?_⟩
    have sp : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s from hs)
    refine hr.trans_le ?_
    rw [allowance_eq μ tp en (by omega),le_div_iff₀ (sub_pos.mpr sp)]
    have cost : 0 ≤ 24000*(μ:ℝ) + 40*μ*err s := by unfold err; positivity
    linarith only [nn,cost]
  intro r hr
  let m := (24040*(μ:ℝ) + r)/(r - allowanceLimit μ η θ)
  let c := 1 + max 2 m
  have cm : m < c := by unfold c; linarith only [le_max_right (2:ℝ) m]
  obtain ⟨D,large⟩ := TotalColoring.Restore.scale_powers c
    (by unfold c; linarith only [le_max_left (2:ℝ) m])
  refine eventually_atTop.mpr ⟨max D 2,fun s hs => ?_⟩
  obtain ⟨hd,big⟩ := max_le_iff.mp hs
  obtain ⟨_,ep,_,pay,_⟩ := large s hd
  have sp : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s from big)
  have rp : 0 < r := nn.trans_lt hr
  have cost := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sub_pos.mpr hr)).mp cm)
    (zero_lt_one.trans_le ep)
  have cover := mul_le_mul_of_nonneg_right pay (sub_nonneg.mpr hr.le)
  have base := le_mul_of_one_le_right (show 0 ≤ 24000*(μ:ℝ) + r by positivity) ep
  rw [allowance_eq μ tp en (by omega),div_lt_iff₀ (sub_pos.mpr sp)]
  linarith only [base,cost,cover]

theorem budget_eventually {μ : ℕ} {η θ b : ℝ} (tp : 0 < θ) (en : 0 ≤ η)
    (room : allowanceLimit μ η θ < 2*b/3) :
    ∀ᶠ s : ℕ in atTop, allowance μ s η (numberBound μ s (2*η*s^2) θ) ≤ 2*b/3 :=
  ((tendsto_order.mp (allowance_tendsto μ tp en)).2 _ room).mono fun _ h => h.le

theorem core_cost_eventually (p μ : ℕ) (z : ℝ) {θ η : ℝ} (tp : 0 < θ) (en : 0 ≤ η) :
    ∀ᶠ s : ℕ in atTop,
      numberBound μ s (2*η*s^2) θ * (a₁ p z + 5) ≤ s*(Real.log s)^3 := by
  let c := (24000*(μ:ℝ) + numberRate μ η θ) * |a₁ p z + 5|
  obtain ⟨D,large⟩ := exists_nat_ge (Real.exp (max 1 c))
  refine eventually_atTop.mpr ⟨D,fun s hs => ?_⟩
  have size := large.trans (Nat.cast_le.mpr hs)
  have sp := (Real.exp_pos _).trans_le size
  have one : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from Nat.cast_pos.mp sp)
  have lg : max 1 c ≤ Real.log s := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log sp]
  have budget := (max_le_iff.mp lg).2.trans (le_self_pow₀ (max_le_iff.mp lg).1
    (by decide : (3:ℕ) ≠ 0))
  rw [number_linear μ tp en (Nat.cast_pos.mp sp)]
  calc
    _ ≤ (24000*(μ:ℝ) + numberRate μ η θ * s) * |a₁ p z + 5| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by unfold numberRate; positivity)
    _ ≤ (s:ℝ) * c := by
      unfold c
      linarith only [mul_le_mul_of_nonneg_right one
        (show 0 ≤ 24000*(μ:ℝ) * |a₁ p z + 5| by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left budget sp.le

end
end MultiTotal.Entry
