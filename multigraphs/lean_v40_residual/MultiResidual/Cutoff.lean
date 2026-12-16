import MultiTotalNext.FirstProposition

/-! Choose the fixed first-core and contact parameters, then the
cutoffs for the extraction. The type sequence may be chosen after n.
The extra degree bounds for the early coloring are kept separate. -/

namespace MultiTotal.Residual

open Filter Graph Graph.Selection

variable {μ N : ℕ} {χ c₀ lam ρ w θ η k : ℝ}

structure CutoffBounds (μ : ℕ) (χ c₀ ℓ ρ w : ℝ) : Prop where
  holes : 0 < χ
  wp : 0 < w
  scale : 160*w ≤ c₀
  small : c₀ ≤ 1/10000
  lam : ℓ ≤ c₀/4
  order : ρ ≤ ℓ
  width : 100*w ≤ ρ
  tiny : 100*w ≤ χ^3/100
  beta : w^2 ≤ χ
  pairs : 2*ρ ≤ fixedScale μ^2
  degree : c₀ ≤ 1/(100*μ:ℝ)
  init : c₀ ≤ 0.0005
  unit : 100*w ≤ 1

theorem cutoff_intervals (mp : 4 ≤ μ) (cp : 0 < χ) :
    ∃ a : ℝ, 0 < a ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ a →
      ∃ l : ℝ, 0 < l ∧ ∀ lam : ℝ, 0 < lam → lam ≤ l →
        ∃ b : ℝ, 0 < b ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ b →
          ∃ t : ℝ, 0 < t ∧ ∀ w : ℝ, 0 < w → w ≤ t →
            CutoffBounds μ χ c₀ lam ρ w := by
  have pos : 0 < μ := by omega
  have sp := (fixedScale_bounds mp).1
  refine ⟨min (1/10000) (1/(100*μ:ℝ)),by positivity,?_⟩
  intro c₀ hp hc
  obtain ⟨small,degree⟩ := le_min_iff.mp hc
  refine ⟨c₀/4,by positivity,?_⟩
  intro lam lp hl
  refine ⟨min lam (fixedScale μ^2/2),by positivity,?_⟩
  intro ρ rp hr
  obtain ⟨order,pairs⟩ := le_min_iff.mp hr
  refine ⟨min (ρ/100) (min (χ^3/10000) χ),by positivity,?_⟩
  intro w wp hw
  obtain ⟨bound,rest⟩ := le_min_iff.mp hw
  obtain ⟨tiny,top⟩ := le_min_iff.mp rest
  have unit : 100*w ≤ 1 := by linarith only [bound,order,hl,small]
  refine ⟨cp,wp,by linarith only [bound,order,hl,wp],small,hl,order,
    by linarith only [bound],by linarith only [tiny],?_,by linarith only [pairs],
    degree,by linarith only [small],unit⟩
  rw [pow_two]
  exact (mul_le_of_le_one_right wp.le (by linarith only [unit] : w ≤ 1)).trans top

theorem CutoffBounds.later (h : CutoffBounds μ χ c₀ lam ρ w) (ts : θ ≤ ρ) :
    2*θ ≤ 1/(100*μ:ℝ) ∧ 2*θ ≤ 0.0005 := by
  have le : 2*θ ≤ c₀ := by linarith only [ts,h.order,h.lam,h.wp,h.scale]
  exact ⟨le.trans h.degree,le.trans h.init⟩

theorem cutoff_prepare (mp : 4 ≤ μ) (np : 8 ≤ N) (cp : 0 < χ) (wp : 0 < w)
    (scale : 160*w ≤ c₀) (small : c₀ ≤ 1/10000) (hl : lam ≤ c₀/4)
    (order : ρ ≤ lam) (width : 100*w ≤ ρ) (tiny : 100*w ≤ χ^3/100)
    (beta : w^2 ≤ χ) (pairs : 2*ρ ≤ fixedScale μ^2)
    (tp : 0 < θ) (ts : θ ≤ ρ) (ep : 0 < η) (kp : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Cutoffs N n, c.ρ = ρ ∧ c.lam = lam ∧ c.θ = θ ∧
      3*rate N n ≤ η ∧ 3*rate N n ≤ 100*w ∧
      ∀ α : ℕ → ℝ, (∀ j, 3 ≤ j → 0 < α j) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ D₀ : ℕ,
          ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
            (D : ℕ), D₀ ≤ D → G.delta ≤ D → G.mu ≤ μ →
            ∃ X : G.Extraction D n N J α w c₀ β k, X.FixedConclusions c (fixedScale μ) χ := by
  have pos : 0 < μ := by omega
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let b := min (η/3) (min w (min (θ/4) (θ/(2*μ:ℝ))))
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max (10/k) ((N:ℝ)/b))
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop 0] with n hn pn
  have big := hn₀.trans_le (Nat.cast_le.mpr hn)
  have size := (div_lt_iff₀ kp).mp ((le_max_left _ _).trans_lt big)
  have cost := (div_lt_iff₀ bp).mp ((le_max_right _ _).trans_lt big)
  have rt : rate N n ≤ b := by
    rw [rate,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith only [cost]
  obtain ⟨e,rest⟩ := le_min_iff.mp rt
  obtain ⟨contact,rest'⟩ := le_min_iff.mp rest
  obtain ⟨sc,extra⟩ := le_min_iff.mp rest'
  have loss : 1/(n:ℝ) ≤ rate N n := le_mul_of_one_le_left (by positivity) one
  let c : Cutoffs N n := ⟨ρ,lam,θ,by linarith only [order,hl,small],by linarith only [sc],
    ts,order,by linarith only [hl,small],by linarith only [loss,sc,tp]⟩
  have bound : 3*rate N n ≤ 100*w := by linarith only [contact,wp]
  refine ⟨c,rfl,rfl,rfl,by linarith only [e],bound,?_⟩
  intro α ap
  exact proposition_14_1 mp pn (by omega) α ap c w c₀ k χ (by linarith only [size]) wp
    scale small hl width bound cp tiny beta
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < (2*μ:ℝ))).mp extra) pairs

theorem CutoffBounds.prepare (h : CutoffBounds μ χ c₀ lam ρ w)
    (mp : 4 ≤ μ) (np : 8 ≤ N) (tp : 0 < θ) (ts : θ ≤ ρ) (ep : 0 < η) (kp : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Cutoffs N n, c.ρ = ρ ∧ c.lam = lam ∧ c.θ = θ ∧
      3*rate N n ≤ η ∧ 3*rate N n ≤ 100*w ∧
      ∀ α : ℕ → ℝ, (∀ j, 3 ≤ j → 0 < α j) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ D₀ : ℕ,
          ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
            (D : ℕ), D₀ ≤ D → G.delta ≤ D → G.mu ≤ μ →
            ∃ X : G.Extraction D n N J α w c₀ β k, X.FixedConclusions c (fixedScale μ) χ :=
  cutoff_prepare mp np h.holes h.wp h.scale h.small h.lam h.order h.width h.tiny h.beta
    h.pairs tp ts ep kp

end MultiTotal.Residual
