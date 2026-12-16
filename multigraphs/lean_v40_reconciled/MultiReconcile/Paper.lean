import MultiReconcile.Linked
import MultiReconcile.Protection
import MultiReconcile.StopParameters
import MultiReconcile.Two
import MultiFixedColor.Paper

/-! Choose the incidence and slot allowances inside the intervals
for the trades. The thresholds for the extraction size and degree
then work for every graph in the resulting family. -/

namespace MultiTotal.FixedColor

open Filter Graph Slots TotalColoring.Flow

set_option maxHeartbeats 2100000 in
theorem inputs_reconciled {μ : ℕ} (mp : 4 ≤ μ) {a₀ : ℝ} (ap : 0 < a₀) :
    ∃ (N j : ℕ) (a l ρ w ν κ δ z θ θ₂ b η k : ℝ), 3 ≤ N ∧ 10*(N+1)*μ ≤ j ∧ a ≤ a₀ ∧ 0 < w ∧
      100*w ≤ a/400 ∧ w^2 ≤ 1/100 ∧ 0 < ρ ∧ ρ ≤ 1/100 ∧ 0 < θ ∧ θ ≤ 20*z ∧
      20*z ≤ 1 ∧ 2*b ≤ w ∧ OwnerScale a charge w (fixedScale μ) l ∧
      (∀ᶠ n : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, 20*z*d ≤ p →
        RowScale d p a w (fixedScale μ) l ρ ν θ θ₂ (3*Selection.rate N n)) ∧
      FixedTrade.Uniform μ N j a l ρ w (tailTheta w) ν κ δ z θ θ₂ b η k := by
  obtain ⟨tp,tl,_⟩ := fixedScale_bounds mp
  have cp : 0 < (charge:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 7) charge_large)
  obtain ⟨A,pa,start⟩ := FixedTrade.parameters_printed mp
  obtain ⟨a,pos,ha⟩ := exists_between
    (show 0 < min A (min a₀ (min (fixedScale μ/100)
      ((fixedScale μ)^2/(10^10*((charge:ℝ)+10))))) by positivity)
  simp only [lt_min_iff] at ha
  obtain ⟨base,upper,save,pay⟩ := ha
  have saving : 100*a ≤ fixedScale μ := by linarith only [save]
  have row : 10^10*a*((charge:ℝ)+10) ≤ (fixedScale μ)^2 := by
    linarith only [(lt_div_iff₀' (by positivity)).mp pay]
  obtain ⟨L,pl,second⟩ := start _ pos base.le
  let l := min L (a/4)
  have lp : 0 < l := by unfold l; positivity
  have la : l ≤ a/4 := min_le_right _ _
  have lt : l ≤ fixedScale μ := by linarith only [la,saving,pos]
  obtain ⟨S,ps,third⟩ := second l lp (min_le_left _ _)
  let ρ := min S (l/100)
  have rp : 0 < ρ := by unfold ρ; positivity
  have close : ρ ≤ l/100 := min_le_right _ _
  have rs : ρ ≤ 1/100 := by linarith only [close,lt,tl]
  let ν := l/20
  have vp : 0 < ν := by unfold ν; positivity
  have light : 20*ν ≤ l := le_of_eq (by unfold ν; ring)
  have vl : ν ≤ 1 := by linarith only [light,lt,tl]
  obtain ⟨W,pw,fourth⟩ := third ρ rp (min_le_left _ _) ν vp vl 1 zero_lt_one
  obtain ⟨w,wp,hw⟩ := exists_between
    (show 0 < min W (min (ρ/100) (fixedScale μ*l^2/(10^10*(charge:ℝ)))) by positivity)
  simp only [lt_min_iff] at hw
  obtain ⟨baseW,smallW,costW⟩ := hw
  have spread : 100*w ≤ ρ := by linarith only [smallW]
  have tiny : 100*w ≤ a/400 := by linarith only [spread,close,la]
  have sq : w^2 ≤ 1/100 :=
    (pow_le_pow_left₀ wp.le (show w ≤ 1/10 by linarith only [spread,rs]) 2).trans (by norm_num)
  have owners : OwnerScale a charge w (fixedScale μ) l :=
    ⟨pos,tp,tl,lp,lt,wp.le,row,((lt_div_iff₀' (by positivity)).mp costW).le⟩
  obtain ⟨_,z,zp,_,gl,_,N₀,j₀,T,k,κ,δ,pT,_,_,Tz,fifth⟩ := fourth _ wp baseW.le
  let θ := min T (a/2)
  have hp : 0 < θ := by unfold θ; positivity
  have scale : 2*θ ≤ a := by linarith only [show θ ≤ a/2 from min_le_right _ _]
  have mp' : 0 < μ := by omega
  let θ₂ := θ/(10^5*(μ:ℝ))
  have hp' : 0 < θ₂ := by unfold θ₂; positivity
  let N := max N₀ 3
  let j := max j₀ (10*(N+1)*μ)
  obtain ⟨B,pB,sixth⟩ := fifth θ hp (min_le_left _ _) j (le_max_left _ _)
  let b := min B (w/2)
  have bp : 0 < b := by unfold b; positivity
  have low : 2*b ≤ w := by linarith only [show b ≤ w/2 from min_le_right _ _]
  obtain ⟨η,ep,last⟩ := sixth N (le_max_left _ _) b bp (min_le_left _ _)
  exact ⟨N,j,a,l,ρ,w,ν,κ,δ,z,θ,θ₂,b,η,k,le_max_right _ _,le_max_right _ _,upper.le,wp,tiny,sq,rp,rs,hp,
    (min_le_left _ _).trans Tz,by linarith only [gl],low,owners,
    row_scales N owners wp vp.le light close spread scale saving hp' (by positivity),
    last η ep le_rfl⟩

end MultiTotal.FixedColor

/-! Theorem 1.6. For fixed multiplicity, make every choice
through the tolerances of the list theorem before fixing a
graph. The reduction from parallel edges uses the odd cut
condition on the regular instance. -/

namespace MultiTotal

open Filter Graph Graph.Selection
open scoped Classical

set_option maxHeartbeats 6500000 in
theorem fixed_regular_reconciled {μ : ℕ} (mp : 4 ≤ μ) :
    ∀ᶠ d : ℕ in atTop, ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.delta = d → (∀ v, G.deg v = d) → G.OddCuts → G.mu ≤ μ →
        G.chi ≤ d+2 := by
  obtain ⟨tp,tl,_⟩ := fixedScale_bounds mp
  obtain ⟨a₀,ap,q,qp,qs,choices⟩ := FixedColor.choices mp tp tl
  obtain ⟨N,j,a,l,ρ,w,ν,κ,δ,z,θ,θ₂,b,η,k,np,_,al,wp,width,wl,rp,rl,hp,hg,gl,pay,owner,
    rows,uniform⟩ := FixedColor.inputs_reconciled mp ap
  have ch := choices a owner.positive al
  obtain ⟨α,positive,terms⟩ := FixedColor.terms N mp wp wl tp tl hp hg gl rp rl q qp qs
  unfold FixedTrade.Uniform at uniform
  obtain ⟨n,hr,c,rho,lam,theta,_,_,start⟩ := (rows.and uniform).exists
  obtain ⟨J,_,β,_,_,make⟩ := start α positive
  obtain ⟨D,threshold⟩ := ch.eventually N J w
  filter_upwards [hr,terms J,make,eventually_ge_atTop D] with d row test work hd
  obtain ⟨r,p,pal,build⟩ := work
  intro V E _ _ G degree reg cuts mult
  obtain ⟨X,concl,geo,B,k',num,painted⟩ := build degree reg cuts mult
  have sc := row p num.localScale.pal
  obtain ⟨A,f,col⟩ := X.fixed_colors c B concl reg tp.le pay test.typed geo num painted
  rw [← rho] at test
  rw [← rho,← lam,← theta] at sc
  exact X.finish_fixed c concl reg sc col np wp width mult pal test ch (threshold d hd)

/-- It remains to construct the coloring at higher fixed multiplicity
on regular graphs satisfying the odd cut condition. -/
theorem theorem16_of_larger_reconciled
    (step : ∀ m : ℕ, 3 ≤ m → ∃ D : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
        (∀ v, G.deg v = G.delta) → 3 ≤ G.mu → G.mu ≤ m → D ≤ G.delta → G.OddCuts →
          G.chi ≤ G.delta + 2) : Theorem16 := by
  obtain ⟨d,_,two⟩ := theorem_1_3_reconciled
  apply theorem16_of_parallel
  intro m _
  obtain ⟨D,work⟩ := step (max m 3) (le_max_right _ _)
  refine ⟨max D d,?_⟩
  intro V E _ _ G reg _ mu large cuts
  by_cases low : G.mu ≤ 2
  · exact two G low (by omega)
  exact work G reg (by omega) (by omega) (by omega) cuts

/-- For each fixed multiplicity bound the threshold is uniform
in the order of the finite loopless multigraph. -/
theorem theorem_1_6_reconciled : Theorem16 := by
  apply theorem16_of_larger_reconciled
  intro m _
  obtain ⟨D,work⟩ := eventually_atTop.1 (fixed_regular_reconciled (μ := max m 4) (le_max_right _ _))
  refine ⟨D,?_⟩
  intro V E _ _ G reg _ mu large cuts
  exact work G.delta large G rfl reg cuts (mu.trans (le_max_left _ _))

end MultiTotal

namespace MultiTotal

/-- All four results with their original specifications. -/
theorem reconciled_results : Theorem13 ∧ Theorem14 ∧ Theorem15 ∧ Theorem16 :=
  ⟨theorem_1_3_reconciled, theorem_1_4, theorem_1_5, theorem_1_6_reconciled⟩

end MultiTotal
