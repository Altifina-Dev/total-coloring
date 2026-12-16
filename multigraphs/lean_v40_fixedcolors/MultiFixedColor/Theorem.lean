import MultiFixedColor.Cores
import MultiFixedColor.Inputs
import MultiAssemble.Theorem

/-! Theorem 1.6. For fixed multiplicity, make every choice
through the tolerances of the list theorem before fixing a
graph. The reduction from parallel edges uses the odd cut
condition on the regular instance. -/

namespace MultiTotal

open Filter Graph Graph.Selection
open scoped Classical

set_option maxHeartbeats 6500000 in
theorem fixed_regular {μ : ℕ} (mp : 4 ≤ μ) :
    ∀ᶠ d : ℕ in atTop, ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.delta = d → (∀ v, G.deg v = d) → G.OddCuts → G.mu ≤ μ →
        G.chi ≤ d+2 := by
  obtain ⟨tp,tl,_⟩ := fixedScale_bounds mp
  obtain ⟨a₀,ap,q,qp,qs,choices⟩ := FixedColor.choices mp tp tl
  obtain ⟨N,j,a,l,ρ,w,ν,κ,δ,z,θ,θ₂,b,η,k,np,al,wp,width,wl,rp,rl,hp,hg,gl,pay,owner,
    rows,uniform⟩ := FixedColor.inputs mp ap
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

/-- For each fixed multiplicity bound the threshold is uniform
in the order of the finite loopless multigraph. -/
theorem theorem_1_6 : Theorem16 := by
  apply theorem16_of_larger
  intro m _
  obtain ⟨D,work⟩ := eventually_atTop.1 (fixed_regular (μ := max m 4) (le_max_right _ _))
  refine ⟨D,?_⟩
  intro V E _ _ G reg _ mu large cuts
  exact work G.delta large G rfl reg cuts (mu.trans (le_max_left _ _))

end MultiTotal
