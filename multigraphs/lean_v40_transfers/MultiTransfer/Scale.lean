import MultiTransfer.Rate
import MultiTransfer.Targets

/-! Uniform budget choice. The number of vertices, the two
distributions, and the test sets play no role in this threshold. -/

namespace MultiTotal.Walk

open Finset Stage
open scoped Classical
noncomputable section

variable {γ ε N τ τ₂ κ ν θ z : ℝ} {n : ℕ}

set_option maxHeartbeats 1500000 in
theorem Targets.prices (t : Targets τ τ₂ κ ν θ z)
    (gp : 0 < γ) (ep : 0 < ε) (np : 1 ≤ N) (hn : 0 < n) :
    ∃ D : ℕ, ∀ d ≥ D, 5 ≤ d ∧ ∃ m k q : ℕ,
    ∀ r ≤ d, d ≤ 2*r → ∀ u : ℝ, γ*d/5 ≤ u →
    ∀ {V P : Type} [DecidableEq V] [Fintype P]
      (M : Fin r → Finset V) (S : Finset V) (W : Finset (Finset V)) (f : P → V → ℝ),
      Tests d N θ z M S W f →
      Prices d r n (10^8) ε u (2*10^8*(d:ℝ)^((1:ℝ)/3)) (allowance d)
        γ τ τ₂ κ ν M S W f m k q (d+2) θ z := by
  obtain ⟨A,k,weighted⟩ := t.weighted
  obtain ⟨B,visit⟩ := visit_budget gp ep np n
  refine ⟨max A B,?_⟩
  intro d hd
  obtain ⟨m,ws⟩ := weighted d ((max_le_iff.mp hd).1)
  obtain ⟨q,vs⟩ := visit d ((max_le_iff.mp hd).2)
  refine ⟨ws.large,m,k,q,?_⟩
  intro r rd half u low V P _ _ M S W f test
  have v := vs r rd u low
  refine ⟨hn,half,rd,by positivity,ep,by positivity,by unfold allowance; positivity,
    t.pos.le,t.tn,t.low,t.small,ws.big,v.pairs,v.threshold,v.scale,test.incidence,?_,
    v.points,v.watch,ws.inc,ws.guard,t.cut,test.nn,test.mass,test.rows,test.tiny,
    ws.fee,ws.room⟩
  intro c Y hy
  have up : 0 ≤ u := (by positivity : 0 ≤ γ*d/5).trans low
  refine le_trans ?_ v.sets
  exact mul_le_mul_of_nonneg_left (add_le_add (test.starts c Y hy)
    (mul_le_mul_of_nonneg_right (test.size Y hy) (by unfold visitCost; positivity))) (by norm_num)

end
end MultiTotal.Walk
