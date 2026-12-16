import MultiTotalNext.DenseCores

/-! Only the distinguished and tested parts carry contact weights.
Their order bound is independent of the maximum order of the other cores. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ z a θ : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

theorem target_two (concl : X.Conclusions c θ) :
    ∀ s ∈ (X.later.absorb (X.later.tests c)).targets G D X.A, s.card ≤ 2*D := by
  have dn : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have near (s : Finset V) (size : |(s.card:ℝ) - D| ≤ 2*c.ρ*D) : s.card ≤ 2*D := by
    have le : (s.card:ℝ) ≤ 2*D := by
      linarith only [(abs_le.mp size).2,mul_le_mul_of_nonneg_right c.width dn,dn]
    exact_mod_cast le
  intro s hs
  rcases ((X.later.absorb (X.later.tests c)).mem_targets.mp hs) with old | ⟨i,test,rfl⟩
  · exact near s (concl.1 s old).1
  by_cases tight : (X.later.absorb (X.later.tests c)).tight i
  · exact near _ (((concl.2.1 i).2.2.1 test tight).1)
  have size := ((concl.2.1 i).2.2.2.1 test tight).2.1
  have rho : 0 ≤ c.ρ :=
    (show 0 ≤ 4*rate N n by unfold rate; positivity).trans (c.scale.trans c.spread)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [size,dn,mul_nonneg rho dn]

end MultiTotal.Graph.Extraction
