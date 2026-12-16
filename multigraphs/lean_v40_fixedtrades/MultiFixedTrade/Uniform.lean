import MultiFixedTrade.Host
import MultiFixedTrade.Geometry
import MultiFixedTrade.Palette

/-! A single eventual degree threshold, independent of graph
order, for the painting after the exchanges. -/

namespace MultiTotal.FixedTrade

open Filter Graph Graph.Selection
open scoped Classical
noncomputable section

section Reserve

open Finset TotalColoring.Host

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ θ₁ z θ₂ η : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    {R : Setup B (C.support G Q reg) p}

variable [DecidableRel G.underlying.Adj] {r late : ℕ} {b κ δ q w ν : ℝ}
    {Z : Finset V} {H : Finset (Finset V)}

private theorem reserve_degree (res : Residual.Late R Z H r late j z b κ δ q w ν) :
    ∃ k' : ℕ, |(k':ℝ)-5*z*d| ≤ 1 := by
  obtain ⟨k',_,h',_⟩ := res
  exact ⟨k',h'.near⟩

end Reserve

set_option maxHeartbeats 1500000 in
def Uniform (μ N j : ℕ) (c₀ lam ρ w q ν κ δ z₀ θ₁ θ₂ b η k : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ c : Cutoffs N n, c.ρ = ρ ∧ c.lam = lam ∧ c.θ = θ₁ ∧
    3*rate N n ≤ η ∧ 3*rate N n ≤ 100*w ∧
    ∀ α : ℕ → ℝ, (∀ a, 3 ≤ a → 0 < α a) →
      ∃ m : ℕ, 3 ≤ m ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧
        ∀ᶠ d : ℕ in atTop, ∃ r p : ℕ, r+p = d+2 ∧
          ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
            [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj],
            G.delta = d → (∀ x, G.deg x = d) → G.OddCuts → G.mu ≤ μ →
            ∃ X : G.Extraction d n N m α w c₀ β k, X.FixedConclusions c (fixedScale μ) q ∧
              let T := X.later.tests c
              let O := (X.later.absorb T).exterior G d
              let H := (X.later.absorb T).targets G d X.A
              Geometry (X.grouping T) G (X.smallPart c) O H d p μ θ₁ η b w ∧
              ∃ (Z : X.Host T μ j (β/8) (3*b) θ₁ η (θ₁*(20*z₀))) (k' : ℕ),
                Numeric (⌈400/(θ₁*(20*z₀))⌉₊+8) μ N d r p k' z₀ θ₁ θ₂ (β/8) b η κ δ ∧
                Painted (B := Z.packing) (Q := Z.Q) (X.smallPart c) O H
                  r p θ₁ θ₂ z₀ b η κ δ q w ν

variable {μ N j l : ℕ} {c₀ lam ρ w q ν κ δ z θ₁ θ₂ b η k : ℝ}

set_option maxHeartbeats 4200000 in
theorem uniform (h : Residual.Uniform μ N j c₀ lam ρ w q ν κ δ z θ₁ b η k)
    (cut : Residual.CutoffBounds μ q c₀ lam ρ w)
    (palette : Palette w q ν z l) (lp : 1 ≤ l)
    (mp : 4 ≤ μ) (np : 3 ≤ N) (zp : 0 < z) (gl : 20*z ≤ 1/2)
    (small : 2*(20*z) < fixedScale μ/4) (tp : 0 < θ₁) (short : θ₁ < 1)
    (room : 2*θ₁ ≤ fixedScale μ*(20*z)/100) (eq : θ₂ = θ₁/(10^5*(μ:ℝ)))
    (ep : 0 < η) (tiny : η ≤ (20*z)^4/10^12)
    (mass : 4*η ≤ b) (pay : η ≤ (b*(20*z)/10000)^2)
    (trade : ((μ:ℝ)+1)*b ≤ θ₂*(20*z)) (fee : κ+4*δ ≤ (20*z)/10000)
    (el : η ≤ 1) (cap : 10^5*(μ:ℝ)*Real.sqrt η/θ₁ ≤ b) :
    Uniform μ N j c₀ lam ρ w q ν κ δ z θ₁ θ₂ b η k := by
  unfold Uniform
  filter_upwards [h] with n hn
  obtain ⟨c,rho,la,th,rate₁,rate₂,start⟩ := hn
  refine ⟨c,rho,la,th,rate₁,rate₂,?_⟩
  intro α ap
  obtain ⟨m,ml,β,bp,bl,run⟩ := start α ap
  refine ⟨m,ml,β,bp,bl,?_⟩
  have pos : 0 < θ₁*(20*z) := by positivity
  have all := numeric (⌈400/(θ₁*(20*z))⌉₊+8) mp (show 1 ≤ N by omega) zp gl small
    tp short room eq (by positivity : 0 < β/8) ep tiny mass pay trade fee
  filter_upwards [run _ pos l lp,all,Residual.linear_budget 1 (Real.sqrt_pos.mpr ep)]
    with d hd calc₀ large
  obtain ⟨r,p,i,pal,power,_,low,high,_,make⟩ := hd
  have even : Even p := by
    obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero (show i+l ≠ 0 by omega)
    rw [power,hy,pow_succ,mul_two]
    exact Even.add_self _
  have costs := fun u => calc₀ r p u pal even low high.le
  obtain ⟨a,t,kempe⟩ := palette d p i power low
  refine ⟨r,p,pal,?_⟩
  intro V E _ _ G _ _ _ degree reg odd mult
  obtain ⟨X,res,L,rfl₀,Z,_,late⟩ := make degree reg odd mult
  subst L
  obtain ⟨k',near⟩ := reserve_degree late
  have num := costs k' near
  have geo := X.trade_geometry_for c res reg np num.large rate₁ mass rate₂ num.small
    (inferInstance : Fintype X.later.idx)
  rw [th] at geo
  refine ⟨X,res,geo,Z,k',num,?_⟩
  exact X.trades_on_host _ c Z late reg mult res.2.1 geo rate₁ cut (by omega)
    tp short.le ep el large cap costs kempe

end
end MultiTotal.FixedTrade
