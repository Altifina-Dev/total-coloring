import MultiReserve.Common

/-! Supply the exceptional classes to the guarantee of Theorem 5.3.
One prior reserve works before choosing the numbers of colors. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def Chosen (j : ℕ) (θ η t ε : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R : Finset (H).EdgeType) (k : ℕ),
    |(k:ℝ) - (4 * share j) / 4 * d| ≤ 3 ∧
    ∀ r s : ℕ, 4*share j*d ≤ s → r + s = d + 2 → r ≤ d → d ≤ 2*r →
      ∃ (F : Finset E) (R' : Finset (H).EdgeType),
        Common G P Q A B S R R' F θ η (4*share j) t ε j k r

set_option maxHeartbeats 1500000 in
theorem choose_reserve {p : ℕ} {β τ ε : ℝ} [NeZero d]
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    {lab : G.PadVertex P N d → (H).EdgeType → PadClasses.Label τ}
    (prior : BalanceBefore pads lab j p β t η)
    (bounds : G.PadBounds P N d) (geom : G.Geometry P N d θ η) (reg : ∀ x, G.deg x = d)
    (nonempty : ∀ i, P.opposite i ≠ i → (P.part i).Nonempty)
    (gm : G.mu ≤ 2) (hm : (H).mu ≤ 2)
    (tp : 0 < t) (tl : t ≤ 1) (ep : 0 < ε) (room : 4 * η * d / ε ≤ d)
    (sc : ∀ u : ℝ, |u - (4*share j) / 4 * d| ≤ 3 →
      BoundaryScale d N (4*share j) η u ∧ 1 ≤ (Real.log d)^2 ∧
        ((N:ℝ)+2)*t*(4*share j) ≤ (Real.log d)^2) :
    Chosen G P Q j θ η t ε := by
  obtain ⟨K',inst,A,B,S,zones,ss,sides⟩ := active_zones G P N d
  obtain ⟨base,divide,choose⟩ := prior
  have split := base.original false
  let R := base.reserve false
  let k := base.k
  have close : |(k:ℝ) - (4*share j) / 4 * d| ≤ 3 := by
    change |(base.k:ℝ) - _| ≤ _
    exact abs_le.mpr ⟨by linarith only [split.degrees.low],
      by linarith only [split.degrees.high]⟩
  obtain ⟨scale,ll,slack⟩ := sc k close
  have ready : ReserveSetting G P Q A B S θ η (4*share j) t k :=
    ⟨reg,bounds,geom,nonempty,pads,gm,hm,zones,ss,sides,scale,tp,tl,ll,slack⟩
  have sp : SplitAtPairs G P Q R (4*share j) := by
    intro i _ x hx
    rw [show 4*share j/4 = share j by ring]
    exact (divide i x hx false).1
  have initial := ready.initial sp split.regR
  let m := coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)
  let Y := classes G P N d (liftClass (put (X)) (assign S m ε))
  obtain ⟨size,few,short⟩ := eligible G P Q (A := A) (B := B) (S := S)
    (R := R) (u := (k:ℝ)) (D := originalDegree G P N d) (γ := 4*share j)
    (t := t) (l := (Real.log d)^2) initial ss sides pads ep room p
  refine ⟨K',inst,A,B,S,R,k,close,?_⟩
  intro r s hs eq hr half
  obtain ⟨F,R',first,early⟩ := choose Y size few short r s hs eq hr half
  exact ⟨F,R',ready,initial,ready.final sp first,first,early⟩

end
end MultiTotal.Stage
