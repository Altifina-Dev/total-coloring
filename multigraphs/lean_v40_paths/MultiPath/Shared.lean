import MultiPath.Joint
import MultiCut.Certificate

/-! A common witness for ordinary transfer distributions and the
weighted stopped paths. Keep the matching totals and exact names. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}

local notation "R₀" => narrow (H) (X) R
local notation "R₁" => narrow (H) (X) R'
local notation "M₀" => coreMass (H₀) (R₀) A B (k:ℝ)
local notation "Q₁" => Walk.step A B (actual (H₀) (R₁) (k:ℝ))
local notation "E₀" => assign S (M₀) ε

open TotalColoring.Oriented

local notation "F₀" => G.liftNames P Q F
local notation "F₁" => narrow (H) (X) (F₀)

def Both (A B : K → Finset (↥(X))) (S : Finset (↥(X))) (e : (↥(X)) → Option K)
    (F R' : Finset (H).EdgeType) (r h m : ℕ) (u γ η L z T τ : ℝ) : Prop :=
  ∃ (U : Fin r → Finset (H).EdgeType) (D : System (Fin r) S m T τ),
    let U₁ := fun i => narrow (H) (X) (U i)
    Joint G P Q (X) A B S e F R' r h u γ η L U ∧
    PathInputs (H₀) U₁ (narrow (H) (X) R') A B S u η d (2*10^8*(d:ℝ)^((1:ℝ)/3)) ∧
    BoundTo (H₀) U₁ (narrow (H) (X) R') (narrow (H) (X) F) A B S u z γ d D

variable {G P Q} (c : Common G P Q A B S R R' F θ η γ t ε j k r)
include c

set_option maxHeartbeats 3200000 in
theorem Common.both {n q α σ z a v T τ loss : ℝ} {m : ℕ}
    (qp : 0 < q) (ap : 0 < α) (al : α ≤ 1/2)
    (host : ∀ x, (H).deg x = d) (eq : γ = 4 * share j)
    (hd : OriginalDensity G P d N q α) (window : 1.9 * n ≤ N)
    (bound : ErrorBound d j t γ n (q*α/100))
    (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (ep : 0 < ε) (room : 9 * (4 * η * d / ε) + allowance d ≤ d)
    (lp : 0 < L) (hp : 0 < h) (size : 10 * (1+L) * (20 + 30/γ) / γ ≤ N)
    (sl : SmallLoss d h γ L t ((Real.log d)^2) (2*10^8*(d:ℝ)^((1:ℝ)/3))
      (2*(Real.log d)^2) k)
    (sc : StopScale d m γ η k t ((Real.log d)^2) (2*10^8*(d:ℝ)^((1:ℝ)/3))
      (2*(Real.log d)^2) σ z n q (q*α/100) a v T τ loss)
    (ret : Returns S (Q₁) (E₀) h d L) :
    Both G P Q A B S (E₀) (F₀) R' r h m k γ η L z T τ := by
  have p := c.final
  unfold Prepared at p
  have keep (x) : keepVertex G P x → x ∈ (X) := (mem_active G P).mpr
  have away (x : G.PadVertex P N d) (hx : x ∉ (X)) :=
    actual_away G P Q R' k x (fun h => hx (keep x h))
  have sz (i : K) :
      9 * ((S.filter fun x => (E₀) x = some i).card : ℝ) + allowance d ≤ d := by
    have e := p.class_bound (m := (M₀)) (fun x _ => c.same x) ep i
    linarith only [e,room]
  have spread := spread_active G P Q p c.setting.live_eq away lp hp ret size c.setting.hm sz c.early
  obtain ⟨U,ok,inputs⟩ :=
    joint_routes G P Q p keep c.setting.live_eq c.setting.sides c.setting.pads
      c.setting.geom half big (by positivity) c.first.host_degree lp hp sl spread
  have cd := c.certificate qp ap al host eq hd window bound
  have fee (x : ↥(X)) : (((H₀).star (F₁) x).card : ℝ) ≤ 2*(Real.log d)^2 :=
    (Nat.cast_le.mpr (narrow_star_le (H) (X) (F₀) x)).trans (c.first.host_degree x.val)
  obtain ⟨D,spec⟩ := p.stopped cd inputs fee sc
  exact ⟨U,D,ok,inputs,spec⟩

end
end MultiTotal.Stage
