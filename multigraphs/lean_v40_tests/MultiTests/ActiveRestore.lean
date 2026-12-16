import MultiTests.ActiveEarly
import MultiPhysical.Restore

/-! MultiPhysical.Restore with ActiveSites in place of Sites. The result
and all other assumptions of Start.restore are unchanged. -/

/-! The restoration argument applied to the data of Proposition
14.3, keeping original and enlarged ordinary parts distinct. -/

namespace MultiTotal.Physical

open Expand Shortcut Walk Finset Graph GroupBalance Matrix
open TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I J Z D₀ W₀ F : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype W₀] [Fintype F] [Fintype D₀] [DecidableEq W₀]
    {G : Graph V E} {R : Finset E} {r : ℕ} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u γ η τ₁ τ z l w : ℝ} [Fintype Z] [Fintype J] {P : Shortcut.Layout V E I J}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {θ δ ν κ : ℝ} {W : Finset (Finset V)} {M : Graph W₀ F} {a : ℕ}
    {ε L₀ η₀ t₀ : ℝ} {K₀ : Finset F} {j₀ : ↥K₀ ↪ E} {f : V → W₀}

open TotalColoring.StoppedWalk

local notation "E₀" => assign S (coreMass G R A B u) ε
local notation "Q" => Shortcut.reserve A B (actual G R u)

variable {H₀ Z₀ K : Finset E} {O₀ X₀ : Finset V} {home : V → Option I}
    {σ n₀ k β a₀ t loss₀ α : ℝ}

local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "C₀" => (fun i => A i ∪ B i)

set_option maxHeartbeats 5500000 in
theorem Start.restore_active
    (p : Shortcut.Data G R A B S d γ u l μ)
    (D : Graph W₀ D₀) (Y : M.Painting (Fin r)) (F₀ : PairedParts W₀)
    (sides : Finset (Finset W₀))
    (h : Start G R S f K₀ j₀ D Y F₀ sides (E₀) d N u γ (κ*(1/(10*(μ:ℝ)))*d))
    (counts : UseCounts f K₀ j₀ Y F₀ sides A B P γ η₀ η d)
    (margin : Margins d r γ η₀ η)
    (cover : ∀ Z ∈ W, ∃ X ∈ insert ∅ (watch D (S.image f) sides),
      ∃ X' ∈ insert ∅ (watch D (S.image f) sides), (Z ∩ S).image f ⊆ X ∪ X')
    (large : GroupBalance.Scale N d γ η₀ η)
    (big : 1000*μ*(1+L₀)/γ^2 ≤ N)
    (cap : κ*(1/(10*(μ:ℝ))) ≤ 1)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (sites : ActiveSites G R A B P W d N)
    (contacts : First.Contacts H d w O L)
    (incl : ∀ x ∈ O, j x ∈ S)
    (neighbor : ∀ x ∈ O, ∃ Z ∈ W, (O.filter (H.Adj x)).map j ⊆ Z)
    (inc : ∀ v, (W.filter fun Y => v ∈ Y).card ≤ d+2)
    (size : ∀ Y ∈ W, (Y.card : ℝ) ≤ 4002*N*d)
    (scale : SelectionScale N d m (Walk.flowLength (γ/μ) L₀ a) μ γ ε κ δ τ τ₁
      (2048*10^8/L₀) w θ z ν)
    (np : 1 ≤ N) (pal : (1-Graph.gain w/4)*d ≤ r) (rd : r ≤ d) (half : d ≤ 2*r)
    (stop : StopScale d μ m γ l η (neighborsCost d) σ z n₀ k β a₀ t (τ₁/d) τ loss₀)
    (window : Shortcut.Window (C₀) (Q) S S X₀ home d N n₀ k μ l₀ β η)
    (tr : Shortcut.Transfer G H₀ Z₀ K R S O₀ (C₀) (Q) d μ N k β α γ u)
    (compare : Shortcut.Comparison G R H₀ (C₀) X₀ home d u N n₀ l₀)
    (ep : 0 < ε) (spare : (μ:ℝ)*(2*η*d) ≤ ε*u/2)
    (lp : 0 < L₀) (hp : 0 < a) (loss : SmallLoss d a γ L₀ l (neighborsCost d) μ)
    (tp : 0 < t₀) (enough : 4/t₀ ≤ n₀)
    (budget : t₀ + 2*(100/(γ/μ))^2*k + 200*(n₀/l₀)*ε/(γ/μ) ≤ 1/L₀)
    (length : a = duration (γ/μ) ((t₀*β)^2/(16*n₀))) (sc : ChangesScale m d γ) :
    ∃ B' : M.Painting (Fin r),
      Balanced D (S.image f) sides Y F₀ (lift S f (importance (Q) (E₀) d a (γ/μ) L₀))
        d γ η₀ η B' ∧
      Shortcut.Completed G R (classes K₀ j₀ B') A B P S H O L j d η (10^8) κ δ θ ((w^2)^2) ν := by
  have ret : ∀ x ∈ S, E₀ x = none → ((Q) ^ (2*a)) x x ≤ 1/(L₀*d) := by
    rw [length]
    exact p.returns window tr compare lp tp ep.le enough budget
  obtain ⟨B',good,Y',hit,lim,rare',spread⟩ :=
    balance (e := E₀) p h.names h.iso h.live D Y F₀ sides h.out half h.inside h.host
      h.sep h.parts h.near np large
      lp hp big ret h.old h.few h.rare cap
  obtain ⟨init,inputs,blocked⟩ := counts.initial (u := u) h.names h.iso h.live good margin
    p.zones h.adj cover
  exact ⟨B',good,p.alternating_active total small sites contacts incl neighbor inc size blocked scale np
    pal rd half inputs stop window tr compare (separate K₀ j₀ B') (avoid K₀ j₀ B' h.unused)
    ep spare lp hp loss Y' hit spread lim rare' init sc⟩

end
end MultiTotal.Physical
