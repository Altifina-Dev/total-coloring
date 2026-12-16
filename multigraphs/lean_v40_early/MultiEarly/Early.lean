import MultiEarly.Finish
import MultiEarly.Menu
import MultiEarly.Scale

/-! A single application to the expanded graph. The graph estimates
and the bounds from the balanced coloring are hypotheses. The path system is fixed. No
screen, transfer, trial outcome or final matching is supplied. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I J Z D : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {r : ℕ} {U : Fin r → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d n N μ : ℕ} {u γ η τ₁ τ z l w b : ℝ} {X : System (Fin r) S m (τ₁/d) τ}
    [Fintype Z] [Fintype J] {P : Layout V E I J}
    {H : SimpleGraph Z} [DecidableRel H.Adj] {O : Finset Z} {L : Finset (Finset Z)}
    {j : Z ↪ V} {θ δ ν ρ g κ : ℝ} {e : V → Option I}
    {W : Finset (Finset V)} {M : Graph V D} {a : ℕ} {ε L₀ : ℝ}

open TotalColoring.StoppedWalk

local notation "E₀" => assign S (coreMass G R A B u) ε
local notation "Q" => reserve A B (actual G R u)

set_option maxHeartbeats 3200000 in
theorem PathEstimates.early
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (sites : Sites G R A B P W d N)
    (contacts : First.Contacts H d w O L)
    (incl : ∀ x ∈ O, j x ∈ S)
    (neighbor : ∀ x ∈ O, ∃ Z ∈ W, (O.filter (H.Adj x)).map j ⊆ Z)
    (inc : ∀ v, (W.filter fun Y => v ∈ Y).card ≤ d+2)
    (size : ∀ Y ∈ W, (Y.card : ℝ) ≤ 4002*N*d)
    (blocked : ∀ c, ∀ Y ∈ W, ((misses G U S c ∩ Y).card : ℝ) ≤ Stage.menuMiss d)
    (scale : SelectionScale N d m (Walk.flowLength (γ/μ) L₀ a) μ γ ε κ δ τ τ₁
      (2048*10^8/L₀) w θ z ν)
    (np : 1 ≤ N) (pal : (1-Graph.gain w/4)*d ≤ r) (rd : r ≤ d) (half : d ≤ 2*r)
    (low : (γ/μ)*d/5 ≤ u)
    (inputs : Shortcut.PathInputs G U R A B S u η d (neighborsCost d))
    (tiny : 2*η ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d)
    (ep : 0 < ε) (spare : (μ:ℝ)*(2*η*d) ≤ ε*u/2)
    (lp : 0 < L₀) (hp : 0 < a) (loss : SmallLoss d a γ L₀ l (neighborsCost d) μ)
    (Y : M.Painting (Fin r))
    (hit : ∀ c, ∀ x ∈ S, (G.star (U c) x).Nonempty ↔ Y.hit c x)
    (spread : ∀ c, Energy (Q) (S.filter fun x => ¬ Y.hit c x ∧ E₀ x = none) a d (10^8) (γ/μ) L₀ ∧
        ∀ i, ((S.filter fun x => ¬ Y.hit c x ∧ E₀ x = some i).card:ℝ) ≤ 2*10^8)
    (few : ∀ v ∈ S, (Y.freeCount v : ℝ) ≤ Stage.allowance d)
    (rare : ∀ i, (∑ x ∈ S.filter (fun x => E₀ x = some i), (Y.freeCount x : ℝ)) ≤
      κ*(1/(10*(μ:ℝ)))*d)
    (init : Initial G U A B P d γ η) (sc : ChangesScale m d γ) :
    Shortcut.Completed G R U A B P S H O L j d η (10^8) κ δ θ ((w^2)^2) ν := by
  have link := spec.multilink contacts incl scale.schedule scale.row neighbor blocked
  let screen := contacts.screen j X incl link.big scale.row link.ht link.pos link.tiny
  have laws (c) := p.match_law (inputs.matching c) (inputs.occupied c) (inputs.gap c) tiny room
  obtain ⟨k,t,q,bound⟩ := scale.transfer
  obtain ⟨nn,mass,rows,point⟩ := contacts.light_bounds j S (Nat.cast_pos.mp p.dp) link.ht
  have cost := bound r rd half u low (misses G U S) S W (First.Contacts.light H d θ O L j)
    ⟨inc,size,blocked,nn,mass,rows,point⟩
  have move := p.move inputs laws spec.separate spec.avoid ep spare lp hp loss Y hit spread
    few rare scale.big screen cost
  exact spec.finish p total small sites link scale.schedule scale.price np pal rd
    (spec.absent_bound hit few) scale.mean inputs tiny room rfl move init sc

end
end MultiTotal.Shortcut
