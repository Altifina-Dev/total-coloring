import MultiEarly.Early
import MultiShortcut.Theorem

/-! Proposition 14.7 on the expanded graph. The estimates use the
same reserve and the given balanced matchings. The proof constructs
the stopped path system, both selections and the final coloring. -/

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

variable {H₀ Z₀ K : Finset E} {O₀ X₀ : Finset V} {home : V → Option I}
    {σ n₀ k β a₀ t loss₀ α : ℝ}

local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "C₀" => (fun i => A i ∪ B i)

set_option maxHeartbeats 4200000 in
theorem Data.alternating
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
    (inputs : Shortcut.PathInputs G U R A B S u η d (neighborsCost d))
    (stop : StopScale d μ m γ l η (neighborsCost d) σ z n₀ k β a₀ t (τ₁/d) τ loss₀)
    (window : Window (C₀) (Q) S S X₀ home d N n₀ k μ l₀ β η)
    (tr : Transfer G H₀ Z₀ K R S O₀ (C₀) (Q) d μ N k β α γ u)
    (compare : Comparison G R H₀ (C₀) X₀ home d u N n₀ l₀)
    (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ c, Disjoint (U c) R)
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
  obtain ⟨X₁,spec⟩ := p.paths inputs stop window tr compare total small dis avoid
  have low : (γ/μ)*d/5 ≤ u := by
    refine le_trans ?_ p.base
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self p.gp.le (Nat.one_le_cast.mpr p.mp)) p.dp.le) (by norm_num)
  exact spec.early p total small sites contacts incl neighbor inc size blocked scale np pal rd half
    low inputs stop.tiny stop.room ep spare lp hp loss Y hit spread few rare init sc

end
end MultiTotal.Shortcut
