import MultiMoving.Result
import MultiMoving.CoreClass
import MultiShortcut.Spread

/-! The transfer step with the two conclusions of the weighted
recoloring. It uses actual reserve names for exceptional starts.
The paths for all remaining starts share the reserve kernel. -/

namespace MultiTotal.Shortcut.Data

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Flow TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V E I P J : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype P]
    {G : Graph V E} {R : Finset E} {r : ℕ} {U : Fin r → Finset E}
    {A B : I → Finset V} {S : Finset V} {M : Graph V J}
    {d μ h m k q H w : ℕ} {u γ L L₀ g ε η b a τ τ₁ κ ν θ z : ℝ}
    {W : Finset (Finset V)} {f : P → V → ℝ} {X : System (Fin r) S w (τ₁/d) τ}

local notation "E₀" => assign S (coreMass G R A B u) ε
local notation "Q" => reserve A B (actual G R u)

set_option maxHeartbeats 2100000 in
theorem move (p : Data G R A B S d γ u L₀ μ)
    (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (laws : ∀ c, MatchingLaw G (U c) A B S (Shortcut.error d γ L₀ μ))
    (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ c, Disjoint (U c) R)
    (ep : 0 < ε) (room : (μ:ℝ)*(2*η*d) ≤ ε*u/2)
    (lp : 0 < L) (hp : 0 < h) (loss : SmallLoss d h γ L L₀ b μ)
    (Z : M.Painting (Fin r))
    (hit : ∀ c, ∀ x ∈ S, (G.star (U c) x).Nonempty ↔ Z.hit c x)
    (spread : ∀ c, Energy (Q) (S.filter fun x => ¬ Z.hit c x ∧ E₀ x = none) h d g (γ/μ) L ∧
        ∀ i, ((S.filter fun x => ¬ Z.hit c x ∧ E₀ x = some i).card:ℝ) ≤ 2*g)
    (few : ∀ v ∈ S, (Z.freeCount v : ℝ) ≤ a)
    (total : ∀ i, (∑ x ∈ S.filter (fun x => E₀ x = some i), (Z.freeCount x : ℝ)) ≤
      κ*(1/(10*(μ:ℝ)))*d)
    (big : 20 ≤ κ*(8*(1/(10*(μ:ℝ)))*d))
    (screen : X.Screen)
    (cost : Prices d r (Walk.flowLength (γ/μ) L h) g (ε/μ) u b a (γ/μ) τ (2048*g/L)
      κ ν (misses G U S) S W f m k q H θ z) :
    Shortcut.Transfers G R U S A B (E₀) u (2048*g/(L*d)) g κ ν W f
      (Walk.flowLength (γ/μ) L h) screen := by
  refine Shortcut.transfers p inputs laws dis avoid (fun c => p.single_law (inputs.occupied c) room ep)
    ?_ ?_ ?_ ?_ big screen (by rw [Fintype.card_fin]; exact cost)
  · intro c
    refine p.route (laws c) cost.bn (inputs.few c) _ lp cost.gp hp loss ?_
    have eq : starts G (U c) S (E₀) = S.filter fun x => ¬ Z.hit c x ∧ E₀ x = none :=
      filter_congr fun x hx => and_congr_left' (not_congr (hit c x hx))
    rw [eq]
    exact (spread c).1
  · intro v
    by_cases mem : v ∈ S
    · rw [start_free G U S Z hit v mem]
      exact few v mem
    simpa [startCount,misses,mem] using cost.an
  · intro c i
    rw [exceptional_set G U S (E₀) Z hit c i]
    exact (spread c).2 i
  · intro i
    rw [exceptional_free G U S (E₀) Z hit i]
    exact total i

end
end MultiTotal.Shortcut.Data
