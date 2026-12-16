import MultiPath.Families
import MultiPath.Estimates
import MultiPath.Misses

/-! Theorem 5.4(1), with the ordinary transfer distributions
on the same recoloring. The number of allowed reserve jumps is
one more than the length parameter m of the stopped system. -/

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

variable {G P Q} {m : ℕ} {ε z cap τ : ℝ}

set_option maxHeartbeats 2400000 in
theorem Paths.theorem_5_4_one (hpath : Paths G P Q j r h m θ η t ε L z cap τ) :
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      PathInputs (H₀) U₁ (narrow (H) (X) R') A B S k η d (2*10^8*(d:ℝ)^((1:ℝ)/3)) ∧
      PathEstimates (H₀) U₁ (narrow (H) (X) R')
        (narrow (H) (X) (G.liftNames P Q F)) A B S k z (4*share j) d D := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,c,ret,small,U,D,ok,inputs,spec⟩ := hpath
  obtain ⟨away,hm,dis⟩ := ok.avoid
  have p := c.final
  unfold Prepared at p
  exact ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec.estimates p small hm dis away⟩

end
end MultiTotal.Stage
