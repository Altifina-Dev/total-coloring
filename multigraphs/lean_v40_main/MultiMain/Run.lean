import MultiMain.OneStage

/-! A sequence of stages on genuinely changing vertex and edge types.
Each recursive step retains the named matching choices, exchange, all
of the copy indices, and the test estimates on those copies. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Restore
open scoped Classical
noncomputable section

inductive Run (d N j : ℕ) [NeZero d] (θ γ β : ℝ) :
    ∀ {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E],
      Graph V E → Finset E → SimpleGraph V → Finset (Finset V) →
      (I → Finset V) → (I → Finset V) → (I → ℝ) → ℕ → ℕ → ℕ → ℕ → Prop
  | last {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      {G : Graph V E} {D : Finset E} {F : SimpleGraph V} {T : Finset (Finset V)}
      {L Z : I → Finset V} {a : I → ℝ} {l t r : ℕ}
      (st : State G D d N j l t r θ γ β) (short : r ≤ 2^j)
      (M : Fin r → Finset E) (pick : Picked G univ T d N j t r γ M) :
      Run d N j θ γ β G D F T L Z a l t r 1
  | more {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      {G : Graph V E} {D : Finset E} {F : SimpleGraph V} {T : Finset (Finset V)}
      {L Z : I → Finset V} {a : I → ℝ} {l t r n : ℕ}
      (st : State G D d N j l t r θ γ β) (long : 2^j < r)
      (M : Fin (2^j) → Finset E) (Q : V → Finset E) (K : Finset E)
      (J : SimpleGraph V) [DecidableRel J.Adj] (q : V → ℕ)
      (step : Step G D F T L Z a d N j t γ M Q K J q)
      (tail : let C := erasedSet (univ \ univ.biUnion M) Q
              let H := successor G C K (simpleNames J) q d
              Run d N j θ γ β H (originals C K D J.edgeSet q d)
                (clone (Copies d) F ⊔ H.view univ) (layers (Copies d) T)
                (parts (Copies d) L) (parts (Copies d) Z) (fun z => a z.2)
                (l+1) (t-2^j) (r-2^j) n) :
      Run d N j θ γ β G D F T L Z a l t r (n+1)

end
end MultiTotal.Stage
