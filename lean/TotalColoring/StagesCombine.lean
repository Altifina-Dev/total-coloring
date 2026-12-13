import TotalColoring.StagesJoin
import TotalColoring.StagesLoad
import TotalColoring.StagesSum

/-! Forget the other copies. Every new miss from this restriction
is charged to an incidence supplied by the preceding restoration. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical

variable {V K : Type} [Fintype V] [DecidableEq V]
    {d N t r s j n : ℕ} {L β γ g : ℝ} {J : Fin r → SimpleGraph V}
    {G F : SimpleGraph V} [DecidableRel G.Adj] {A : Finset (Finset V)}
    {Y Z U : K → Finset V} {X : V → Finset V} {H : SimpleGraph (Copies d × V)}
    [DecidableRel H.Adj] {M : Fin s → SimpleGraph (Copies d × V)} {a : Copies d × V → ℕ}

theorem combine (pick : Picked G A d N j t r L J)
    (step : Step G F H A Y Z U X J t N g β γ)
    (later : Output H (clone (Copies d) F ⊔ H) (layers (Copies d) A)
      (parts (Copies d) Y) (parts (Copies d) Z) (parts (Copies d) U) (parts (Copies d) X)
      M a d N n γ) (sub : G ≤ F) (i : Copies d) :
    ∃ (J' : Fin (r+s) → SimpleGraph V) (a' : V → ℕ), Output G F A Y Z U X J' a' d N (n+1) γ := by
  obtain ⟨thin, sep, allowed, crossing⟩ := join_edges pick step later sub i
  let a' (x : V) := a (i,x) + (requests (restrict i ∘ M) x - requests M (i,x))
  have upper (x) : a' x ≤ a (i,x) + cross H i x := by
    have le := restrict_requests_le i M H crossing later.sep x
    unfold a' cross
    omega
  have eq (x) : (requests (joined i J M) x : ℝ) - a' x =
      requests J x + ((requests M (i,x) : ℝ) - a (i,x)) := by
    unfold a'
    rw [requests_joined, Nat.cast_add, Nat.cast_add,
      Nat.cast_sub (requests_le_restrict i M x)]
    ring
  obtain ⟨near, test, block⟩ := stage_sums pick step later i _ _ upper eq
  refine ⟨joined i J M, a', thin, sep, allowed, step_load step M later.load i _
    (joined_cover pick i M), ?_, near, test, block⟩
  intro x
  unfold a'
  rw [requests_joined]
  have := later.paid (i,x)
  have := requests_le_restrict i M x
  omega

end TotalColoring.Stages
