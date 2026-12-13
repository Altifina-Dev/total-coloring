import TotalColoring.ReturnWeights
import TotalColoring.ReturnThird

/-! The three matrices obey the row hypothesis of the early
balancing theorem, with a bound independent of the exponent. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Reserve StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)

open Round

variable [DecidableEq (P.Vertex G L d)]

variable {J : Fin r → SimpleGraph (P.Vertex G L d)} {ε₀ l : ℝ} (a : P.Classes G R Q (P.assignments G Q ε₀) J γ s)
    (lp : 1 ≤ l) (large : 5*l*(3+6/γ) ≤ γ*L)

include h a lp large

theorem powered {k : ℕ} (kp : 1 ≤ k) (x : P.Vertex G L d) (f : P.Vertex G L d → ℝ)
    (le : ∀ y, f y ≤ l*d*(P.transition G Q ^ k) x y) :
    ∑ y ∈ P.liveZone G L d, f y * requests J y ≤ d := by
  have gp := h.gp
  have dp := h.ready.pos
  have height := zero_lt_one.trans_le h.ready.scale
  have pos := zero_lt_one.trans_le lp
  refine (h.jump_law.weighted_mask _ (fun y => (requests J y : ℝ))
    (fun _ => Nat.cast_nonneg _) (by positivity) (h.jump_requests a) kp x
    (by positivity : 0 ≤ l*d) _ le).trans ?_
  have bound : 5*l*(3+6/γ) / (γ*L) ≤ 1 := div_le_one_of_le₀ large (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (Nat.cast_nonneg d) bound)
  field_simp

theorem triple_rows {q : ℕ} (hq : 2 ≤ q) (small : 16*η ≤ ε₀)
    (reserve : Restore.allowance d ≤ (d:ℝ)/2) (x) :
    ∑ i, ∑ y ∈ P.liveZone G L d,
      triple (P.transition G Q) (P.liveZone G L d) (P.exception G Q ε₀) d γ l q i x y *
        requests J y ≤ 3 * d := by
  let w := triple (P.transition G Q) (P.liveZone G L d) (P.exception G Q ε₀) d γ l q
  have pos := zero_lt_one.trans_le lp
  have one : ∑ y ∈ P.liveZone G L d, w 0 x y * requests J y ≤ d := by
    refine h.powered a lp large (k := 2) (by decide) x _ ?_
    intro y
    have nn := (h.jump_law.power 2).nn x y
    unfold w
    rw [triple_zero]
    split
    · exact mul_le_mul_of_nonneg_right (by
        linarith only [mul_le_mul_of_nonneg_right h.gl (Nat.cast_nonneg d),
          mul_le_mul_of_nonneg_right lp (Nat.cast_nonneg d), Nat.cast_nonneg (α := ℝ) d]) nn
    · exact mul_nonneg (by positivity) nn
  have two : ∑ y ∈ P.liveZone G L d, w 1 x y * requests J y ≤ d := by
    refine h.powered a lp large (k := 2*q) (by omega) x _ ?_
    intro y
    unfold w
    rw [triple_one]
    split
    · exact le_rfl
    · exact mul_nonneg (by positivity) ((h.jump_law.power _).nn x y)
  have three : ∑ y ∈ P.liveZone G L d, w 2 x y * requests J y ≤ d :=
    h.third_row a small reserve l q x
  change ∑ i, ∑ y ∈ P.liveZone G L d, w i x y * requests J y ≤ _
  rw [Fin.sum_univ_three]
  linarith only [one,two,three]

end
end TotalColoring.Host.Parts.WalkInput
