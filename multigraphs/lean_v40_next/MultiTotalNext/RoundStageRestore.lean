import MultiTotalNext.RoundStageCost
import MultiTotalNext.ProtectRestore

/-!
# Restoring the degree on copies

After a full stage, take copies of the residual graph, keep any set
of the copied edge names, and add new edges. Provided that the new
incidences have the stated local bound, all small sets in the resulting
graph have the required density gap. This theorem concerns the gap,
not the choice of restoration edges.
-/

namespace MultiTotal.Stage

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I F : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype F]
    [DecidableEq E] [DecidableEq I] [DecidableEq F] {G : Graph V E}
    {A : Finset E} {T : Finset (Finset V)} {d N j t : ℕ} {γ g : ℝ}
    {M : Fin (2 ^ j) → Finset E}

def after (G : Graph V E) (D : Finset E) (keep : Finset (I × ↥D)) (X : Graph (I × V) F) :=
  ((Graph.repeated I (G.spanning D)).spanning keep).overlay X

theorem Picked.restored (h : Picked G A T d N j t (2^j) γ M)
    (w : Width d j) (gp : 0 < γ) (np : 0 < N) (big : 37 ^ 8 ≤ d)
    (slack : 6 ≤ γ * ticks d) (large : γ * d / 2 ≤ t) (nn : 0 ≤ g) (le : g ≤ 1)
    (reg : ∀ x, (G.star A x).card = t) (gap : Gap G A t (N*d) g)
    (keep : Finset (I × ↥(A \ univ.biUnion M))) (X : Graph (I × V) F)
    (cap : ∀ x, (X.deg x : ℝ) ≤ 23 * err d) :
    Gap (after G (A \ univ.biUnion M) keep X) univ (t - 2 ^ j) (N*d) (g - drop d N γ) := by
  obtain ⟨k, kp, low, fit, _, old⟩ := h.remaining reg gap (Nat.mul_pos np w.dp) rfl
  let a := (1 - rate (N*d) k) * (1 - g) * t + 2 * rate (N*d) k * ((2 ^ j : ℕ) : ℝ) +
    14 * vol d N
  let H := G.spanning (A \ univ.biUnion M)
  have before (S : Finset V) (hs : S.card ≤ N*d) :
      2 * ((H.inside S).card : ℝ) ≤ a * S.card := by
    unfold H
    rw [Graph.spanning_inside]
    simpa only [Factor.count, a, vol, mul_assoc] using old S hs
  intro S hs
  have rep := Graph.repeated_gap before S hs
  have kept : 2 * ((((Graph.repeated I H).spanning keep).inside S).card : ℝ) ≤ a * S.card := by
    rw [Graph.spanning_inside]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card inter_subset_left)) (by norm_num : (0:ℝ) ≤ 2)).trans rep
  have extra : 2 * ((X.inside S).card : ℝ) ≤ 23 * err d * S.card := by
    calc
      _ ≤ ∑ v ∈ S, (X.deg v : ℝ) := by
        rw [← Nat.cast_sum, X.sum_inside, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ ∑ _v ∈ S, 23 * err d := sum_le_sum fun v _ => cap v
      _ = _ := by simp [mul_comm]
  have budget := corrected w gp np big kp low fit (target w gp slack large) nn le
  rw [Factor.count, inter_univ, after, Graph.overlay_inside, Nat.cast_add, mul_add]
  refine (add_le_add kept extra).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _)

end
end MultiTotal.Stage
