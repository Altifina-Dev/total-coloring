import TotalColoring.FlowAvoid
import TotalColoring.FlowAvoidUsed
import TotalColoring.FlowAvoidDegree
import TotalColoring.FlowWatchSets
import TotalColoring.FlowJoint

/-! Apply the transfer loss estimate to the actual choices. One test on
a whole paired core bounds visits on either of its original sides. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset StoppedWalk Oriented.System Flow
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {m₀ e₀ b₀ l z₀ : ℝ} {n₀ : ℕ} {T : Flow.Table (P.misses G B) n₀}
    (early : P.Early G R B (P.tests G Q γ m₀ e₀ b₀ l z₀) γ s) (half : d ≤ 2*r)
    {m b e β ε τ₁ τ w₀ θ : ℝ} {n : ℕ} (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d)
    {X : Finset V} {A : Finset (Finset V)} {K : ℝ}
    (link : (h.system early half u realized mixed z).Link G X A
      (.inl : V ↪ P.Vertex G L d) w₀ θ K)
    (H : Transfers (P.Vertex G L d) (Fin r))
    (law : P.TransferLaw G Q B z₀ l T)
    (x : Flow.Index (P.misses G B) → Pick (P.Vertex G L d) n₀)

include law in
theorem avoid_chosen (pos : ∀ i, 0 < T.law.atom i (x i))
    (safe : (h.system early half u realized mixed z).SafeTransfers link x)
    {k : ℕ} (watch : Flow.WatchBound (P.misses G B) x (P.visitSets G R) k)
    {a : ℝ} (size : (2*n₀+1 : ℝ) * k ≤ a)
    (eq : H.used = Flow.used x)
    (inserts : ∀ y v, H.insertedAt y v → ∃ i, Pick.jump i.2.val (x i) y v)
    (v) (hv : v ∈ P.liveZone G L d) :
    (h.system early half u realized mixed z).avoidMass link H v ≤
      a + (r:ℝ) * (((n:ℝ)+2)*(a*(3/d)) + ((n:ℝ)+1)*(4*a*(5/(γ*d)))) := by
  have size' : (((2*n₀+1)*k : ℕ) : ℝ) ≤ a := by push_cast; exact size
  have sites (y) : ((univ.filter fun c => y ∈ H.used c).card : ℝ) ≤ a := by
    rw [eq]
    refine le_trans (Nat.cast_le.mpr ?_) size'
    refine le_trans ?_ (Nat.le_mul_of_pos_left k (by omega : 0 < 2*n₀+1))
    convert watch.colors y using 1
    congr 2
  have sets (c) (Y) (hY : Y ∈ P.visitSets G R) : ((Y ∩ H.used c).card : ℝ) ≤ a := by
    rw [eq]
    exact (Nat.cast_le.mpr (watch.sets c Y hY)).trans size'
  refine h.avoid_transfer early half u realized mixed z link H
    ((Nat.cast_nonneg _).trans size') ?_ ?_ sites ?_ (fun c y => sets c _ (P.visit_neighbor G R y))
    ?_ v hv
  · rw [eq]
    exact h.used_physical early half law x pos
  · rw [eq]
    exact h.used_closed early half law x pos
  · intro c i hi
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (sets c _ (P.visit_core G R i hi))
    exact inter_subset_inter (subset_union_left) (Subset.refl _)
  · refine H.degree_of_picks x eq inserts (fun i => h.pick_nodup early half law i (x i) (pos i))
      (live := P.liveZone G L d) (near := (h.system early half u realized mixed z).nearEnd link)
      safe ?_
    intro y
    convert sites y using 1
    congr 3

end
end TotalColoring.Host.Parts.WalkInput
