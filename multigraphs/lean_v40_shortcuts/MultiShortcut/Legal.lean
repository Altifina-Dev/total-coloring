import MultiShortcut.SystemData
import MultiPath.Labels
import TotalColoring.RouteEnds

/-! Each positive path in the single-orientation family is simple
and alternating. Its actual matching steps have unique edge names.
A reserve jump with no assigned name is an allowed shortcut in its own core. -/

namespace MultiTotal.Shortcut

open Walk Finset Matrix TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m μ : ℕ} {u z γ d T τ : ℝ} {X : System C S m T τ}
    (b : Shortcut.BoundTo G U R A B S u z γ d μ X)

omit [Fintype I] in
private theorem jump_at {M P : Matrix V V ℝ} (hm : Kernel M) (hp : Kernel P)
    (n : ℕ) (Z : Finset V) (x y : V) (j : Jumps V n)
    (pos : 0 < TotalColoring.StoppedWalk.weight M P n Z x y j) (i : Fin n) : 0 < P (j i).1 (j i).2 := by
  induction n generalizing Z x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [TotalColoring.StoppedWalk.weight] at pos
    have first := pos_of_mul_pos_left pos (weight_nn hm hp _ _ _ _ _)
    have rest := pos_of_mul_pos_right pos (mul_nonneg (avoid_nonneg hm _ _ _) (hp.nn _ _))
    refine Fin.cases ?_ (fun k => ?_) i
    · exact pos_of_mul_pos_right first (avoid_nonneg hm _ _ _)
    · exact ih _ _ _ rest k

include b

theorem BoundTo.match_name (j : C) (hm : G.Matching (U j)) (x y : V)
    (pos : 0 < X.M j x y) :
    (∃! e, e ∈ U j ∧ e ∈ G.bundle x y) ∨
    (G.star (U j) x = ∅ ∧ G.star (U j) y = ∅ ∧
        ∃ i, Link A B i x y) := by
  rw [(b.2.2 j).1] at pos
  exact matching_support G (U j) A B hm x y pos

theorem BoundTo.jump_name (j : C) (x y : V)
    (pos : 0 < damped (X.R j) (X.K j) X.σ X.t x y) :
    match pick G R ∅ u (X.K j) x y with
    | none => ∃ i, Link A B i x y
    | some e => e ∈ R ∧ e ∈ G.bundle x y := by
  rw [(b.2.2 j).2.1] at pos
  have data := X.kernels j
  have h := pick_valid G R ∅ u (X.K j) (data.factor.trans data.stop_le) x y
    (by simpa only [sdiff_empty] using pos)
  cases eq : pick G R ∅ u (X.K j) x y with
  | none =>
    rw [eq] at h
    change 0 < X.K j x y at h
    rw [(b.2.2 j).2.2.1] at h
    exact support h.ne'
  | some e =>
    obtain ⟨hit,_,edge⟩ := pick_some G R ∅ u (X.K j) eq
    exact ⟨hit,edge⟩

theorem BoundTo.named (j : C) (x y : V) (r : Route V m)
    (pos : 0 < TotalColoring.Oriented.full S X.weights (j,x,y,r)) :
    r.1.val + 2 ≤ m + 1 ∧
    Alternates (X.M j) (damped (X.R j) (X.K j) X.σ X.t) x y
      (vertices _ x y r.2) ∧ (vertices _ x y r.2).Nodup ∧
    ∀ k, match pick G R ∅ u (X.K j) (r.2 k).1 (r.2 k).2 with
    | none => ∃ i, Link A B i (r.2 k).1 (r.2 k).2
    | some e => e ∈ R ∧ e ∈ G.bundle (r.2 k).1 (r.2 k).2 := by
  obtain ⟨len,alt,nd⟩ := X.valid _ pos
  refine ⟨len,alt,nd,fun k => b.jump_name j _ _ ?_⟩
  have h : 0 < X.weights j x y r :=
    pos.trans_le (TotalColoring.Oriented.bounds S X.weights X.nonneg (j,x,y,r)).2
  unfold System.weights pathWeight at h
  split at h
  · have data := X.kernels j
    exact jump_at data.matching data.reduced _ _ _ _ _
      (pos_of_mul_pos_left h (data.estimates.stop_nonneg y)) k
  · exact (lt_irrefl _ h).elim

end
end MultiTotal.Shortcut
