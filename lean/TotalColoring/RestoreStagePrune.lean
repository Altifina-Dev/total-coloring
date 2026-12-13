import TotalColoring.RestoreControl

/-! Restore only from original edges. The unavailable neighbors
at any later point are a subset of those at the start of the stage. -/

namespace TotalColoring.Restore

open Finset Split Round SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {d N j t r p : ℕ} {L γ : ℝ}

def excess (G D : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj] (x : V) :=
  (G.neighborFinset x \ D.neighborFinset x).card

theorem excess_mono (G H D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel D.Adj] (sub : H ≤ G) (x : V) :
    excess H D x ≤ excess G D x := by
  apply card_le_card
  intro y hy
  obtain ⟨hit, miss⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr (sub ((H.mem_neighborFinset x y).mp hit)), miss⟩

theorem excess_eq (G D : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj] (x : V) :
    excess G D x + (G ⊓ D).degree x = G.degree x := by
  have eq : (G ⊓ D).neighborFinset x = G.neighborFinset x ∩ D.neighborFinset x := by
    ext y
    simp only [mem_inter, mem_neighborFinset]
    rfl
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, eq]
  exact card_sdiff_add_card_inter _ _

theorem stage_prune (p : ℕ) (L γ : ℝ) (lp : 0 < L) (gp : 0 < γ) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G D : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj]
      {N j t r : ℕ} {A : Finset (Finset V)} {B : Finset (Finset (V × V))}
      {J : Fin r → SimpleGraph V}, Picked G A d N j t r L J →
      G.IsRegularOfDegree t → r ≤ t → 0 < N → r ≤ N → (N : ℝ) ≤ L * d →
      Family A d p N → Rows A B d p N →
      (∀ x, D.degree x ≤ d) → (∀ x, D.neighborFinset x ∈ A) →
      (∀ x, (excess G D x : ℝ) + γ * d / 3 ≤ ((t - r : ℕ) : ℝ)) →
      ∃ R, Pruned (G \ selected J) ((G \ selected J) ⊓ D) A B (requests J)
        (t - r) d (rate d N r γ) (γ * d / 3) R := by
  obtain ⟨M, ready⟩ := prune p (reserve L γ) (reserve_ge lp gp)
  refine ⟨max 1 M, ?_⟩
  intro d hd V _ _ G D _ _ N j t r A B J h reg rt np rn lim fam rows low orig room
  obtain ⟨dp, large⟩ := max_le_iff.mp hd
  let H := G \ selected J
  have deg : ∀ x, H.degree x = t - r + requests J x := h.requests_degree reg rt
  have sub : H ≤ G := fun _ _ adj => adj.1
  refine ready d large H (H ⊓ D) A B (requests J) (t-r) (rate d N r γ) (γ*d/3)
    (by positivity) inf_le_left deg ?_
    (control h dp np rn lp gp lim fam rows D _ low orig inf_le_right)
  intro x
  have eq := excess_eq H D x
  rw [deg] at eq
  have cnt := congrArg (Nat.cast (R := ℝ)) eq
  simp only [Nat.cast_add] at cnt
  have mono := Nat.cast_le (α := ℝ) |>.mpr (excess_mono G H D sub x)
  linarith only [cnt, mono, room x]

end
end TotalColoring.Restore
