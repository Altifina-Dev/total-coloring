import TotalColoring.RestoreDraw
import TotalColoring.RestoreTests
import TotalColoring.RestoreDeficit

/-! Simultaneous pruning. H is the current graph and G is its
subgraph of available edges. The degree equation counts a request
at both ends of an edge just once. -/

namespace TotalColoring.Restore

open Finset Split
open scoped Classical
noncomputable section

def Pruned {V : Type} [Fintype V] [DecidableEq V]
    (H G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (A : Finset (Finset V)) (B : Finset (Finset (V × V))) (q : V → ℕ)
    (t d : ℕ) (u b : ℝ) (R : Finset (V × V)) :=
  Choices (fun x => G.neighborFinset x) q R ∧
  (∀ x, (remaining H R).degree x + deficit R x = t) ∧
  (∀ S ∈ A, ((∑ x ∈ S, deficit R x : ℕ) : ℝ) ≤ S.card * u + err d) ∧
  ∀ T ∈ B, ((T ∩ R).card : ℝ) ≤ budget q b T + err d

theorem prune (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (H G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]
      (A : Finset (Finset V)) (B : Finset (Finset (V × V))) (q : V → ℕ)
      (t : ℕ) (u b : ℝ), 0 < b → G ≤ H → (∀ x, H.degree x = t + q x) →
      (∀ x, b + q x ≤ G.degree x) → Controlled G A B d p u b C q →
      ∃ R, Pruned H G A B q t d u b R := by
  obtain ⟨N, ready⟩ := choose (p+3) C cp
  refine ⟨max 2 N, ?_⟩
  intro d hd V _ _ H G _ _ A B q t u b pos sub deg room ok
  obtain ⟨two, large⟩ := max_le_iff.mp hd
  obtain ⟨size, few, cap⟩ := ok.bounds two pos
  have low (x) : q x ≤ d := by
    refine le_trans ?_ (ok.low x)
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [pos, room x])
  obtain ⟨R, valid, hit⟩ := ready d large (fun x => G.neighborFinset x) q b pos
    (by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using room)
    low (tests G A B) size few cap
  have adj (e) (he : e ∈ R) := (G.mem_neighborFinset _ _).mp (valid.1 e he)
  refine ⟨R, valid, ?_, ?_, fun T ht => hit T (mem_union_right _ ht)⟩
  · intro x
    have eq := remaining_degree H R (fun e he => sub (adj e he)) x
    rw [deg x, valid.2 x] at eq
    omega
  · intro S hs
    have h := hit (incoming G S) (mem_union_left _ (mem_image_of_mem _ hs))
    have cover : (R.filter fun e => e.2 ∈ S) ⊆ incoming G S ∩ R := by
      intro e he
      obtain ⟨er, es⟩ := mem_filter.mp he
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, es, adj e er⟩, er⟩
    exact (Nat.cast_le.mpr ((deficit_le R S).trans (card_le_card cover))).trans
      (h.trans (add_le_add (incoming_budget G pos ok.row S) le_rfl))

end
end TotalColoring.Restore
