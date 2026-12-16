import MultiRestore.Sample
import MultiRestore.Request

/-! Simultaneous directed choices for incoming and outgoing counts.
The surplus is measured only at regular vertices, including those
with no misses in this stage. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] {G : Graph V E} {D : Finset E}
    {d p : ℕ} {C b : ℝ} {S : V → Finset E} {m : V → ℕ}

theorem CanChoose.apply (h : CanChoose p d C)
    (R : Finset V) (T : Finset (Request V E)) (deg : ∀ x, (G.star D x).card ≤ d)
    (sub : ∀ x, S x ⊆ G.star D x) (bp : 0 < b) (off : ∀ x, x ∉ R → m x = 0)
    (room : ∀ x ∈ R, b + m x ≤ ((S x).card:ℝ)) (small : ∀ x, m x ≤ d)
    (size : ∀ J ∈ T, J.Y.card*(d+1) ≤ d^p)
    (load : ∀ x, (T.filter fun J => x ∈ J.Y).card*(d+1) ≤ d^p)
    (cap : ∀ J ∈ T, expected S m b (J.event G) ≤ C*d) :
    ∃ Q : V → Finset E, (∀ x, Q x ⊆ S x ∧ (Q x).card = m x) ∧
      ∀ J ∈ T, (tally Q (J.event G):ℝ) ≤ expected S m b (J.event G) + err d := by
  apply h R S m b bp off room small T (fun J => touch G D J.Y) (fun J => J.event G)
    (fun J => expected S m b (J.event G))
  · exact fun J hj => (touch_size deg (le_refl J.Y.card)).trans (size J hj)
  · intro x
    have load' (y : V) : (T.filter fun J => y ∈ J.Y).card ≤ d^p/(d+1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (load y)
    refine (touch_count deg T Request.Y (n := d^p/(d+1)) ?_ x).trans (Nat.div_mul_le_self _ _)
    intro y
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) (load' y)
    ext J
    simp only [mem_filter]
  · exact fun J _ => J.reads G sub
  · exact fun _ _ => le_rfl
  · exact cap

end
end MultiTotal.Restore
