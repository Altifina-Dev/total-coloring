import MultiMoving.Partners
import TotalColoring.FlowOld

/-! The old free vertices along an ordinary transfer have zero
signed sum. Along a direct transfer only the terminal contributes. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.StoppedWalk TotalColoring.Flow TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {n : ℕ} {u ρ : ℝ} {T : Table (misses G U S) n}

theorem Mixed.before (law : Shortcut.Mixed G R U S A B e u ρ T) (z : Zones A B S)
    (hm : ∀ c, G.Matching (U c)) (x : Index (misses G U S) → Pick V n)
    (pos : ∀ i, 0 < T.law.atom i (x i)) (simple : ∀ i, (track x i).Nodup)
    (k : I) (pair : (B k).Nonempty) (i : Index (misses G U S)) :
    (∑ v ∈ (track x i).toFinset, if ¬(G.star (U i.1) v).Nonempty then
        sign (A k) (B k) v else 0) =
      if (x i).2.isSome then 0 else sign (A k) (B k) (x i).1 := by
  have zero := sign_outside (A k) (B k) i.2.val (z.out _ (mem_filter.mp i.2.property).1 k)
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp (simple i)
  rw [track,List.toFinset_cons,sum_insert (mt List.mem_toFinset.mp fresh),zero,ite_self,zero_add]
  have hi := pos i
  generalize x i = w at hi nd ⊢
  obtain ⟨y,_|r⟩ := w
  · have free : ¬(G.star (U i.1) y).Nonempty := (law.short_support i (y,none) hi rfl).2.1
    simp [Pick.tail,not_nonempty_iff_eq_empty.mp free]
  simp only [Pick.tail, Option.isSome_some, ite_true]
  have alt := (law.legal i.1 i.2.val y r hi).1.rest
  refine transfer_paired_sum alt nd _ ?_
  intro v _ w _ step
  rcases matching_support G (U i.1) A B (hm i.1) v w step with
    ⟨a, ⟨ha,hb⟩, _⟩ | ⟨fv,fw,j,cross⟩
  · simp only [Graph.bundle, mem_filter, mem_univ, true_and] at hb
    have mv : (G.star (U i.1) v).Nonempty := ⟨a,G.mem_star.mpr ⟨ha,hb.2.1⟩⟩
    have mw : (G.star (U i.1) w).Nonempty := ⟨a,G.mem_star.mpr ⟨ha,hb.2.2⟩⟩
    simp [mv,mw]
  rw [ite_eq_left (not_nonempty_iff_eq_empty.mpr fv),
    ite_eq_left (not_nonempty_iff_eq_empty.mpr fw)]
  exact sign_cancel z cross k pair

end
end MultiTotal.Shortcut
