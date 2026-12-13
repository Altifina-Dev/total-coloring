import TotalColoring.SplitBall
import TotalColoring.SplitBallCount

/-! If there is no short even edge set, every edge touching the old
layer belongs to the new collection of routes. Otherwise the two
routes to its ends close it to a short even set. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {E W : Type} [DecidableEq E] [DecidableEq W] (R : W → E → Prop)

def Sparse (A : Finset E) (m : ℕ) :=
  ∀ B ⊆ A, EvenSet R B → B.Nonempty → m < B.card

variable {R} {A F F' : Finset E} {r : W} {U S : Finset W} {n m : ℕ}

private theorem close_edge (L : Layer R A S r n U F)
    (L' : Layer R A S r (n+1) (expand R A S U) F') (keep : F ⊆ F')
    (short : Sparse R A m) (len : 2 * (n + 1) ≤ m)
    {e : E} (he : e ∈ A) {x y : W} (hx : x ∈ U) (hy : y ∈ S) (link : Ends R e x y) :
    e ∈ F' := by
  by_contra out
  have reached : y ∈ expand R A S U :=
    mem_filter.mpr ⟨hy, .inr ⟨e, he, x, hx, link⟩⟩
  obtain ⟨P, psub, pc, pp⟩ := L.routes x hx
  obtain ⟨Q, qsub, qc, qp⟩ := L'.routes y reached
  have even := (pp.extend link.route).close qp
  have inF : diff P {e} ⊆ A := (diff_sub _ _).trans
    (union_subset (psub.trans L.edges) (singleton_subset_iff.mpr he))
  have sub := (diff_sub _ Q).trans (union_subset inF (qsub.trans L'.edges))
  have hit : e ∈ diff P {e} := mem_union_right _
    (mem_sdiff.mpr ⟨mem_singleton_self _, fun h => out (keep (psub h))⟩)
  have size := short _ sub even ⟨e, mem_union_left _
    (mem_sdiff.mpr ⟨hit, fun h => out (qsub h)⟩)⟩
  have a := diff_card P {e}
  rw [card_singleton] at a
  have b := diff_card (diff P {e}) Q
  omega

theorem Layer.grow (L : Layer R A S r n U F)
    (ends : ∀ e ∈ A, ∃ x y, Ends R e x y)
    (inside : ∀ e ∈ A, ∀ x, R x e → x ∈ S)
    (low : ∀ x ∈ S, 3 ≤ deg R A x)
    (short : Sparse R A m) (len : 2 * (n + 1) ≤ m) :
    ∃ V B, Layer R A S r (n+1) V B ∧ 3 * U.card ≤ 2 * V.card := by
  obtain ⟨B, keep, L'⟩ := L.next
  refine ⟨_, B, L', ?_⟩
  have sub : touches R A U ⊆ B := by
    intro e ht
    obtain ⟨he, z, hz, link⟩ := mem_filter.mp ht
    obtain ⟨x, y, edge⟩ := ends e he
    rcases (edge.2 z).mp link with eq | eq <;> subst z
    · exact close_edge L L' keep short len he hz
        (inside e he _ ((edge.2 _).mpr (.inr rfl))) edge
    · have rev : Ends R e y x := ⟨edge.1.symm, fun t => (edge.2 t).trans or_comm⟩
      exact close_edge L L' keep short len he hz
        (inside e he _ ((rev.2 _).mpr (.inr rfl))) rev
  exact (touches_bound R A U ends (fun x hx => low x (L.inside hx))).trans
    (Nat.mul_le_mul_left 2 ((card_le_card sub).trans L'.small.le))

end
end TotalColoring.Split
