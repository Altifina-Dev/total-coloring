import TotalColoring.SwitchInsert
import TotalColoring.SwitchEnds

/-! Switch all the chosen paths at once. Delete old incidences on a
visited color class and insert only actual jumps. The resulting classes
are matchings, and no edge belongs to two of them. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {n : ℕ} {T τ : ℝ} {D : System C S n T τ}
    {H : Transfers V C} {A : Classes G C} {K : Trial V C n → Prop}
    (F : D.Pack H K) (R : D.Realization H A)

def switchedEdge (A : Classes G C) (K : Trial V C n → Prop) (c : C) (x y : V) :=
  (A.edge c x y ∧ ¬changed K c x ∧ ¬changed K c y) ∨
    (G.Adj x y ∧ ∃ q, K q ∧ q.1 = c ∧ Jump q x y)

def Pack.switched (F : D.Pack H K) (R : D.Realization H A) : Classes G C where
  edge := switchedEdge A K
  sub := by
    rintro c x y (⟨a, _⟩ | ⟨a, _⟩)
    · exact A.sub a
    · exact a
  symm := by
    rintro c x y (⟨a, hx, hy⟩ | ⟨a, p, hp, rfl, b⟩)
    · exact .inl ⟨A.symm a, hy, hx⟩
    · exact .inr ⟨a.symm, p, hp, rfl, b.symm⟩
  unique := by
    rintro c x y z (⟨a, hx, _⟩ | ⟨_, p, hp, hc, b⟩) (⟨a', hx', _⟩ | ⟨_, q, hq, hc', b'⟩)
    · exact A.unique a a'
    · exact (hx ⟨q, hq, hc', b'.visited⟩).elim
    · exact (hx' ⟨p, hp, hc, b.visited⟩).elim
    · have eq := F.same hp hq (hc.trans hc'.symm) b.visited b'.visited
      subst q
      exact D.jump_unique (F.allowed p hp).2 b b'
  color := by
    rintro c d x y (⟨a, _⟩ | ⟨adj, p, hp, hc, b⟩) (⟨a', _⟩ | ⟨adj', q, hq, hc', b'⟩)
    · exact A.color a a'
    · obtain h | h := F.actual_jump R hq b'
      · exact (h.2.2 adj').elim
      · exact (h.2 c a).elim
    · obtain h | h := F.actual_jump R hp b
      · exact (h.2.2 adj).elim
      · exact (h.2 d a').elim
    · have eq := F.jump_path hp hq b b'
      subst q
      exact hc.symm.trans hc'

theorem Pack.off_path {c : C} {x y : V} (hx : ¬changed K c x) :
    (F.switched R).edge c x y ↔ A.edge c x y := by
  constructor
  · rintro (⟨a, _⟩ | ⟨_, p, hp, hc, b⟩)
    · exact a
    · exact (hx ⟨p, hp, hc, b.visited⟩).elim
  · exact fun a => Or.inl ⟨a, hx, fun hy => hx (F.closed R hy (A.symm a))⟩

theorem Pack.free_off {c : C} {x : V} (hx : ¬changed K c x) :
    (F.switched R).free c x ↔ A.free c x :=
  forall_congr' fun _ => not_congr (F.off_path R hx)

end
end TotalColoring.Oriented.System
