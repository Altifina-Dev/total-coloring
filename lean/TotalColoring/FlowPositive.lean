import TotalColoring.FlowTrace
import TotalColoring.FlowSupport

/-! For a direct transfer the unique jump uses the reserved
factor. For a longer transfer, all jumps are positive entries
of the undamped transition matrix. -/

namespace TotalColoring.Flow.Pick

open StoppedWalk
variable {V : Type} {M A : Matrix V V ℝ} {a b u v : V} {s : List V}

private theorem next_jump (h : Alternates M A a b (a :: u :: s)) (head : s.head? = some v) :
    0 < A u v ∧ Alternates M A v b s := by
  cases h with
  | last => contradiction
  | @step _ _ w _ _ _ hj rest =>
    have eq : s.head? = some w := by cases rest <;> rfl
    obtain rfl := Option.some.inj (eq.symm.trans head)
    exact ⟨hj, rest⟩

private theorem indexed_jump {k : ℕ} {j : Jumps V k} (h : Alternates M A a b (vertices k a b j))
    (i : Fin k) : 0 < A (j i).1 (j i).2 := by
  induction k generalizing a with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have head : (vertices k (j 0).2 b (Fin.tail j)).head? = some (j 0).2 := by
      cases k <;> rfl
    rw [vertices] at h
    obtain ⟨hj, rest⟩ := next_jump h head
    cases i using Fin.cases with
    | zero => exact hj
    | succ i => exact ih rest i

theorem jump_positive [DecidableEq V] [Fintype V] {n : ℕ} (h : Kernel A)
    {r : PairRoute V n} (first : 0 < A a r.2.1)
    (path : Alternates M A r.2.1 b (vertices r.1.val r.2.1 b r.2.2))
    (e : jump a (b,some r) u v) : 0 < A u v := by
  have pos {x y : V} (good : 0 < A x y) (same : sameEdge x y u v) : 0 < A u v := by
    rcases same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact good
    rwa [h.flip]
  rcases (jump_some r).mp e with hit | ⟨i,hit⟩
  · exact pos first hit
  exact pos (indexed_jump path i) hit

end TotalColoring.Flow.Pick

namespace TotalColoring.Host.Parts

open StoppedWalk Finset Flow
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s m e b l z : ℝ} {d N j r n : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {T : Flow.Table (P.misses G B) n}
    (law : P.TransferLaw G Q B z l T)

variable (h : P.WalkInput G R Q N j γ η)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s) (half : d ≤ 2*r)

include h early half law

theorem WalkInput.pick_jump (i : Flow.Index (P.misses G B)) (a : Pick (P.Vertex G L d) n)
    (pos : 0 < T.law.atom i a) {u v} (hit : Pick.jump i.2.val a u v) :
    0 < P.transition G Q u v := by
  obtain ⟨y,_|r⟩ := a
  · change 0 < T.direct i.1 i.2.val y at pos
    rw [law.1] at pos
    have edge := (P.direct_support G Q z B _ pos).2.2.1
    have positive : 0 < P.transition G Q i.2.val y := by
      rw [transition,Matrix.add_apply]
      exact add_pos_of_pos_of_nonneg ((P.jump_positive G Q _ _).mpr edge) (P.extra_nn G Q _ _)
    rcases Pick.jump_none.mp hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact positive
    rwa [h.jump_law.flip]
  obtain ⟨first,path,_⟩ := h.long_path (law := law) early half i y r pos
  exact Pick.jump_positive h.jump_law first path hit

end
end TotalColoring.Host.Parts
