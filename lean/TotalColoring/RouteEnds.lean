import TotalColoring.Routes
import TotalColoring.OrientedEntry

/-! Every selected path of positive weight has distinct physical ends.
Its real endpoints are covered by the preliminary matching. -/

namespace TotalColoring.Oriented

open StoppedWalk Finset

variable {V C : Type} {M A : Matrix V V ℝ} {x y : V} {s : List V}

theorem last_mem (h : Alternates M A x y s) : y ∈ s := by
  induction h with
  | last => simp
  | step _ _ _ ih => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)

theorem endpoints_ne (h : Alternates M A x y s) (nodup : s.Nodup) : x ≠ y := by
  cases h with
  | last => simpa using nodup
  | step _ _ rest =>
    intro he
    exact (List.nodup_cons.mp nodup).1 (he.symm ▸ List.mem_cons_of_mem _ (last_mem rest))

namespace System

variable [Fintype V] [DecidableEq V] {S : Finset V} {n : ℕ} {T τ : ℝ}
    (D : System C S n T τ)

theorem distinct (q : Path V C (Route V n)) (pos : full S D.weights q ≠ 0) :
    first q ≠ last S q := by
  have hp := lt_of_le_of_ne (bounds S D.weights D.nonneg q).1 (Ne.symm pos)
  have path := D.valid q hp
  have ne := endpoints_ne path.2.1 path.2.2
  unfold first last
  split
  · exact fun eq => ne (Sum.inl.inj eq)
  · exact Sum.inl_ne_inr

theorem covered (q : Path V C (Route V n)) (pos : full S D.weights q ≠ 0) :
    q.2.1 ∈ S ∧ D.good q.1 q.2.1 ∧ D.good q.1 q.2.2.1 := by
  obtain ⟨j, x, y, r⟩ := q
  have kept : keep S x y := by
    by_contra no
    exact pos (by simp [full, no])
  have cmp := bounds S D.weights D.nonneg (j, x, y, r)
  have pm : 0 < mass D.weights j x y :=
    lt_of_lt_of_le ((lt_of_le_of_ne cmp.1 (Ne.symm pos)).trans_le cmp.2)
      (single_le_sum (f := D.weights j x y) (fun i _ => D.nonneg j x y i) (mem_univ r))
  refine ⟨kept.1, ?_, ?_⟩
  · by_contra ng
    exact (ne_of_gt pm) (D.zero j x ng y)
  · by_contra ng
    rw [D.symmetric j x kept.1 y ((D.kernels j).missed y ng), D.zero j y ng x] at pm
    exact (lt_irrefl _ pm).elim

end System
end TotalColoring.Oriented
