import TotalColoring.FlowAvoidTrace
import TotalColoring.FlowTrace
import TotalColoring.FlowWatchUsed
import TotalColoring.FlowConflictRelation

/-! At each site all insertions of a fixed color lie on a single transfer.
Its jumps have distinct endpoints, so they contribute at most one neighbor. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

open Flow

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C]
    {S : C → Finset V} {n : ℕ} (H : Transfers V C)
    (x : Flow.Index S → Pick V n)

theorem Transfers.degree_of_picks {live : Finset V} {near : V → V → Prop}
    (eq : H.used = Flow.used x)
    (inserts : ∀ u v, H.insertedAt u v → ∃ i, Pick.jump i.2.val (x i) u v)
    (paths : ∀ i, (i.2.val :: Pick.tail (x i)).Nodup)
    (safe : ∀ i j, i ≠ j → ¬ Flow.conflict live near i (x i) j (x j))
    {a : ℝ} (sites : ∀ u, ((univ.filter fun k => u ∈ H.used k).card : ℝ) ≤ a) (u : V) :
    ((univ.filter (H.insertedAt u)).card : ℝ) ≤ 2*a := by
  refine H.inserted_degree (a := a) ?_ ?_ u
  · intro y
    convert sites y using 1
    congr 3
  intro v
  let E (c : C) := univ.filter fun y => ∃ i, i.1 = c ∧ Pick.jump i.2.val (x i) v y
  refine ⟨E, ?_, ?_⟩
  · intro c
    refine le_trans (card_le_one.mpr ?_) (by decide)
    intro y hy z hz
    obtain ⟨i, hi, left⟩ := (mem_filter.mp hy).2
    obtain ⟨j, hj, right⟩ := (mem_filter.mp hz).2
    have same : i = j := by
      by_contra ne
      exact safe i j ne (.inl
        ⟨hi.trans hj.symm, v, Pick.jump_mem left, Pick.jump_mem right⟩)
    subst j
    exact Pick.jump_unique (paths i) left right
  · intro y hit
    obtain ⟨i, hi⟩ := inserts v y hit
    refine ⟨i.1, ?_, mem_filter.mpr ⟨mem_univ _, i, rfl, hi⟩⟩
    rw [eq]
    exact (mem_used x i.1 v).mpr ⟨i, rfl, Pick.jump_mem hi⟩

end
end TotalColoring.Oriented.System
