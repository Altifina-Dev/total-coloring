import TotalColoring.FlowWatchUsed
import TotalColoring.FlowTrace
import TotalColoring.FlowEnds
import TotalColoring.FlowConflictRelation
import TotalColoring.SwitchClasses

/-! A collection of disjoint transfers on the physical host.
A jump may be a shortcut. Only jumps on the host are inserted. -/

namespace TotalColoring.Flow

open Oriented.System StoppedWalk Finset
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C]
    {S : C → Finset V} {n : ℕ} {G F : SimpleGraph V} {live : Finset V}
    {B : Classes F C} {x : Index S → Pick V n}

def track (x : Index S → Pick V n) (i : Index S) := i.2.val :: Pick.tail (x i)

def moves (x : Index S → Pick V n) (i : Index S) (u v : V) :=
  Pick.jump i.2.val (x i) u v

structure Batch (G : SimpleGraph V) (live : Finset V) (B : Classes F C)
    (x : Index S → Pick V n) : Prop where
  old : F ≤ G
  simple : ∀ i, (track x i).Nodup
  same : ∀ {i j : Index S}, i.1 = j.1 → ∀ {u}, u ∈ track x i → u ∈ track x j → i = j
  unique : ∀ {i j u v}, moves x i u v → moves x j u v → i = j
  closed : ∀ c u v, B.edge c u v → v ∈ used x c → u ∈ used x c
  actual : ∀ i u v, moves x i u v →
    (G.Adj u v ∧ ∀ c, ¬B.edge c u v) ∨ (u ∉ live ∧ v ∉ live ∧ ¬G.Adj u v)
  starts : ∀ c u, u ∈ live → B.free c u → u ∈ S c
  direct : ∀ i, (x i).2 = none → (x i).1 ∉ live

variable (H : Batch G live B x)

omit [Fintype V] [Fintype C] in
theorem jumps_same {near : V → V → Prop}
    (safe : ∀ i j, i ≠ j → ¬ conflict live near i (x i) j (x j))
    {i j u v} (h : moves x i u v) (k : moves x j u v) : i = j := by
  by_contra ne
  obtain ⟨e,he,a⟩ := h
  obtain ⟨f,hf,b⟩ := k
  exact safe i j ne (.inr (.inl ⟨e,he,f,hf,shared_edge a b⟩))

def changedEdge (G : SimpleGraph V) (B : Classes F C) (x : Index S → Pick V n)
    (c : C) (u v : V) :=
  (B.edge c u v ∧ u ∉ used x c ∧ v ∉ used x c) ∨
    (G.Adj u v ∧ ∃ i : Index S, i.1 = c ∧ moves x i u v)

def Batch.switched (H : Batch G live B x) : Classes G C where
  edge := changedEdge G B x
  sub := by
    rintro c u v (⟨a,_⟩|⟨a,_⟩)
    · exact H.old (B.sub a)
    exact a
  symm := by
    rintro c u v (⟨a,h,k⟩|⟨a,i,hi,b⟩)
    · exact .inl ⟨B.symm a,k,h⟩
    exact .inr ⟨a.symm,i,hi,Pick.jump_flip b⟩
  unique := by
    rintro c u v w (⟨a,h,_⟩|⟨_,i,hi,b⟩) (⟨a',k,_⟩|⟨_,j,hj,b'⟩)
    · exact B.unique a a'
    · exact (h ((mem_used _ _ _).mpr ⟨j,hj,Pick.jump_mem b'⟩)).elim
    · exact (k ((mem_used _ _ _).mpr ⟨i,hi,Pick.jump_mem b⟩)).elim
    · have eq := H.same (hi.trans hj.symm) (Pick.jump_mem b) (Pick.jump_mem b')
      subst j
      exact Pick.jump_unique (H.simple i) b b'
  color := by
    rintro c d u v (⟨a,_⟩|⟨e,i,hi,b⟩) (⟨a',_⟩|⟨e',j,hj,b'⟩)
    · exact B.color a a'
    · have fresh := (H.actual _ _ _ b').resolve_right (fun k => k.2.2 e')
      exact (fresh.2 c a).elim
    · have fresh := (H.actual _ _ _ b).resolve_right (fun k => k.2.2 e)
      exact (fresh.2 d a').elim
    · have eq := H.unique b b'
      subst j
      exact hi.symm.trans hj

end
end TotalColoring.Flow
