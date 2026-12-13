import TotalColoring.FlowMoves

/-! A live vertex is free after the transfer precisely when it is
a chosen endpoint. This also proves coverage at every starting site. -/

namespace TotalColoring.Flow

open Oriented.System StoppedWalk Finset
open scoped Classical
noncomputable section

theorem reaches {V C : Type} [Fintype C] {S : C → Finset V} {n : ℕ}
    {live : Finset V} {x : Index S → Pick V n} {u : V} (hu : u ∈ live)
    (i : Index S) (eq : (x i).1 = u) (long : (x i).2.isSome) : u ∈ ends live x i.1 :=
  mem_filter.mpr ⟨hu,i,rfl,eq,long⟩

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C]
    {S : C → Finset V} {n : ℕ} {G F : SimpleGraph V} {live : Finset V}
    {B : Classes F C} {x : Index S → Pick V n}

variable (H : Batch G live B x)
include H

theorem Batch.off {c : C} {u : V} (out : u ∉ used x c) (v) :
    H.switched.edge c u v ↔ B.edge c u v := by
  constructor
  · rintro (⟨a,_⟩|⟨_,i,h,b⟩)
    · exact a
    exact (out ((mem_used _ _ _).mpr ⟨i,h,Pick.jump_mem b⟩)).elim
  exact fun a => .inl ⟨a,out,fun hv => out (H.closed c u v a hv)⟩

theorem Batch.free_off {c : C} {u : V} (out : u ∉ used x c) :
    H.switched.free c u ↔ B.free c u := by simp only [Classes.free,H.off out]

theorem Batch.free_on {i : Index S} {u : V} (seen : u ∈ track x i) :
    H.switched.free i.1 u ↔ ∀ v, moves x i u v → ¬G.Adj u v := by
  constructor
  · exact fun free v step edge => free v (.inr ⟨edge,i,rfl,step⟩)
  rintro h v (⟨_,out,_⟩|⟨edge,j,hj,b⟩)
  · exact out ((mem_used x _ _).mpr ⟨i,rfl,seen⟩)
  have eq := H.same hj (Pick.jump_mem b) seen
  subst j
  exact h v b edge

theorem Batch.end_free (i : Index S) (long : (x i).2.isSome) :
    H.switched.free i.1 (x i).1 := by
  have seen : (x i).1 ∈ track x i := Pick.end_mem _ _
  refine (H.free_on seen).mpr ?_
  intro v b _
  exact (Pick.jump_iff (H.simple i) seen).mp ⟨v,b⟩ ⟨long,rfl⟩

theorem Batch.free {u : V} (hu : u ∈ live) (c : C) :
    H.switched.free c u ↔ u ∈ ends live x c := by
  constructor
  · intro free
    have seen : u ∈ used x c := by
      by_contra out
      have start := H.starts c u hu ((H.free_off out).mp free)
      exact out ((mem_used x c u).mpr ⟨⟨c,u,start⟩,rfl,List.mem_cons_self⟩)
    obtain ⟨i,rfl,hit⟩ := (mem_used x c u).mp seen
    have last : (x i).2.isSome ∧ u = (x i).1 := by
      by_contra ne
      obtain ⟨v,b⟩ := (Pick.jump_iff (H.simple i) hit).mpr ne
      have real := (H.actual i u v b).resolve_right (fun k => k.1 hu)
      exact free v (.inr ⟨real.1,i,rfl,b⟩)
    exact reaches (x := x) hu i last.2.symm last.1
  intro hit
  obtain ⟨i,rfl,rfl,long⟩ := ends_cover live x c u hit
  exact H.end_free i long

end
end TotalColoring.Flow
