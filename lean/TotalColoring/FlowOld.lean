import TotalColoring.FlowBatch
import TotalColoring.FlowSign

/-! The sign sum on the old matching before transfers. The tail
is paired by matching steps, except for a direct choice whose
two endpoints start free. -/

namespace TotalColoring.Flow

open StoppedWalk Finset

variable {V : Type} [DecidableEq V]

private theorem split_pair {x y : V} {s : List V} (nd : (x :: y :: s).Nodup) (g : V → ℝ) :
    ∑ u ∈ (x :: y :: s).toFinset, g u = (g x + g y) + ∑ u ∈ s.toFinset, g u := by
  obtain ⟨hx, h⟩ := List.nodup_cons.mp nd
  have hy := (List.nodup_cons.mp h).1
  rw [List.toFinset_cons, sum_insert (by simpa only [List.mem_toFinset] using hx),
    List.toFinset_cons, sum_insert (by simpa only [List.mem_toFinset] using hy), add_assoc]

theorem transfer_paired_sum {M B : Matrix V V ℝ} {a b : V} {s : List V}
    (h : Alternates M B a b s) (nd : s.Nodup) (g : V → ℝ)
    (pair : ∀ x ∈ s, ∀ y ∈ s, 0 < M x y → g x + g y = 0) :
    ∑ x ∈ s.toFinset, g x = 0 := by
  induction h with
  | @last x y hm =>
    rw [split_pair nd, pair x (by simp) y (by simp) hm]
    simp
  | @step x y w z t hm _ _ ih =>
    rw [split_pair nd, pair x (by simp) y (by simp) hm, zero_add]
    apply ih (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    intro u hu v hv
    exact pair u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)) v
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))

end TotalColoring.Flow

namespace TotalColoring.Host.Parts

open StoppedWalk Finset Flow Oriented.System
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
    (x : Flow.Index (P.misses G B) → Pick (P.Vertex G L d) n)
    (pos : ∀ i, 0 < T.law.atom i (x i))

include h early half law pos

theorem WalkInput.old_signed (k : I) (paired : P.opposite k ≠ k)
    (i : Flow.Index (P.misses G B)) :
    let f := sign (P.originalPart G L d k) (P.originalPart G L d (P.opposite k))
    (∑ v ∈ (track x i).toFinset, if B.free i.1 v then f v else 0) =
      if (x i).2.isSome then 0 else f (x i).1 := by
  intro f
  have zero : f i.2.val = 0 := sign_outside _ _ _
    (P.liveZone_outside G L d _ (mem_filter.mp i.2.property).1 _ (P.originalCore_mem G L d k paired))
  have nd := List.nodup_cons.mp (h.pick_nodup early half law i _ (pos i))
  rw [track,List.toFinset_cons,sum_insert (mt List.mem_toFinset.mp nd.1),zero,ite_self,zero_add]
  have hi := pos i
  have simple := nd.2
  generalize x i = o at hi simple ⊢
  obtain ⟨y,_|a⟩ := o
  · have free := (law.direct_end i y hi).2
    simp [Pick.tail,free]
  simp only [Pick.tail, Option.isSome_some, ite_true]
  have alt := (h.long_path (law := law) early half i y a hi).2.1
  refine Flow.transfer_paired_sum alt simple _ ?_
  intro u _ v _ step
  rcases P.ghost_match G B i.1 step with edge|⟨ghost,fu,fv⟩
  · have nu : ¬B.free i.1 u := fun h' => h' v edge
    have nv : ¬B.free i.1 v := fun h' => h' u (B.symm edge)
    simp [nu,nv]
  rw [ite_eq_left fu,ite_eq_left fv]
  exact P.ghost_sign G ghost k

end
end TotalColoring.Host.Parts
