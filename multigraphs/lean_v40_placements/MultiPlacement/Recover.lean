import MultiPlacement.Plan
import MultiDivision.Recover

/-! Recover the local placement on the original edge names. An
embedding that retains every incidence of each selected set preserves
the loads of all its representatives. -/

namespace MultiTotal.Placement

open Finset Attach
open scoped Classical
noncomputable section

variable {V E T D I : Type} {G : Graph V E} {K : Graph T D} {j : V ↪ T}
    {C F : I → Type} {loc : T → Option (Σ i, C i)} {H : ∀ i, Graph (C i) (F i)}
    {p : ℕ} {θ b : ℝ}

private theorem side_image (j : V ↪ T) (loc : T → Option (Σ i, C i)) (i : I)
    (A : Finset (C i)) (x : V) :
    target (loc ∘ j) x ∈ A.map (node V C i) ↔ target loc (j x) ∈ A.map (node T C i) := by
  simp only [mem_map]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  exact eq_comm.trans ((target_right (loc ∘ j) x ⟨i,a⟩).trans
    ((target_right loc (j x) ⟨i,a⟩).symm.trans eq_comm))

variable [Fintype V] [Fintype E] [Fintype T] [Fintype D]
    [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]

theorem recover (h : Projection G K j) (S U W : I → Finset V)
    (paired : I → Prop) (s : I → ℤ)
    (full : ∀ i, ∀ x ∈ S i, ∀ e, K.Inc (j x) e → ∃ t, h.name t = e)
    (given : Placed K (fun i => (S i).map j) (fun i => (U i).map j)
      (fun i => (W i).map j) paired s p θ b loc H) :
    Placed G S U W paired s p θ b (loc ∘ j) H := by
  refine ⟨?_,?_,given.many,?_,given.plain,?_⟩
  · intro i
    ext x
    have eq : x ∈ part (loc ∘ j) i ↔ j x ∈ part loc i := by rw [part_iff,part_iff]; rfl
    rw [eq,given.parts,mem_map']
  · ext x
    have eq : x ∈ stays (loc ∘ j) ↔ j x ∈ stays loc := by rw [mem_stays,mem_stays]; rfl
    rw [eq,given.stays]
    simp only [Odd.untouched,mem_filter,mem_map',mem_univ]
  · intro i
    rw [h.weights loc S full given.parts]
    exact given.model i
  · intro i pair
    obtain ⟨A,B,z,data,ha,hb,left,right⟩ := given.both i pair
    refine ⟨A,B,z,?_,?_,?_,left,right⟩
    · rw [h.weights loc S full given.parts]
      exact data
    · intro x
      exact (side_image j loc i A x).trans ((ha (j x)).trans (mem_map' j))
    · intro x
      exact (side_image j loc i B x).trans ((hb (j x)).trans (mem_map' j))

theorem projected (h : Projection G K j) (S U W : I → Finset V)
    (paired : I → Prop) (s : I → ℤ)
    (full : ∀ i, ∀ x ∈ S i, ∀ e, K.Inc (j x) e → ∃ t, h.name t = e)
    (given : Colored K (fun i => (S i).map j) (fun i => (U i).map j)
      (fun i => (W i).map j) paired s p θ b) :
    Colored G S U W paired s p θ b := by
  obtain ⟨C,F,fin,inst,loc,sep,H,place,⟨M⟩⟩ := given
  exact ⟨C,F,fin,inst,loc ∘ j,h.separate loc sep,H,
    recover h S U W paired s full place,h.assembled loc sep H M⟩

end
end MultiTotal.Placement
