import MultiIteration.Auxiliary
import MultiCopies.PlanParts

/-! Auxiliary pairs stay within a single copy of their group. Taking
one copy therefore preserves the complete auxiliary star at its vertices. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers
open scoped Classical
noncomputable section

variable {V E J C K F : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] {T : Frame P C}

def ValidPair (T : Frame P C) (x y : V) : Prop :=
  x ≠ y ∧ ∃ i, x ∈ (T.layer T.A T.D).B i ∧ y ∈ (T.layer T.A T.D).B i ∧
    ((part P i false).Nonempty →
      (x ∈ part P i true ∧ y ∈ part P i false) ∨
      (x ∈ part P i false ∧ y ∈ part P i true))

theorem pairStar_regular {D : Finset (V × V)}
    (h : ∀ x y, (x,y) ∈ D → ValidPair T x y) (x : V) (hx : x ∈ P.X ∪ P.W) :
    pairStar D x = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨u,v⟩ hu
  obtain ⟨hd,hit⟩ := mem_filter.mp hu
  obtain ⟨_,i,hi,hj,_⟩ := h u v hd
  have off := ((T.groups (F := T.A) (k := T.D)).regular x).mp hx i
  change u = x ∨ v = x at hit
  exact off (hit.elim (fun eq => eq ▸ hi) (fun eq => eq ▸ hj))

variable [DecidableEq K]

def pairSlice (D : Finset ((K × V) × (K × V))) (k : K) : Finset (V × V) :=
  univ.filter fun t => ((k,t.1),(k,t.2)) ∈ D

@[simp] theorem mem_pairSlice (D : Finset ((K × V) × (K × V))) (k : K) (x y : V) :
    (x,y) ∈ pairSlice D k ↔ ((k,x),(k,y)) ∈ D := by
  simp [pairSlice]

variable [Fintype K] {M : Graph (K × V) F} {real : F → Prop}
    {lab : (K × V) → F → Fin p → Bool} {virt : Finset F}
    {D : Finset ((K × V) × (K × V))}

theorem validPair_copy {k l : K} {x y : V}
    (hv : ValidPair (frame T M real lab virt) (k,x) (l,y)) :
    k = l ∧ ValidPair T x y := by
  obtain ⟨ne,⟨r,i⟩,hx,hy,cross⟩ := hv
  have eq : ((frame T M real lab virt).layer (frame T M real lab virt).A
      (frame T M real lab virt).D).B (r,i) = ((T.layer T.A T.D).B i).map (put r) :=
    frame_B T M real lab virt T.A T.D r i
  rw [eq,mem_map_put] at hx hy
  obtain ⟨kr,hx⟩ := hx
  obtain ⟨lr,hy⟩ := hy
  subst k
  subst l
  refine ⟨rfl,fun e => ne (congrArg (Prod.mk r) e),i,hx,hy,?_⟩
  simpa only [plan_part,map_nonempty,mem_map_put,true_and] using cross

theorem pairSlice_valid
    (h : ∀ x y, (x,y) ∈ D → ValidPair (frame T M real lab virt) x y)
    (k : K) (x y : V) (hxy : (x,y) ∈ pairSlice D k) : ValidPair T x y :=
  (validPair_copy (h (k,x) (k,y) ((mem_pairSlice D k x y).mp hxy))).2

theorem pairSlice_star
    (h : ∀ x y, (x,y) ∈ D → ValidPair (frame T M real lab virt) x y)
    (k : K) (x : V) :
    (pairStar (pairSlice D k) x).card = (pairStar D (k,x)).card := by
  apply card_bij (fun t _ => ((k,t.1),(k,t.2)))
  · rintro ⟨u,v⟩ ht
    simpa [pairStar] using ht
  · rintro ⟨u,v⟩ _ ⟨w,z⟩ _ eq
    simpa using eq
  · rintro ⟨⟨l,u⟩,⟨m,v⟩⟩ ht
    obtain ⟨hd,hit⟩ := mem_filter.mp ht
    have lm : l = m := (validPair_copy (h (l,u) (m,v) hd)).1
    change (l,u) = (k,x) ∨ (m,v) = (k,x) at hit
    have lk : l = k := hit.elim (congrArg Prod.fst) (fun e => lm.trans (congrArg Prod.fst e))
    subst l
    subst m
    exact ⟨(u,v),by simpa [pairStar] using ht,rfl⟩

end
end MultiTotal.Iteration
