import MultiCopies.PlanParts
import MultiComparison.Layout

/-! A trace in an original copy also gives a trace in any further
copy. Extra names never enter the original set of edges. -/

namespace MultiTotal.Layers

open Finset Division Division.Frame Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E K F J C U B : Type} {G : Graph V E} {p : ℕ} [Fintype K]
    {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (virt : Finset F)
    [Fintype V] [DecidableEq V] [DecidableEq K] [DecidableEq E] [DecidableEq F]

local notation "D" => (frame T H real lab virt)
local notation "Q" => (plan P H real lab)

variable {A : Graph U B} [Fintype U] {c : C}

omit [Fintype V] [DecidableEq E] [DecidableEq F] in
theorem outside (i : K) (x : V) :
    (i,x) ∈ ((Q).X ∪ (Q).W) \ (D).pad ↔ x ∈ (P.X ∪ P.W) \ T.pad := by
  simp only [mem_sdiff,mem_union,plan_X,plan_W]
  simp [frame]

omit [DecidableEq E] [DecidableEq F] in
theorem trace_original (k : K) (f : U → V) (i : J) :
    originalSet (fun x => (k,f x)) (((D).layer (D).A (D).D).B (k,i)) =
      originalSet f ((T.layer T.A T.D).B i) := by
  change originalSet _ (((D).layer (copies K F T.A) T.D).B (k,i)) = _
  rw [frame_B]
  ext u
  simp only [mem_originalSet,mem_map_put,true_and]

omit [DecidableEq E] [DecidableEq F] in
theorem tag_eq (k l : K) (i : J) (ne : ((T.layer T.A T.D).B i).Nonempty)
    (h : ∀ x ∈ ((D).layer (D).A (D).D).B (l,i), (D).tag x = (k,c)) :
    l = k ∧ ∀ x ∈ (T.layer T.A T.D).B i, T.tag x = c := by
  change ∀ x ∈ ((D).layer (copies K F T.A) T.D).B (l,i), (D).tag x = (k,c) at h
  rw [frame_B] at h
  have eq (x) (hx : x ∈ (T.layer T.A T.D).B i) : (l,T.tag x) = (k,c) :=
    h (l,x) ((mem_map_put _ _ _ _).mpr ⟨rfl,hx⟩)
  obtain ⟨x,hx⟩ := ne
  exact ⟨(Prod.mk.inj (eq x hx)).1,fun v hv => (Prod.mk.inj (eq v hv)).2⟩

def trace (Z : T.Trace A c) (k : K) (ne : ∀ i, ((T.layer T.A T.D).B i).Nonempty) :
    (D).Trace A (k,c) where
  vertex x := (k,Z.vertex x)
  used := Z.used
  name := Z.name.trans (edge F k)
  keep e := by
    obtain ⟨a,b⟩ := Z.keep e
    refine ⟨(inl_mem_copies F _ k _).mpr a,?_⟩
    change (graph G H).Joins (.inl (k,Z.name e)) _ _
    rcases b with ⟨u,v⟩ | ⟨u,v⟩ <;> simp [Graph.Joins,u,v]
  internal e he := by
    rintro ⟨l,i⟩
    change (k,Z.vertex (A.a e)) ∈ ((D).layer (copies K F T.A) T.D).B (l,i) ↔
      (k,Z.vertex (A.b e)) ∈ ((D).layer (copies K F T.A) T.D).B (l,i)
    rw [frame_B,mem_map_put,mem_map_put,Z.internal e he i]
  omitted e he := by
    simp only [outside]
    exact Z.omitted e he
  exterior := by
    rintro ⟨l,x⟩ hx tx
    have eq : (l,T.tag x) = (k,c) := tx
    obtain ⟨rfl,tag⟩ := Prod.mk.inj eq
    simpa only [Prod.mk.injEq,true_and] using
      Z.exterior x ((outside T H real lab virt _ _).mp hx) tag
  body := by
    rintro ⟨l,i⟩ hi
    obtain ⟨rfl,tag⟩ := tag_eq T H real lab virt k l i (ne i) hi
    rw [trace_original]
    exact Z.body i tag

end
end MultiTotal.Layers
