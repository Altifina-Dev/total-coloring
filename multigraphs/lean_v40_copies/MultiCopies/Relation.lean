import MultiCopies.Trace

/-! The extraction is the same in every copy. In particular, an
exterior name at a given tag comes from the trace at that tag. -/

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


variable {A : Graph U B} [Fintype U] [Fintype B] [DecidableRel A.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : A.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E] [Fintype J]

omit [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq F] in
theorem trace_parts {c : C} (Z : T.Trace A c) (k : K)
    (ne : ∀ i, ((T.layer T.A T.D).B i).Nonempty) (s : Z.Parts Y L) :
    (trace T H real lab virt Z k ne).Parts Y L := by
  constructor
  · intro u hu
    exact s.exterior u ((outside T H real lab virt k (Z.vertex u)).mp hu)
  rintro ⟨l,i⟩ hi
  obtain ⟨rfl,tag⟩ := tag_eq T H real lab virt k l i (ne i) hi
  obtain ⟨R,hR⟩ := s.whole i tag
  exact ⟨R,(trace_original T H real lab virt _ Z.vertex i).trans hR⟩

omit [Fintype J] [DecidableEq F] in
theorem frame_trace (h : T.Layout Y L η θ) (mp : 0 < T.μ) :
    ∀ q : K × C, ∃ Z : (D).Trace A q, Z.Parts Y L ∧
      ∀ e ∈ (D).A, (graph G H).a e ∈ (Q).X \ (D).pad →
        (graph G H).b e ∈ (Q).X \ (D).pad → (D).tag ((graph G H).a e) = q →
          ∃ w, Z.name w = e := by
  have ne (i : J) : ((T.layer T.A T.D).B i).Nonempty := by
    have left := card_pos.mp ((Nat.mul_pos (by decide : 0 < 10000) mp).trans_le (h.left i))
    obtain ⟨x,hx⟩ := left
    exact ⟨x,mem_union_left _ hx⟩
  rintro ⟨k,c⟩
  obtain ⟨Z,hz,cover⟩ := h.trace c
  refine ⟨trace T H real lab virt Z k ne,trace_parts T H real lab virt Z k ne hz,?_⟩
  rintro (⟨l,e⟩ | f) he ha hb ht
  · have eq : (l,T.tag (G.a e)) = (k,c) := ht
    obtain ⟨rfl,tag⟩ := Prod.mk.inj eq
    simp only [graph_a_inl,graph_b_inl,mem_sdiff,plan_X] at ha hb
    obtain ⟨w,hw⟩ := cover e ((inl_mem_copies F _ _ _).mp he)
      (mem_sdiff.mpr ⟨ha.1,fun hs => ha.2 (mem_product.mpr ⟨mem_univ _,hs⟩)⟩)
      (mem_sdiff.mpr ⟨hb.1,fun hs => hb.2 (mem_product.mpr ⟨mem_univ _,hs⟩)⟩) tag
    exact ⟨w,congrArg (fun e => Sum.inl (_,e)) hw⟩
  · exact (inr_notMem_copies K T.A f he).elim

end
end MultiTotal.Layers
