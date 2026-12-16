import MultiMain.StageChoices
import MultiMain.InheritNames
import TotalColoring.RestoreLayoutCopies

/-! All tests in the next working graph belong to individual copies.
The multiplicity tests still dominate the retained names. A virtual
insertion or a join carries no original label. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Restore
open scoped Classical
noncomputable section

private theorem mem_toward {V E : Type} {G : Graph V E} {D : Finset E}
    {x y : V} {e : E} : e ∈ toward G D x y ↔ e ∈ G.star D x ∧ G.other x e = y :=
  mem_filter

variable {V E F I : Type} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {C K D : Finset E} {T : Finset (Finset V)} {U : Finset V}
    {d N p : ℕ} [NeZero d] {s : ℕ} {β : ℝ} {a : I → ℝ} {c : I → V → ℕ}
    {B : I → Finset E} {Y : I → Finset V}

omit [DecidableEq V] in
private theorem toward_originals (G : Graph V E) (C K D : Finset E) (X : Graph V F)
    (q : V → ℕ) (i j : Copies d) (x y : V) :
    (toward (successor G C K X q d) (originals C K D F q d) (i,x) (j,y)).card ≤
      if i = j then (toward G D x y).card else 0 := by
  let R := toward (successor G C K X q d) (originals C K D F q d) (i,x) (j,y)
  have old {e : SuccessorEdge C K F q d} (he : e ∈ R) :
      i = j ∧ ∃ w : ↥(C \ K), e = .inl (i, .inl w) ∧ w.val ∈ toward G D x y := by
    obtain ⟨hit,other⟩ := mem_toward.mp he
    obtain ⟨w,eq,hw,pair⟩ := original_at hit
    obtain ⟨same,opp⟩ := Prod.mk.inj (pair.symm.trans other)
    exact ⟨same,w,eq,mem_toward.mpr ⟨hw,opp⟩⟩
  split
  · let row := univ.filter fun w : ↥(C \ K) => w.val ∈ toward G D x y
    let lift (w : ↥(C \ K)) : SuccessorEdge C K F q d := .inl (i, .inl w)
    have sub : R ⊆ row.image lift := by
      intro e he
      obtain ⟨w,eq,mem⟩ := (old he).2
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,mem⟩,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (card_le_card_of_injOn Subtype.val
      (fun _ hw => (mem_filter.mp hw).2) Subtype.val_injective.injOn))
  · next ne =>
      have empty : R = ∅ := eq_empty_of_forall_notMem fun _ he => ne (old he).1
      exact (card_eq_zero.mpr empty).le

theorem Covers.copies {y : V} (h : Covers G D T y s) (C K : Finset E) (X : Graph V F)
    (q : V → ℕ) (i : Copies d) :
    Covers (successor G C K X q d) (originals C K D F q d)
      (layers (Copies d) T) (i,y) s := by
  obtain ⟨A,ha,B,hb,size,bound⟩ := h
  refine ⟨layer i A,layer_mem_layers i ha,layer i B,layer_mem_layers i hb,?_,?_⟩
  · simpa only [card_layer] using size
  · rintro ⟨j,x⟩
    apply (toward_originals G C K D X q j i x y).trans
    by_cases eq : j = i
    · subst j
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simpa [ha,hb] using bound x
    · simp [eq]

omit [DecidableEq V] [Fintype V] in
private theorem layer_levels {J : Type} (i : J) (c : V → ℕ) (U : Finset V) (j : ℕ) :
    Stage.level (layer i U) (fun v => c v.2) j = layer i (Stage.level U c j) := by
  ext x
  simp [Stage.level, and_assoc]

theorem Boundary.copies {c : V → ℕ} (h : Boundary G D U c T d N β)
    (C K : Finset E) (X : Graph V F) (q : V → ℕ) (i : Copies d) :
    Boundary (successor G C K X q d) (originals C K D F q d) (layer i U)
      (fun v => c v.2) (TotalColoring.Restore.layers (Copies d) T) d N β := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨j,y⟩ hy
    rw [originals_card]
    exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans
      (h.degree y ((mem_layer _ _ _).mp hy).2)
  · exact fun v hv => h.cap v.2 ((mem_layer _ _ _).mp hv).2
  · rw [layer, sum_map]
    exact h.weight
  · rw [layer_levels, card_layer]
    exact h.active
  · rintro ⟨j,y⟩ hy pos
    obtain ⟨eq,mem⟩ : i = j ∧ y ∈ U := (mem_layer _ _ _).mp hy
    subst j
    exact (h.covers y mem pos).copies C K X q i
  · intro j hj
    rw [layer_levels]
    exact layer_mem_layers i (h.layers j hj)

theorem Tests.copies (u : Tests G D T B Y c a d N p)
    (C K : Finset E) (X : Graph V F) (q : V → ℕ) :
    Tests (successor G C K X q d) (originals C K D F q d)
      (layers (Copies d) T) (fun z : Copies d × I => originals C K (B z.2) F q d)
      (parts (Copies d) Y) (fun z v => c z.2 v.2) (fun z => a z.2) d N p := by
  refine ⟨?_,?_,?_,?_,?_,?_,fun z => u.param z.2,
    fun z => (u.boundary z.2).copies C K X q z.1⟩
  · rintro ⟨i,x⟩
    rw [← layer_singleton]
    exact layer_mem_layers i (u.singles x)
  · rintro ⟨i,x⟩
    have few := layers_few (A := T) i x
    refine le_trans (le_of_eq ?_) (few.trans (le_trans (le_of_eq ?_) (u.few x)))
    · apply congrArg Finset.card
      ext S
      simp only [mem_filter]
    · apply congrArg Finset.card
      ext S
      simp only [mem_filter]
  · intro W hw
    obtain ⟨i,S,hs,rfl⟩ := mem_layers.mp hw
    rw [card_layer]
    exact u.size S hs
  · rintro ⟨i,x⟩
    exact (u.cover x).copies C K X q i
  · intro z
    rw [parts, card_layer]
    exact u.pads z.2
  · exact fun _ _ ne => parts_disjoint (Copies d) (fun i j => u.sep i j) ne

end
end MultiTotal.Stage
