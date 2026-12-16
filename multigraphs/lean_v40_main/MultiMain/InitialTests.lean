import MultiMain.StageChoices
import MultiMain.Launch
import TotalColoring.RestoreLayoutCopies

/-! The initial restored host uses only a copy index and a surviving
name from the original host. Intercopy joins are excluded from both
sets of labels. Every test stays within one copy. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Restore
open scoped Classical
noncomputable section

private theorem initial_mem_toward {V E : Type} {G : Graph V E} {D : Finset E}
    {x y : V} {e : E} : e ∈ toward G D x y ↔ e ∈ G.star D x ∧ G.other x e = y :=
  mem_filter

variable {V E I : Type} [Fintype V]
    {G : Graph V E} {C D : Finset E} {T : Finset (Finset V)} {U : Finset V}
    {d N p : ℕ} [NeZero d] {s : ℕ} {β : ℝ} {a : I → ℝ} {c : I → V → ℕ}
    {B : I → Finset E} {Y : I → Finset V}

theorem initial_at {i : Copies d} {x : V} {q : V → ℕ} {e : InitialEdge C q d}
    (he : e ∈ ((G.spanning C).restored (d := d) q).star (initial C D q d) (i,x)) :
    ∃ w : ↥C, e = .inl (i,w) ∧ w.val ∈ G.star D x ∧
      ((G.spanning C).restored (d := d) q).other (i,x) e = (i, G.other x w.val) := by
  obtain ⟨hit, inc⟩ := ((G.spanning C).restored (d := d) q).mem_star.mp he
  rcases e with ⟨j,w⟩ | b
  · have old : w.val ∈ D := (mem_filter.mp hit).2
    change (j,G.a w.val) = (i,x) ∨ (j,G.b w.val) = (i,x) at inc
    simp only [Prod.mk.injEq] at inc
    have eq : j = i := inc.elim And.left And.left
    subst i
    refine ⟨w, rfl, G.mem_star.mpr ⟨old, inc.imp And.right And.right⟩, ?_⟩
    have left : ((G.spanning C).restored (d := d) q).a (.inl (j,w)) = (j,G.a w.val) := rfl
    have right : ((G.spanning C).restored (d := d) q).b (.inl (j,w)) = (j,G.b w.val) := rfl
    unfold Graph.other
    rw [left, right]
    by_cases h : G.a w.val = x <;> simp [h]
  · exact False.elim (mem_filter.mp hit).2

private theorem toward_initial (G : Graph V E) (C D : Finset E)
    (q : V → ℕ) (i j : Copies d) (x y : V) :
    (toward ((G.spanning C).restored (d := d) q) (initial C D q d) (i,x) (j,y)).card ≤
      if i = j then (toward G D x y).card else 0 := by
  let R := toward ((G.spanning C).restored (d := d) q) (initial C D q d) (i,x) (j,y)
  have old {e : InitialEdge C q d} (he : e ∈ R) :
      i = j ∧ ∃ w : ↥C, e = .inl (i,w) ∧ w.val ∈ toward G D x y := by
    obtain ⟨hit,other⟩ := initial_mem_toward.mp he
    obtain ⟨w,eq,hw,pair⟩ := initial_at hit
    obtain ⟨same,opp⟩ := Prod.mk.inj (pair.symm.trans other)
    exact ⟨same,w,eq,initial_mem_toward.mpr ⟨hw,opp⟩⟩
  split
  · let row := univ.filter fun w : ↥C => w.val ∈ toward G D x y
    let lift (w : ↥C) : InitialEdge C q d := .inl (i,w)
    have sub : R ⊆ row.image lift := by
      intro e he
      obtain ⟨w,eq,mem⟩ := (old he).2
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,mem⟩,eq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (card_le_card_of_injOn Subtype.val
      (fun _ hw => (mem_filter.mp hw).2) Subtype.val_injective.injOn))
  · next ne =>
      have empty : R = ∅ := eq_empty_of_forall_notMem fun _ he => ne (old he).1
      exact (card_eq_zero.mpr empty).le

variable [DecidableEq V]

theorem Covers.initial_copies {y : V} (h : Covers G D T y s) (C : Finset E)
    (q : V → ℕ) (i : Copies d) :
    Covers ((G.spanning C).restored (d := d) q) (initial C D q d)
      (layers (Copies d) T) (i,y) s := by
  obtain ⟨A,ha,B,hb,size,bound⟩ := h
  refine ⟨layer i A,layer_mem_layers i ha,layer i B,layer_mem_layers i hb,?_,?_⟩
  · simpa only [card_layer] using size
  · rintro ⟨j,x⟩
    apply (toward_initial G C D q j i x y).trans
    by_cases eq : j = i
    · subst j
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simpa [ha,hb] using bound x
    · simp [eq]

omit [DecidableEq V] [Fintype V] in
private theorem initial_levels {J : Type} (i : J) (c : V → ℕ) (U : Finset V) (j : ℕ) :
    Stage.level (layer i U) (fun v => c v.2) j = layer i (Stage.level U c j) := by
  ext x
  simp [Stage.level, and_assoc]

theorem Boundary.initial_copies {c : V → ℕ} (h : Boundary G D U c T d N β)
    (C : Finset E) (q : V → ℕ) (i : Copies d) :
    Boundary ((G.spanning C).restored (d := d) q) (initial C D q d) (layer i U)
      (fun v => c v.2) (TotalColoring.Restore.layers (Copies d) T) d N β := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨j,y⟩ hy
    rw [initial_card]
    exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans
      (h.degree y ((mem_layer _ _ _).mp hy).2)
  · exact fun v hv => h.cap v.2 ((mem_layer _ _ _).mp hv).2
  · rw [layer, sum_map]
    exact h.weight
  · rw [initial_levels, card_layer]
    exact h.active
  · rintro ⟨j,y⟩ hy pos
    obtain ⟨eq,mem⟩ : i = j ∧ y ∈ U := (mem_layer _ _ _).mp hy
    subst j
    exact (h.covers y mem pos).initial_copies C q i
  · intro j hj
    rw [initial_levels]
    exact layer_mem_layers i (h.layers j hj)

theorem Tests.initial_copies (u : Tests G D T B Y c a d N p)
    (C : Finset E) (q : V → ℕ) :
    Tests ((G.spanning C).restored (d := d) q) (initial C D q d)
      (layers (Copies d) T) (fun z : Copies d × I => initial C (B z.2) q d)
      (parts (Copies d) Y) (fun z v => c z.2 v.2) (fun z => a z.2) d N p := by
  refine ⟨?_,?_,?_,?_,?_,?_,fun z => u.param z.2,
    fun z => (u.boundary z.2).initial_copies C q z.1⟩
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
    exact (u.cover x).initial_copies C q i
  · intro z
    rw [parts, card_layer]
    exact u.pads z.2
  · exact fun _ _ ne => parts_disjoint (Copies d) (fun i j => u.sep i j) ne

end
end MultiTotal.Stage
