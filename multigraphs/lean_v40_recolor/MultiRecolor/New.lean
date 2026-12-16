import MultiRecolor.Names

/-!
# Matching names supplied by the selected paths

A vertex of a selected path receives a new name precisely when its
jump has a physical representative. The same choice in both directions
makes the incident name unique. Earlier insertions are excluded by
their endpoint pairs, even if the host has parallel names.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

section Added

variable {V E C : Type} [Fintype E] [DecidableEq E] {m : ℕ}
    (G : Graph V E) (R F : Finset E) (u : ℝ) (L : Matrix V V ℝ)
    (K : Trial V C m → Prop)

theorem mem_packEdges {c : C} {e : E} :
    e ∈ packEdges G R F u L K c ↔
      ∃ p, K p ∧ p.1 = c ∧ Jump p (G.a e) (G.b e) ∧
        pick G R F u L (G.a e) (G.b e) = some e := by
  rw [packEdges, mem_filter, and_iff_right (mem_univ _)]

theorem packEdges_subset (c : C) : packEdges G R F u L K c ⊆ R \ F := by
  intro e he
  obtain ⟨_,_,_,_,name⟩ := (mem_packEdges G R F u L K).mp he
  obtain ⟨hr,hf,_⟩ := pick_some G R F u L name
  exact mem_sdiff.mpr ⟨hr,hf⟩

theorem packEdges_named {p : Trial V C m} (hp : K p) {v w : V} {e : E}
    (jump : Jump p v w) (name : pick G R F u L v w = some e) :
    e ∈ G.star (packEdges G R F u L K p.1) v := by
  rw [Graph.mem_star, mem_packEdges]
  rcases pick_edge G R F u L name with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨⟨p,hp,rfl,jump,name⟩,Or.inl rfl⟩
  · exact ⟨⟨p,hp,rfl,jump.symm,(pick_symm G R F u L _ _).trans name⟩,Or.inr rfl⟩

theorem packEdges_witness {c : C} {v : V} {e : E}
    (he : e ∈ G.star (packEdges G R F u L K c) v) :
    ∃ p, K p ∧ p.1 = c ∧ ∃ w, Jump p v w ∧ pick G R F u L v w = some e := by
  obtain ⟨mem,inc⟩ := G.mem_star.mp he
  obtain ⟨p,hp,hc,jump,name⟩ := (mem_packEdges G R F u L K).mp mem
  refine ⟨p,hp,hc,?_⟩
  rcases inc with rfl | rfl
  · exact ⟨G.b e,jump,name⟩
  · exact ⟨G.a e,jump.symm,(pick_symm G R F u L _ _).trans name⟩

variable [Fintype V] [DecidableEq V]

theorem packEdges_support (c : C) (e : E) (he : e ∈ packEdges G R F u L K c) :
    G.a e ∈ packSites K c ∧ G.b e ∈ packSites K c := by
  obtain ⟨p,hp,hc,jump,_⟩ := (mem_packEdges G R F u L K).mp he
  exact ⟨mem_filter.mpr ⟨mem_univ _,p,hp,hc,jump.visited⟩,
    mem_filter.mpr ⟨mem_univ _,p,hp,hc,jump.symm.visited⟩⟩

variable {K} {S : Finset V} {T τ : ℝ} {X : System C S m T τ}
    {H : System.Transfers V C} (pack : X.Pack H K) {p : Trial V C m} {v w : V}

include pack

theorem packEdges_matching (c : C) : G.Matching (packEdges G R F u L K c) := by
  intro x
  refine card_le_one.mpr ?_
  intro e he f hf
  obtain ⟨p,hp,hc,y,jump,name⟩ := packEdges_witness G R F u L K he
  obtain ⟨q,hq,hd,z,step,other⟩ := packEdges_witness G R F u L K hf
  have same := pack.same hp hq (hc.trans hd.symm) jump.visited step.visited
  subst q
  rw [X.jump_unique (pack.allowed p hp).2 step jump] at other
  exact Option.some.inj (name.symm.trans other)

theorem packEdges_distinct : Pairwise fun i j =>
    Disjoint (packEdges G R F u L K i) (packEdges G R F u L K j) := by
  intro i j ne
  refine disjoint_left.mpr ?_
  intro e hi hj
  obtain ⟨p,hp,hc,a,_⟩ := (mem_packEdges G R F u L K).mp hi
  obtain ⟨q,hq,hd,b,_⟩ := (mem_packEdges G R F u L K).mp hj
  have eq := pack.jump_path hp hq a b
  subst q
  exact ne (hc.symm.trans hd)

theorem packEdges_at (hp : K p) (hx : v ∈ visits p) {e : E} :
    e ∈ G.star (packEdges G R F u L K p.1) v ↔
      ∃ w, Jump p v w ∧ pick G R F u L v w = some e := by
  constructor
  · intro he
    obtain ⟨q,hq,hc,w,jump,name⟩ := packEdges_witness G R F u L K he
    have eq := pack.same hq hp hc jump.visited hx
    subst q
    exact ⟨w,jump,name⟩
  · rintro ⟨w,jump,name⟩
    exact packEdges_named G R F u L K hp jump name

theorem packEdges_hit (hp : K p) (hx : v ∈ visits p) :
    (G.star (packEdges G R F u L K p.1) v).Nonempty ↔
      ∃ w, Jump p v w ∧ pick G R F u L v w ≠ none := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨w,jump,name⟩ := (packEdges_at G R F u L pack hp hx).mp he
    exact ⟨w,jump,by rw [name]; simp⟩
  · rintro ⟨w,jump,existsName⟩
    cases name : pick G R F u L v w with
    | none => exact (existsName name).elim
    | some e => exact ⟨e,packEdges_named G R F u L K hp jump name⟩

theorem packEdges_jump (hp : K p) (jump : Jump p v w) :
    (G.star (packEdges G R F u L K p.1) v).Nonempty ↔ pick G R F u L v w ≠ none := by
  rw [packEdges_hit G R F u L pack hp jump.visited]
  constructor
  · rintro ⟨z,other,name⟩
    rwa [X.jump_unique (pack.allowed p hp).2 other jump] at name
  · exact fun name => ⟨w,jump,name⟩

theorem packEdges_not_inserted {c : C} {e : E} (he : e ∈ packEdges G R F u L K c) :
    (G.a e,G.b e) ∉ H.inserted := by
  obtain ⟨q,hq,_,⟨i,pair⟩,_⟩ := (mem_packEdges G R F u L K).mp he
  intro old
  apply (pack.allowed q hq).1.2.2.2 (G.a e,G.b e) old i
  exact shared_edge (x := G.a e) (y := G.b e) (Or.inl ⟨rfl,rfl⟩) pair

end Added

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype C] [DecidableEq C] {G : Graph V E} {R F : Finset E}
    {A B : I → Finset V} {U Y : C → Finset E} {S : Finset V}
    {d n m : ℕ} {u κ g z γ T τ : ℝ} {K : Trial V C m → Prop}
    {X : System C S m T τ} {H : System.Transfers V C}
    {x : Index (misses G U S) → Pick V n}
    (spec : PathEstimates G U R F A B S u z γ d X) (pack : X.Pack H K)
    (swaps : Swaps G R F U S A B u x Y d κ g)
    (ins : H.inserted = insertPairs G R F u (short A B (remain (actual G R u))) x)

include spec pack swaps ins

theorem PathEstimates.packEdges_fresh (i j : C) :
    Disjoint (packEdges G R F u (short A B (remain (actual G R u))) K i) (Y j) := by
  refine disjoint_left.mpr ?_
  intro e he old
  simp only [swaps.names, switched, mem_union, mem_filter] at old
  rcases old with base | add
  · exact disjoint_left.mp (spec.avoid j) base.1
      (mem_union_left _ (mem_sdiff.mp (packEdges_subset G R F u (short A B (remain (actual G R u))) K i he)).1)
  apply packEdges_not_inserted G R F u (short A B (remain (actual G R u))) pack he
  rw [ins]
  exact mem_image_of_mem (fun a => (G.a a,G.b a)) (mem_biUnion.mpr ⟨j,mem_univ _,add⟩)

theorem PathEstimates.packSwitch
    (closed : ∀ c, ∀ e ∈ Y c, G.a e ∈ packSites K c ↔ G.b e ∈ packSites K c) :
    SwitchData G Y (packSites K) (packEdges G R F u (short A B (remain (actual G R u))) K) :=
  ⟨swaps.matchings, swaps.separate, closed, packEdges_matching G R F u _ pack,
    packEdges_distinct G R F u _ pack, spec.packEdges_fresh pack swaps ins,
    packEdges_support G R F u _ K⟩

end
end MultiTotal.Walk
