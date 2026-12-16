import MultiStep.Back

/-!
## Exact names of returned matchings

Each name of the stripped graph was an old name in C. The embedding
forgets the subtype proofs and the left injection of the overlay.
It preserves the selected name even when there are parallel copies.
-/

namespace MultiTotal.Stage

open Finset Graph Protect TotalColoring.Host
open scoped Classical
noncomputable section

private theorem exact_classes {X L D : Type} [Fintype L] [DecidableEq D] {r : ℕ}
    (H : Graph X D) {K : Graph X L} (A : K.Painting (Fin r))
    (back : L ↪ D) (inc : ∀ x e, H.Inc x (back e) ↔ K.Inc x e)
    (T : Fin r → Finset D) (eq : ∀ j, T j = (univ.filter fun e => A.color e = j).map back) :
    (∀ j, H.Matching (T j)) ∧ (Pairwise fun i j => Disjoint (T i) (T j)) ∧
      (∀ j x, (H.star (T j) x).Nonempty ↔ A.hit j x) ∧ univ.biUnion T = univ.map back := by
  have mem (j : Fin r) (e : D) : e ∈ T j ↔ ∃ s, A.color s = j ∧ back s = e := by
    simp only [eq, mem_map, mem_filter, mem_univ, true_and]
  have at_vertex (j : Fin r) (x : X) (e : D) :
      e ∈ H.star (T j) x ↔ ∃ s, K.Inc x s ∧ A.color s = j ∧ back s = e := by
    rw [H.mem_star, mem]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hx⟩
      exact ⟨s, (inc x s).mp hx, hs, rfl⟩
    · rintro ⟨s, hs, hc, rfl⟩
      exact ⟨⟨s, hc, rfl⟩, (inc x s).mpr hs⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j x
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨s, xs, hs, rfl⟩ := (at_vertex j x e).mp he
    obtain ⟨t, xt, ht, rfl⟩ := (at_vertex j x f).mp hf
    exact congrArg back (A.proper xs xt (hs.trans ht.symm))
  · intro i j ne
    apply disjoint_left.mpr
    intro e hi hj
    obtain ⟨s, hs, rfl⟩ := (mem i e).mp hi
    obtain ⟨t, ht, h⟩ := (mem j _).mp hj
    exact ne (hs.symm.trans ((congrArg A.color (back.injective h).symm).trans ht))
  · intro j x
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨s, hx, hc, _⟩ := (at_vertex j x e).mp he
      exact ⟨s, hx, hc⟩
    · rintro ⟨s, hx, hc⟩
      exact ⟨back s, (at_vertex j x _).mpr ⟨s, hx, hc, rfl⟩⟩
  · ext e
    rw [mem_biUnion, mem_map]
    constructor
    · rintro ⟨j, _, he⟩
      obtain ⟨s, _, h⟩ := (mem j e).mp he
      exact ⟨s, mem_univ _, h⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨A.color s, mem_univ _, (mem _ _).mpr ⟨s, rfl, rfl⟩⟩

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    (U : Fin r → Finset (↥C ⊕ J.edgeSet))
    (A : (stripped G P Q C J U).Painting (Fin r)) (T : Fin r → Finset (G.padHost P Q).EdgeType)

local notation "H" => G.padHost P Q

def ExactNames : Prop :=
  ∃ back : ↥(strip G P Q C J U) ↪ (H).EdgeType,
    (∀ e, ∃ t : ↥C, e.val = Sum.inl t ∧ back e = t.val) ∧
    (∀ j, T j = (univ.filter fun e => A.color e = j).map back) ∧
    univ.biUnion T = univ.map back

variable {G P Q C J U A T} {R F : Finset (G.padHost P Q).EdgeType}

theorem ExactNames.mem (h : ExactNames G P Q C J U A T) (t : ↥C) (j : Fin r) :
    t.val ∈ T j ↔ Sum.inl t ∈ paintClass A j := by
  obtain ⟨back, old, cls, _⟩ := h
  rw [cls j, mem_map, mem_paintClass]
  constructor
  · rintro ⟨e, he, same⟩
    obtain ⟨u, hu, eq⟩ := old e
    have ut : u = t := Subtype.ext (eq.symm.trans same)
    have val : e.val = Sum.inl t := hu.trans (congrArg Sum.inl ut)
    have hit := e.property
    rw [val] at hit
    exact ⟨hit, (congrArg A.color (Subtype.ext val.symm)).trans (mem_filter.mp he).2⟩
  · rintro ⟨hit, color⟩
    obtain ⟨u, hu, eq⟩ := old ⟨Sum.inl t, hit⟩
    exact ⟨⟨Sum.inl t, hit⟩, mem_filter.mpr ⟨mem_univ _, color⟩,
      eq.trans (congrArg Subtype.val (Sum.inl.inj hu).symm)⟩

theorem ExactNames.used (h : ExactNames G P Q C J U A T) (t : ↥C) :
    t.val ∈ univ.biUnion T ↔ Sum.inl t ∈ strip G P Q C J U := by
  rw [← paintClass_union A]
  simp only [mem_biUnion, h.mem]

theorem Recolored.back_exact [DecidableRel J.Adj]
    {w : G.PadVertex P N d → G.PadVertex P N d → ℝ} {η : ℝ}
    (a : Recolored G P Q C J U A w η)
    (safe : ∀ x y, J.Adj x y → NewPair ((H).view univ)
      (side G P N d true) (side G P N d false) x y)
    (avoid : Disjoint C (R ∪ F)) :
    ∃ T : Fin r → Finset (H).EdgeType,
      Returned G P Q C J U A R F T ∧ ExactNames G P Q C J U A T := by
  choose t ht using strip_old G P Q C J U safe
  have inj : Function.Injective (fun e => (t e).val) := by
    intro e f eq
    have same : t e = t f := Subtype.ext eq
    exact Subtype.ext ((ht e).trans (same ▸ (ht f).symm))
  let back : ↥(strip G P Q C J U) ↪ (H).EdgeType := ⟨fun e => (t e).val, inj⟩
  have ends (e) : (H).a (back e) = (onHost G P Q C J).a e.val ∧
      (H).b (back e) = (onHost G P Q C J).b e.val := by
    rw [ht]
    exact ⟨rfl, rfl⟩
  have inc (x e) : (H).Inc x (back e) ↔ (stripped G P Q C J U).Inc x e := by
    rw [Graph.Inc, (ends e).1, (ends e).2]
    rfl
  let T (j : Fin r) := (univ.filter fun e => A.color e = j).map back
  obtain ⟨thin, sep, hit, total⟩ := exact_classes (H) A back inc T (fun _ => rfl)
  have sub (j) : T j ⊆ C := by
    intro e he
    obtain ⟨s, _, rfl⟩ := mem_map.mp he
    exact (t s).property
  refine ⟨T, ⟨thin, sep, sub, fun j => avoid.mono_left (sub j), ?_, hit, ?_⟩,
    back, fun e => ⟨t e, ht e, rfl⟩, fun _ => rfl, total⟩
  · intro j e he
    obtain ⟨s, _, rfl⟩ := mem_map.mp he
    rw [(ends s).1, (ends s).2]
    exact ((mem_strip G P Q C J U).mp s.property).2
  · intro j x
    have eq : (regionNeighbors G P Q x).filter (fun y => ¬ ((H).star (T j) y).Nonempty) =
        (regionNeighbors G P Q x).filter (fun y => ¬ A.hit j y) :=
      filter_congr fun y _ => not_congr (hit j y)
    rw [eq]
    exact a.spread.size j _ (watch_neighbors G P Q x)

end
end MultiTotal.Stage
