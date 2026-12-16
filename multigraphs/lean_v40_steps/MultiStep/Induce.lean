import MultiStep.Free

/-!
## Restriction to active vertices

Inducing on the active set keeps the original name of every surviving
edge. A matching can always be restricted. For a class whose endpoints
were already active, its incidences and its coverage on each side are
unchanged. For a reserve the matrix entries on active pairs agree even
when some other edges are lost.
-/

namespace MultiTotal.Walk

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (L : Finset V)

def induced : Graph (↥L) (↥(G.inside L)) where
  a e := ⟨G.a e, (mem_filter.mp e.property).2.1⟩
  b e := ⟨G.b e, (mem_filter.mp e.property).2.2⟩
  ne e h := G.ne e (congrArg Subtype.val h)

@[simp] theorem induced_inc (x : L) (e : G.inside L) :
    (induced G L).Inc x e ↔ G.Inc x.val e.val := by
  simp only [Graph.Inc, induced, Subtype.ext_iff]

theorem bundle_inside (x y : L) : G.bundle x.val y.val ⊆ G.inside L := by
  intro e he
  obtain ⟨_, ne, a, b⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hx := x.property
  have hy := y.property
  grind [Graph.Inc]

variable [DecidableEq E] {U R : Finset E}

def narrow (U : Finset E) : Finset (↥(G.inside L)) :=
  univ.filter fun e => e.val ∈ U

@[simp] theorem mem_narrow {e : G.inside L} : e ∈ narrow G L U ↔ e.val ∈ U := by
  simp [narrow]

theorem narrow_mono (sub : U ⊆ R) : narrow G L U ⊆ narrow G L R :=
  fun _ h => (mem_narrow G L).mpr (sub ((mem_narrow G L).mp h))

theorem narrow_disjoint (hd : Disjoint U R) : Disjoint (narrow G L U) (narrow G L R) :=
  disjoint_left.mpr fun _ h k =>
    disjoint_left.mp hd ((mem_narrow G L).mp h) ((mem_narrow G L).mp k)

theorem narrow_pairwise {I : Type} {T : I → Finset E}
    (hd : Pairwise fun i j => Disjoint (T i) (T j)) :
    Pairwise fun i j => Disjoint (narrow G L (T i)) (narrow G L (T j)) :=
  fun _ _ ne => narrow_disjoint G L (hd ne)

theorem narrow_union (U R : Finset E) :
    narrow G L (U ∪ R) = narrow G L U ∪ narrow G L R := by
  ext e
  simp only [mem_narrow, mem_union]

theorem narrow_inter (U R : Finset E) :
    narrow G L (U ∩ R) = narrow G L U ∩ narrow G L R := by
  ext e
  simp only [mem_narrow, mem_inter]

theorem narrow_sdiff (U R : Finset E) :
    narrow G L (U \ R) = narrow G L U \ narrow G L R := by
  ext e
  simp only [mem_narrow, mem_sdiff]

theorem map_narrow (U : Finset E) :
    (narrow G L U).map (Function.Embedding.subtype (fun e => e ∈ G.inside L)) =
      U ∩ G.inside L := by
  ext e
  rw [mem_map, mem_inter]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(mem_narrow G L).mp hz, z.property⟩
  · rintro ⟨hu, he⟩
    exact ⟨⟨e, he⟩, (mem_narrow G L).mpr hu, rfl⟩

theorem narrow_card_le (U : Finset E) : (narrow G L U).card ≤ U.card := by
  have h := congrArg card (map_narrow G L U)
  rw [card_map] at h
  exact h.le.trans (card_le_card inter_subset_left)

theorem narrow_card (sub : U ⊆ G.inside L) : (narrow G L U).card = U.card := by
  simpa only [card_map, inter_eq_left.mpr sub] using congrArg card (map_narrow G L U)

theorem narrow_star_set (U : Finset E) (x : L) :
    (induced G L).star (narrow G L U) x = narrow G L (G.star U x.val) := by
  ext e
  simp only [Graph.mem_star, mem_narrow, induced_inc]

theorem narrow_star_le (U : Finset E) (x : L) :
    ((induced G L).star (narrow G L U) x).card ≤ (G.star U x.val).card := by
  rw [narrow_star_set]
  exact narrow_card_le G L _

theorem narrow_star (sub : U ⊆ G.inside L) (x : L) :
    ((induced G L).star (narrow G L U) x).card = (G.star U x.val).card := by
  rw [narrow_star_set]
  exact narrow_card G L (fun _ h => sub ((G.mem_star).mp h).1)

theorem narrow_matching (hm : G.Matching U) :
    (induced G L).Matching (narrow G L U) :=
  fun x => (narrow_star_le G L U x).trans (hm x.val)

theorem induced_bundle (x y : L) :
    (induced G L).bundle x y = narrow G L (G.bundle x.val y.val) := by
  ext e
  simp only [mem_narrow, Graph.bundle, mem_filter, mem_univ, true_and, induced_inc,
    ne_eq, Subtype.ext_iff]

omit [DecidableEq E] in
theorem induced_mu [Fintype V] : (induced G L).mu ≤ G.mu := by
  refine Finset.sup_le fun x _ => Finset.sup_le fun y _ => ?_
  rw [induced_bundle G L x y, narrow_card G L (bundle_inside G L x y)]
  exact G.bundle_le _ _

theorem narrow_actual (U : Finset E) (u : ℝ) (x y : L) :
    actual (induced G L) (narrow G L U) u x y = actual G U u x.val y.val := by
  rw [actual_apply, actual_apply, induced_bundle, ← narrow_inter,
    narrow_card G L (inter_subset_right.trans (bundle_inside G L x y))]

theorem narrow_some (sub : U ⊆ G.inside L) (x : L) :
    ((induced G L).star (narrow G L U) x).Nonempty ↔ (G.star U x.val).Nonempty := by
  rw [← card_pos, ← card_pos, narrow_star G L sub x]

theorem narrow_hits (sub : U ⊆ G.inside L) (A : Finset (↥L)) :
    hits (induced G L) (narrow G L U) A =
      hits G U (A.map (Function.Embedding.subtype (fun x => x ∈ L))) := by
  unfold hits
  rw [filter_map, card_map]
  exact congrArg (fun Z : Finset (↥L) => (Z.card : ℝ))
    (filter_congr fun x _ => narrow_some G L sub x)

theorem narrow_occupied {A B : Finset (↥L)} {η d : ℝ} (sub : U ⊆ G.inside L)
    (o : Occupied G U (A.map (Function.Embedding.subtype (fun x => x ∈ L)))
      (B.map (Function.Embedding.subtype (fun x => x ∈ L))) η d) :
    Occupied (induced G L) (narrow G L U) A B η d := by
  constructor
  · rw [narrow_hits G L sub]
    exact o.left
  · rw [narrow_hits G L sub]
    exact o.right
  · simp only [narrow_hits G L sub]
    simpa only [card_map] using o.discrepancy

variable {A B : Finset (↥L)} {D : V → ℝ} {d N γ η : ℝ}

theorem narrow_side_data (sub : U ⊆ G.inside L)
    (p : SideData G U D (A.map (Function.Embedding.subtype (fun x => x ∈ L))) d N γ η) :
    SideData (induced G L) (narrow G L U) (fun x => D x.val) A d N γ η := by
  constructor
  · simpa only [card_map] using p.size
  · intro x hx
    rw [narrow_star G L sub]
    exact p.split x.val (mem_map.mpr ⟨x, hx, rfl⟩)
  · intro x hx
    exact p.point x.val (mem_map.mpr ⟨x, hx, rfl⟩)
  · simpa only [sum_map, Function.Embedding.subtype_apply] using p.total

theorem narrow_pair_data (sub : U ⊆ G.inside L)
    (p : PairData G U D (A.map (Function.Embedding.subtype (fun x => x ∈ L)))
      (B.map (Function.Embedding.subtype (fun x => x ∈ L))) d N γ η) :
    PairData (induced G L) (narrow G L U) (fun x => D x.val) A B d N γ η := by
  refine ⟨narrow_side_data G L sub p.left, narrow_side_data G L sub p.right, ?_, ?_, ?_⟩
  · simpa only [width, card_map] using p.size
  · simpa only [card_map] using p.small
  · simpa only [sum_map, Function.Embedding.subtype_apply, card_map] using p.balance

end
end MultiTotal.Walk
