import MultiTotal.BalanceMoves

/-!
# Lemma 2.3 and the range estimate

An involution of the family records the pairing. A fixed point is an
unpaired set. On the union of each pair the second score counts covered
vertices on one side and uncovered vertices on the other. Subtracting
the size of the second side recovers the signed difference.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Kempe
open scoped Classical
noncomputable section

variable {V E C : Type} {G : Graph V E}

structure PairedParts (V : Type) where
  parts : Finset (Finset V)
  disj : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T
  mate : Finset V → Finset V
  closed : ∀ S ∈ parts, mate S ∈ parts
  inv : ∀ S ∈ parts, mate (mate S) = S

namespace PairedParts

variable (F : PairedParts V)

def blocks := F.parts.image fun S => S ∪ F.mate S

private theorem unique {S T : Finset V} {x : V} (hs : S ∈ F.parts) (ht : T ∈ F.parts)
    (hx : x ∈ S) (hy : x ∈ T) : S = T :=
  by_contra fun ne => disjoint_left.mp (F.disj S hs T ht ne) hx hy

private theorem block_mem {S : Finset V} (hs : S ∈ F.parts) : S ∪ F.mate S ∈ F.blocks :=
  mem_image.mpr ⟨S, hs, rfl⟩

private theorem locate {U : Finset V} {x : V} (hu : U ∈ F.blocks) (hx : x ∈ U) :
    ∃ S ∈ F.parts, x ∈ S ∧ U = S ∪ F.mate S := by
  obtain ⟨S, hs, rfl⟩ := mem_image.mp hu
  rcases mem_union.mp hx with h | h
  · exact ⟨S, hs, h, rfl⟩
  · exact ⟨F.mate S, F.closed _ hs, h, by rw [F.inv S hs, union_comm]⟩

variable [Fintype V]

def flipped (x : V) := ∃ S ∈ F.parts, x ∈ S ∧
  (Fintype.equivFin (Finset V)) S < (Fintype.equivFin (Finset V)) (F.mate S)

private theorem side {x : V} {S : Finset V} (hs : S ∈ F.parts) (hx : x ∈ S) :
    F.flipped x ↔ (Fintype.equivFin (Finset V)) S <
      (Fintype.equivFin (Finset V)) (F.mate S) := by
  refine ⟨?_, fun h => ⟨S, hs, hx, h⟩⟩
  rintro ⟨T, ht, hy, lt⟩
  rwa [F.unique hs ht hx hy]

theorem grouping : Grouping F.parts F.blocks F.flipped := by
  refine ⟨F.disj, ?_, fun S hs => ⟨_, F.block_mem hs, subset_union_left⟩, ?_⟩
  · intro U hu W hw ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨S, hs, sx, rfl⟩ := F.locate hu hx
    obtain ⟨T, ht, tx, rfl⟩ := F.locate hw hy
    exact ne (by rw [F.unique hs ht sx tx])
  · intro S hs x hx y hy
    exact (F.side hs hx).trans (F.side hs hy).symm

private theorem score_eq (A : G.Painting C) {S T : Finset V} (sep : Disjoint S T)
    (pos : ∀ x ∈ S, ¬ F.flipped x) (neg : ∀ x ∈ T, F.flipped x) (i : C) :
    A.level F.flipped (S ∪ T) i + A.coverage T i = A.coverage S i + T.card := by
  have l : S.filter (signed F.flipped (A.hit i)) = S.filter (A.hit i) :=
    filter_congr (fun x hx => by simp [signed, pos x hx])
  have r : T.filter (signed F.flipped (A.hit i)) = T.filter (fun x => ¬ A.hit i x) :=
    filter_congr (fun x hx => by simp [signed, neg x hx])
  have count := card_filter_add_card_filter_not (s := T) (A.hit i)
  unfold Painting.level Painting.coverage
  rw [filter_union, card_union_of_disjoint
    (sep.mono (filter_subset _ _) (filter_subset _ _)), l, r]
  omega

def Balanced (A : G.Painting C) : Prop :=
  A.Plain F.parts ∧ ∀ S ∈ F.parts, ∀ i j,
    (A.coverage S i : ℤ) - A.coverage (F.mate S) i ≤
      (A.coverage S j : ℤ) - A.coverage (F.mate S) j + 2

theorem balanced {A : G.Painting C} (h : A.Evenly F.parts F.blocks F.flipped) :
    F.Balanced A := by
  refine ⟨h.1, ?_⟩
  intro S hs i j
  by_cases eq : S = F.mate S
  · rw [← eq]
    omega
  have sep := F.disj _ hs _ (F.closed _ hs) eq
  have other {x : V} (hx : x ∈ F.mate S) :
      F.flipped x ↔ (Fintype.equivFin (Finset V)) (F.mate S) <
        (Fintype.equivFin (Finset V)) S := by
    rw [F.side (F.closed S hs) hx, F.inv S hs]
  rcases lt_or_gt_of_ne ((Fintype.equivFin (Finset V)).injective.ne eq) with lt | gt
  · have row := F.score_eq A sep.symm
      (fun _ hx => mt (other hx).mp lt.not_gt) (fun _ hx => (F.side hs hx).mpr lt)
    have cmp := h.2 _ (F.block_mem hs) j i
    rw [union_comm] at cmp
    have := row i
    have := row j
    omega
  · have row := F.score_eq A sep
      (fun _ hx => mt (F.side hs hx).mp gt.not_gt) (fun _ hx => (other hx).mpr gt)
    have cmp := h.2 _ (F.block_mem hs) i j
    have := row i
    have := row j
    omega

/-- This stronger invariant is retained after switching any selection of
groups. Each group is a component of the two colors joined at paired ends. -/
def Ready (A : G.Painting C) : Prop := A.Evenly F.parts F.blocks F.flipped

theorem groups {A : G.Painting C} (h : F.Ready A) (a b : C) :
    ∃ D : Double F.parts F.blocks F.flipped (A.hit a) (A.hit b),
      (∀ k, (univ.filter fun x => (A.joined a b D.outer).connectedComponentMk x = k ∧
        (A.hit a x ↔ ¬A.hit b x) ∧ ¬∃ S ∈ F.parts, x ∈ S).card ≤ 2) ∧
      ∀ choose : (A.joined a b D.outer).ConnectedComponent → Prop,
        ∃ B : G.Painting C, F.Ready B ∧ F.Balanced B ∧
          ∀ e, B.color e = Painting.nodePerm a b
            (fun v => choose ((A.joined a b D.outer).connectedComponentMk v)) (G.a e) (A.color e) := by
  obtain ⟨D, ends, swap⟩ := A.regroup F.grouping h a b
  refine ⟨D, ?_, ?_⟩
  · intro k
    apply le_trans _ (ends k)
    apply card_le_card
    intro x hx
    obtain ⟨hu, eq, p, outside⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hu, eq, p, ?_⟩
    rintro ⟨U, hU, hx⟩
    obtain ⟨S, hs, sx, _⟩ := F.locate hU hx
    exact outside ⟨S, hs, sx⟩
  · intro choose
    obtain ⟨B, good, eq⟩ := swap choose
    exact ⟨B, good, F.balanced good, eq⟩

end PairedParts

/-- Lemma 2.3. Apply `PairedParts.groups` to the retained invariant after
each swap. The color type stays the same throughout. -/
theorem balance_counts [Fintype V] [Fintype E] {t : ℕ} (p : G.Edges t)
    (F : PairedParts V) : ∃ A : G.Painting (Fin t), F.Ready A ∧ F.Balanced A := by
  obtain ⟨c, hc, hr⟩ := p
  let A : G.Painting (Fin t) :=
    ⟨fun e => ⟨c e, hr e⟩, fun {v e f} he hf eq =>
      hc v (G.mem_star.mpr ⟨mem_univ _, he⟩) (G.mem_star.mpr ⟨mem_univ _, hf⟩)
        (congrArg Fin.val eq)⟩
  obtain ⟨B, h⟩ := A.evenly F.grouping
  exact ⟨B, h, F.balanced h⟩

/-- The integer range estimate following Lemma 2.3. -/
theorem range_two [Fintype C] (s : C → ℤ) (h : ∀ i j, s i ≤ s j + 2) :
    (∑ i, |s i|) ≤ max (Fintype.card C : ℤ) |∑ i, s i| := by
  by_cases mixed : (∃ i, s i < 0) ∧ ∃ j, 0 < s j
  · obtain ⟨⟨i, hi⟩, j, hj⟩ := mixed
    have bound (k : C) : |s k| ≤ 1 := by
      have := h k i
      have := h j k
      exact abs_le.mpr ⟨by omega, by omega⟩
    apply le_trans _ (le_max_left _ _)
    simpa using sum_le_sum (s := univ) (fun k _ => bound k)
  · apply le_trans _ (le_max_right _ _)
    rcases not_and_or.mp mixed with left | right
    · have eq (k : C) := abs_of_nonneg (le_of_not_gt (not_exists.mp left k))
      simp_rw [eq]
      exact le_abs_self _
    · have eq (k : C) := abs_of_nonpos (le_of_not_gt (not_exists.mp right k))
      simp_rw [eq]
      rw [sum_neg_distrib]
      exact neg_le_abs _

end
end MultiTotal.Graph
