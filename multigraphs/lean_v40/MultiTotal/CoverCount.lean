import MultiTotal.CoverMarks
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting the edges at marked vertices

Each arc with head in X uses a distinct edge name. The matching contributes
a further distinct edge for each outside tail sending an arc into X. Compare
this lower bound with the capacity of the original partition on the same
edge names.
-/

namespace MultiTotal.Graph.Covering

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {H M R M₀ R₀ : Finset E}
  {T W X : Finset V} {f f₀ : E → V}

def headOf (G : Graph V E) (f : E → V) (e : E) : V :=
  if G.a e = f e then G.b e else G.a e

theorem head_spec (G : Graph V E) (f : E → V) (e : E) :
    G.Inc (headOf G f e) e ∧ f e ≠ headOf G f e := by
  unfold headOf
  split
  · next ha => exact ⟨Or.inr rfl, fun eq => G.ne e (ha.trans eq)⟩
  · next ha => exact ⟨Or.inl rfl, fun eq => ha eq.symm⟩

theorem degree_sum (A : Admissible G H T W M R f) (v : V) :
    (G.star H v).card = (G.star M v).card + (G.star R v).card := by
  rw [← A.union]
  unfold star
  rw [filter_union]
  exact card_union_of_disjoint (A.disj.mono (filter_subset _ _) (filter_subset _ _))

theorem split_arcs (A : Admissible G H T W M R f) (v : V) :
    (G.star R v).card ≤ (R.filter fun e => headOf G f e = v).card +
      (if v ∈ T then 1 else 0) := by
  let I := R.filter fun e => headOf G f e = v
  let O := R.filter fun e => f e = v
  have sub : G.star R v ⊆ I ∪ O := by
    intro e he
    obtain ⟨hr, hv⟩ := G.mem_star.mp he
    have hu := (A.tail e hr).1
    obtain ⟨hi, hne⟩ := head_spec G f e
    rcases ends hu hi hne hv with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨hr, h.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hr, h.symm⟩)
  have out : O.card ≤ (if v ∈ T then 1 else 0) := by
    split
    · apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha', ea⟩ := mem_filter.mp ha
      obtain ⟨hb', eb⟩ := mem_filter.mp hb
      exact A.inj ha' hb' (ea.trans eb.symm)
    · next hn =>
      have empty : O = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hr, eq⟩ := mem_filter.mp he
        exact hn (eq ▸ (A.tail e hr).2)
      rw [empty, card_empty]
  exact (card_le_card sub).trans ((card_union_le I O).trans (Nat.add_le_add_left out _))

/-- The extra unit at the initial uncovered mark makes the estimate strict. -/
theorem lower (A₀ : Admissible G H T W M₀ R₀ f₀) (A : Admissible G H T W M R f)
    {z : V} (hz : z ∈ X) (miss : ¬Hit G M z)
    (hd : ∀ v ∈ X, 1 + 2 * (if v ∈ T then 1 else 0) ≤ (G.star R₀ v).card) :
    (∑ v ∈ X, (G.star M₀ v).card) + (X.filter fun v => v ∈ T).card <
      (R.filter fun e => headOf G f e ∈ X).card := by
  have bound (v : V) (hv : v ∈ X) :
      (G.star M₀ v).card + (if v ∈ T then 1 else 0) + 1 ≤
        (R.filter fun e => headOf G f e = v).card + (G.star M v).card := by
    have h₁ := (degree_sum A₀ v).symm.trans (degree_sum A v)
    have h₂ := hd v hv
    have h₃ := split_arcs A v
    omega
  rw [card_filter (fun v => v ∈ T), ← sum_add_distrib,
    ← sum_card_fiberwise_eq_card_filter R X (headOf G f)]
  refine sum_lt_sum (fun v hv => ?_) ⟨z, hz, ?_⟩
  · have h := bound v hv
    have hm := A.matching v
    omega
  · have empty : G.star M z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hr, hi⟩ := G.mem_star.mp he
      exact miss ⟨e, hr, hi⟩
    have h := bound z hz
    rw [empty, card_empty] at h
    omega

/-- Count a set of edges that meet X and have both ends in X ∪ S using
the original matching and tail assignment. -/
theorem upper (A₀ : Admissible G H T W M₀ R₀ f₀) {Y : Finset E} {S : Finset V}
    (ys : Y ⊆ H) (meet : ∀ e ∈ Y, ∃ v ∈ X, G.Inc v e)
    (inside : ∀ e ∈ Y, ∀ w, G.Inc w e → w ∈ X ∪ S) :
    Y.card ≤ (∑ v ∈ X, (G.star M₀ v).card) + (X.filter fun v => v ∈ T).card + S.card := by
  let U := (X.filter fun v => v ∈ T) ∪ S
  let D := R₀.filter fun e => f₀ e ∈ U
  have cap : D.card ≤ U.card := by
    apply card_le_card_of_injOn f₀
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ h _ k => A₀.inj (mem_filter.mp h).1 (mem_filter.mp k).1
  have sub : Y ⊆ X.biUnion (G.star M₀) ∪ D := by
    intro e he
    have eh := ys he
    rw [← A₀.union] at eh
    rcases mem_union.mp eh with hm | hr
    · obtain ⟨v, hv, iv⟩ := meet e he
      exact mem_union_left _ (mem_biUnion.mpr ⟨v, hv, G.mem_star.mpr ⟨hm, iv⟩⟩)
    · obtain ⟨ht, ht'⟩ := A₀.tail e hr
      refine mem_union_right _ (mem_filter.mpr ⟨hr, ?_⟩)
      rcases mem_union.mp (inside e he _ ht) with hx | hs
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, ht'⟩)
      · exact mem_union_right _ hs
  rw [Nat.add_assoc]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le (cap.trans (card_union_le _ _))))

theorem obstruction (A₀ : Admissible G H T W M₀ R₀ f₀)
    (A : Admissible G H T W M R f) {z : V} (hz : z ∈ X) (miss : ¬Hit G M z)
    (hd : ∀ v ∈ X, 1 + 2 * (if v ∈ T then 1 else 0) ≤ (G.star R₀ v).card)
    (link : ∀ e ∈ R, ∀ v ∈ X, G.Inc v e → f e ∉ X → Linked G M X (f e)) :
    False := by
  let I := R.filter fun e => headOf G f e ∈ X
  let S := I.image f \ X
  let B := M.filter fun d => (∃ u ∈ S, G.Inc u d) ∧ (∃ x ∈ X, G.Inc x d)
  have low : (∑ v ∈ X, (G.star M₀ v).card) + (X.filter fun v => v ∈ T).card < I.card :=
    lower A₀ A hz miss hd
  have count : S.card ≤ B.card := by
    let outside : E → V := fun d => if G.a d ∈ X then G.b d else G.a d
    apply card_le_card_of_surjOn outside
    intro u hu
    obtain ⟨im, out⟩ := mem_sdiff.mp hu
    obtain ⟨e, he, rfl⟩ := mem_image.mp im
    obtain ⟨hr, hx⟩ := mem_filter.mp he
    obtain ⟨d, dm, du, x, xX, dx⟩ := link e hr _ hx (head_spec G f e).1 out
    refine ⟨d, mem_filter.mpr ⟨dm, ⟨_, hu, du⟩, x, xX, dx⟩, ?_⟩
    have ne : f e ≠ x := fun eq => out (eq.symm ▸ xX)
    unfold outside
    split
    · next ha =>
      rcases du with h | h
      · exact (out (h ▸ ha)).elim
      · exact h
    · next ha =>
      rcases ends du dx ne (Or.inl rfl) with h | h
      · exact h
      · exact (ha (h.symm ▸ xX)).elim
  have disj : Disjoint I B := A.disj.symm.mono (filter_subset _ _) (filter_subset _ _)
  have high : (I ∪ B).card ≤
      (∑ v ∈ X, (G.star M₀ v).card) + (X.filter fun v => v ∈ T).card + S.card := by
    apply upper A₀
    · rw [← A.union]
      intro e he
      rcases mem_union.mp he with hi | hb
      · exact mem_union_right _ (mem_filter.mp hi).1
      · exact mem_union_left _ (mem_filter.mp hb).1
    · intro e he
      rcases mem_union.mp he with hi | hb
      · exact ⟨_, (mem_filter.mp hi).2, (head_spec G f e).1⟩
      · exact (mem_filter.mp hb).2.2
    · intro e he w iw
      rcases mem_union.mp he with hi | hb
      · obtain ⟨hr, hx⟩ := mem_filter.mp hi
        have htail := (A.tail e hr).1
        obtain ⟨ih, hne⟩ := head_spec G f e
        rcases ends htail ih hne iw with h | h
        · rw [h]
          by_cases h' : f e ∈ X
          · exact mem_union_left _ h'
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem f hi, h'⟩)
        · exact mem_union_left _ (h.symm ▸ hx)
      · obtain ⟨_, ⟨u, hu, iu⟩, x, hx, ix⟩ := mem_filter.mp hb
        have ne : u ≠ x := fun eq => (mem_sdiff.mp hu).2 (eq.symm ▸ hx)
        rcases ends iu ix ne iw with h | h
        · exact mem_union_right _ (h.symm ▸ hu)
        · exact mem_union_left _ (h.symm ▸ hx)
  rw [card_union_of_disjoint disj] at high
  omega

end
end MultiTotal.Graph.Covering
