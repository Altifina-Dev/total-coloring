import MultiTotal.Counts
import MultiTotalNext.RoundHalve

/-!
# Projections of named matchings

Each matching has a simple support. Its missed vertices and every
internal count are unchanged by projection. Conversely every thin
subgraph of the support of F can be lifted to a matching in F.
-/

namespace MultiTotal.Graph

open Finset TotalColoring TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E C : Type} (G : Graph V E) {M F : Finset E}

def Joins (e : E) (x y : V) : Prop :=
  (G.a e = x ∧ G.b e = y) ∨ (G.a e = y ∧ G.b e = x)

def view (F : Finset E) : SimpleGraph V where
  Adj x y := ∃ e ∈ F, G.Joins e x y
  symm.symm _ _ h := by
    obtain ⟨e, he, hj⟩ := h
    exact ⟨e, he, Or.symm hj⟩
  loopless.irrefl x h := by
    obtain ⟨e, _, hj⟩ := h
    exact G.ne e (by unfold Joins at hj; grind)

theorem view_mono (sub : M ⊆ F) : G.view M ≤ G.view F := by
  rintro x y ⟨e, he, hj⟩
  exact ⟨e, sub he, hj⟩

theorem view_free (M : Finset E) (x : V) :
    free (G.view M) x ↔ G.star M x = ∅ := by
  constructor
  · intro h
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro e he
    obtain ⟨he, a | b⟩ := G.mem_star.mp he
    · exact h (G.b e) ⟨e, he, Or.inl ⟨a, rfl⟩⟩
    · exact h (G.a e) ⟨e, he, Or.inr ⟨rfl, b⟩⟩
  · rintro emp y ⟨e, he, hj⟩
    have mem : e ∈ G.star M x := G.mem_star.mpr ⟨he, by unfold Joins at hj; unfold Inc; grind⟩
    exact notMem_empty e (emp ▸ mem)

theorem view_thin (hm : G.Matching M) : Thin (G.view M) := by
  rintro x y z ⟨e, he, h⟩ ⟨f, hf, g⟩
  unfold Joins at h g
  have eq := card_le_one.mp (hm x) e (G.mem_star.mpr ⟨he, by unfold Inc; grind⟩)
    f (G.mem_star.mpr ⟨hf, by unfold Inc; grind⟩)
  grind

theorem lift_view {J : SimpleGraph V} (sub : J ≤ G.view F) (thin : Thin J) :
    ∃ M ⊆ F, G.Matching M ∧ G.view M = J := by
  let B := F.powerset.filter fun M => G.Matching M ∧ G.view M ≤ J
  have base : ∅ ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_, ?_⟩
    · intro v
      simp [star]
    · rintro _ _ ⟨e, he, _⟩
      exact (notMem_empty e he).elim
  obtain ⟨M, hM, best⟩ := B.exists_max_image Finset.card ⟨_, base⟩
  obtain ⟨hs, hm, le⟩ := mem_filter.mp hM
  have subM := mem_powerset.mp hs
  refine ⟨M, subM, hm, le_antisymm le ?_⟩
  intro x y hxy
  by_contra miss
  obtain ⟨e, he, hj⟩ := sub hxy
  have fresh : e ∉ M := fun hem => miss ⟨e, hem, hj⟩
  have allow : J.Adj (G.a e) (G.b e) := by
    rcases hj with ⟨a,b⟩ | ⟨a,b⟩
    · exact a.symm ▸ b.symm ▸ hxy
    · exact a.symm ▸ b.symm ▸ hxy.symm
  have freeX := (G.view_free M x).mp (fun z hz => miss ((thin x z y (le hz) hxy) ▸ hz))
  have freeY := (G.view_free M y).mp (fun z hz => miss ((thin y z x (le hz) hxy.symm) ▸ hz).symm)
  have larger : insert e M ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he subM), ?_, ?_⟩
    · intro v
      by_cases inc : G.Inc v e
      · have emp : G.star M v = ∅ := by
          unfold Inc at inc
          unfold Joins at hj
          grind
        rw [star, filter_insert, ite_eq_left inc, ← star, emp]
        simp
      · rw [star, filter_insert, ite_eq_right inc]
        exact hm v
    · rintro v w ⟨t, ht, h⟩
      rcases mem_insert.mp ht with rfl | old
      · rcases h with ⟨a,b⟩ | ⟨a,b⟩
        · exact a ▸ b ▸ allow
        · exact b ▸ a ▸ allow.symm
      · exact le ⟨t, old, h⟩
  have bad := best _ larger
  rw [card_insert_of_notMem fresh] at bad
  omega

variable [Fintype E]

theorem view_edges (hm : G.Matching M) (S : Finset V) :
    Split.edges (G.view M) S = ((G.inside S ∩ M).card : ℝ) := by
  let L := G.inside S ∩ M
  have row (x : V) (hx : x ∈ S) :
      Extraction.degreeTo (G.view M) S x = ((G.star L x).card : ℝ) := by
    unfold Extraction.degreeTo
    apply congrArg Nat.cast
    symm
    apply card_bij (fun e _ => if G.a e = x then G.b e else G.a e)
    · intro e he
      obtain ⟨hl, hi⟩ := G.mem_star.mp he
      obtain ⟨hs, he⟩ := mem_inter.mp hl
      obtain ⟨_, ha, hb⟩ := mem_filter.mp hs
      split
      next a => exact mem_filter.mpr ⟨hb, e, he, Or.inl ⟨a, rfl⟩⟩
      next a => exact mem_filter.mpr ⟨ha, e, he, Or.inr ⟨rfl, hi.resolve_left a⟩⟩
    · intro e he f hf _
      have sub : G.star L x ⊆ G.star M x :=
        filter_subset_filter _ inter_subset_right
      exact card_le_one.mp (hm x) _ (sub he) _ (sub hf)
    · intro y hy
      obtain ⟨hy, e, he, hj⟩ := mem_filter.mp hy
      refine ⟨e, G.mem_star.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩, ?_⟩, ?_⟩
      · unfold Joins at hj
        grind
      · unfold Joins at hj
        unfold Inc
        grind
      · unfold Joins at hj
        grind
  have twice : (∑ x ∈ S, (G.star L x).card) = 2 * L.card := by
    rw [G.sum_inc]
    calc
      _ = ∑ _e ∈ L, 2 := by
        refine sum_congr rfl fun e he => ?_
        obtain ⟨_, a, b⟩ := mem_filter.mp (mem_inter.mp he).1
        simp [a, b]
      _ = _ := by simp [mul_comm]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [Split.edges, ← Extraction.sum_degreeTo_self, sum_congr rfl row, ← Nat.cast_sum, twice]
  simp [L]

variable [Fintype V] [Fintype C]

theorem view_overlap {F : C → Finset E}
    (disj : Pairwise fun i j => Disjoint (F i) (F j)) (mu : G.mu ≤ 2) :
    MultiTotal.Round.Overlap (fun c => G.view (F c)) := by
  intro x y
  let C' := univ.filter fun c => (G.view (F c)).Adj x y
  have hit (c) (hc : c ∈ C') : ∃ e ∈ F c, e ∈ G.bundle x y := by
    have adj := (mem_filter.mp hc).2
    obtain ⟨e, he, hj⟩ := adj
    refine ⟨e, he, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have ne := G.ne e
    unfold Joins at hj
    unfold Inc
    grind
  choose e he hb using hit
  have size : C'.attach.card = C'.card := card_attach
  change C'.card ≤ 2
  rw [← size]
  refine le_trans (card_le_card_of_injOn (fun c : C' => e c.1 c.2)
    (fun c _ => hb c.1 c.2) ?_) ((G.bundle_le x y).trans mu)
  rintro ⟨i,hi⟩ _ ⟨j,hj⟩ _ eq
  change e i hi = e j hj at eq
  apply Subtype.ext
  change i = j
  by_contra ne
  exact disjoint_left.mp (disj ne) (he i hi) (eq.symm ▸ he j hj)

end
end MultiTotal.Graph
