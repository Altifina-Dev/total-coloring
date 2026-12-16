import MultiTotalNext.RoundSpanning
import MultiTotalNext.RoundSets
import TotalColoring.OddSampleSet
import TotalColoring.EvenHostHall
import TotalColoring.EvenHostMatching

/-!
# Removing two matchings before the odd-degree doubling

For multiplicity at most two, a degree-d vertex has at least d/2
distinct neighbors. Use the first matching from Lemma 7.3 and a sampled
set with the v66 concentration bound. Hall's theorem on the simple support
supplies a second matching, which is lifted to named edges.
-/

namespace MultiTotal.Factor

open Finset TotalColoring TotalColoring.EvenHost
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) {d N : ℕ}

omit [DecidableEq E] [DecidableEq V] in
theorem distinct_neighbors (hm : G.mu ≤ 2) (x : V) :
    G.deg x ≤ 2 * (G.view univ).degree x := by
  let S := (G.view univ).neighborFinset x
  have sub : G.star univ x ⊆ S.biUnion (G.bundle x) := by
    intro e he
    have inc := (G.mem_star.mp he).2
    rcases inc with a | b
    · have h : (G.view univ).Adj x (G.b e) := ⟨e, mem_univ _, .inl ⟨a,rfl⟩⟩
      exact mem_biUnion.mpr ⟨G.b e, (SimpleGraph.mem_neighborFinset _ _ _).mpr h,
        mem_filter.mpr ⟨mem_univ _, h.ne, .inl a, .inr rfl⟩⟩
    · have h : (G.view univ).Adj x (G.a e) := ⟨e, mem_univ _, .inr ⟨rfl,b⟩⟩
      exact mem_biUnion.mpr ⟨G.a e, (SimpleGraph.mem_neighborFinset _ _ _).mpr h,
        mem_filter.mpr ⟨mem_univ _, h.ne, .inr b, .inl rfl⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  refine (sum_le_sum (g := fun _ => 2) fun y _ => (G.bundle_le x y).trans hm).trans ?_
  simp [S, mul_comm]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem missing_degree {M : Finset E} (thin : G.Matching M) (x : V) :
    (G.view M).degree x = (G.star M x).card := by
  have hi := view_degree G M x
  by_cases emp : G.star M x = ∅
  · rw [emp] at hi ⊢
    exact Nat.eq_zero_of_le_zero hi
  have live := mt (G.view_free M x).mp emp
  obtain ⟨y, adj⟩ := not_forall.mp live
  have pos := card_pos.mpr (show ((G.view M).neighborFinset x).Nonempty from
    ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (not_not.mp adj)⟩)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at pos
  exact le_antisymm hi ((thin x).trans pos)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem partner_sub {J : SimpleGraph V} {X W : Finset V} {f : ↥X ↪ V}
    (rep : Representatives J X W f) : targets f ⊆ W :=
  rep.subset.trans sdiff_subset

theorem second_matching {M : Finset E} (thin : G.Matching M) {X W : Finset V}
    (miss : ∀ x, x ∈ X ↔ G.star M x = ∅)
    (room : ∀ y, 2 * (18 * error d) ≤ Extraction.degreeTo (G.view univ) W y)
    (few : ∀ y, Extraction.degreeTo (G.view univ) X y ≤ 18 * error d)
    (pos : 0 < d) :
    ∃ B Z, G.Matching B ∧ Disjoint M B ∧ Z ⊆ W ∧
      ∀ x, (G.star (M ∪ B) x).card = if x ∈ Z then 2 else 1 := by
  have p : 0 < 18 * error d := by unfold error; positivity
  obtain ⟨f, ok⟩ := partners (G.view univ) p few (fun x _ => room x)
  have rep : Representatives (G.view univ) X W f := ⟨fun i => (ok i).1, fun i => (ok i).2⟩
  have first (x) : (G.view M).degree x = if x ∈ X then 0 else 1 := by
    rw [missing_degree G thin]
    split
    next hx => exact card_eq_zero.mpr ((miss x).mp hx)
    next hx =>
      exact le_antisymm (thin x)
        (Nat.one_le_iff_ne_zero.mpr (mt (fun h => (miss x).mpr (card_eq_zero.mp h)) hx))
  have thin₂ : TotalColoring.Round.Thin rep.second := by
    intro x y z hy hz
    have h : (rep.second.neighborFinset x).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, rep.second_degree]
      split <;> omega
    exact card_le_one.mp h _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy)
      _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hz)
  obtain ⟨B, _, good, eq⟩ := G.lift_view rep.subgraph thin₂
  have dis : Disjoint M B := by
    rw [disjoint_left]
    intro e he hb
    have adj : (G.view B).Adj (G.a e) (G.b e) := ⟨e, hb, .inl ⟨rfl,rfl⟩⟩
    rw [eq] at adj
    have disjoint : Disjoint (G.view M) rep.second := by
      apply rep.disjoint
      intro x
      rw [first]
      by_cases h : x ∈ X <;> simp [h]
    exact SimpleGraph.disjoint_left.mp disjoint _ _
      ⟨e, he, .inl ⟨rfl,rfl⟩⟩ adj
  refine ⟨B, targets f, good, dis, partner_sub rep, fun x => ?_⟩
  have sum : (G.star (M ∪ B) x).card = (G.star M x).card + (G.star B x).card := by
    unfold Graph.star
    rw [filter_union, card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
  rw [sum, ← missing_degree G thin, ← missing_degree G good, eq, first, rep.second_degree]
  by_cases hx : x ∈ X
  · simp [hx, disjoint_left.mp rep.separate hx]
  · by_cases hz : x ∈ targets f <;> simp [hx, hz]

private theorem twice_sep (big : 74 ^ 8 ≤ d) : 74 * error d ≤ scale d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have le : (74 : ℝ) ^ (8 : ℕ) ≤ d := by exact_mod_cast big
  have root := Real.rpow_le_rpow (by positivity) le (show 0 ≤ (1 : ℝ) / 8 by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity)] at root
  norm_num at root
  unfold error scale
  rw [show (7 : ℝ) / 8 = 1 / 8 + 3 / 4 by norm_num, Real.rpow_add hd]
  exact mul_le_mul_of_nonneg_right root (by positivity)

omit [DecidableEq E] in
private theorem nbr_count (Y : Finset V) (x : V) :
    Extraction.degreeTo (G.view univ) Y x = ((Y ∩ (G.view univ).neighborFinset x).card : ℝ) := by
  have eq : Y.filter ((G.view univ).Adj x) = Y ∩ (G.view univ).neighborFinset x := by
    ext y
    rw [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
  rw [Extraction.degreeTo, eq]

/-- The first matching and its repair can be chosen so that the extra
degree loss comes from a set Z meeting each prescribed test sparsely.
Include all distinct-neighbor sets among the tests. -/
theorem remove_matchings (N : ℕ) (np : 0 < N) (b : ℝ) (bp : 0 < b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E) (T : Finset (Finset V)),
      (∀ x, G.deg x = d) → G.mu ≤ 2 →
      (∀ S : Finset V, S.card ≤ N * d → 2 * ((G.inside S).card : ℝ) ≤ (1 - b) * d * S.card) →
      (∀ S ∈ T, (S.card : ℝ) ≤ 2002 * N * d) →
      (∀ x, (T.filter fun S => x ∈ S).card ≤ 2 * d) →
      (∀ x, (G.view univ).neighborFinset x ∈ T) →
      ∃ (M B : Finset E) (Z : Finset V), G.Matching M ∧ G.Matching B ∧ Disjoint M B ∧
        (∀ x, (G.star (M ∪ B) x).card = if x ∈ Z then 2 else 1) ∧
        (∀ S ∈ T, ((Z ∩ S).card : ℝ) ≤ 2003 * N * scale d) ∧
        ∀ S ∈ T, S.card ≤ d → ((Z ∩ S).card : ℝ) ≤ 2 * scale d := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast np
  obtain ⟨L, approx⟩ := sampling_threshold (2002 * N) (by linarith only [one])
  obtain ⟨A, round⟩ := Graph.round_matchings 2 N np
  obtain ⟨K, high⟩ := exists_nat_ge (2 / b + 2)
  refine ⟨max (max L A) (max K (74 ^ 8)), ?_⟩
  intro d hd V E _ _ _ _ G T reg mu gap size load nbr
  obtain ⟨la, kbig⟩ := max_le_iff.mp hd
  obtain ⟨ld, ad⟩ := max_le_iff.mp la
  obtain ⟨kd, big⟩ := max_le_iff.mp kbig
  have dp : 0 < d := by omega
  have dn : d ≤ N * d := Nat.le_mul_of_pos_left d np
  have pos := dp.trans_le dn
  have law := G.uniform_law univ (k := d) reg mu pos bp (high.trans (Nat.cast_le.mpr kd))
    (fun S hs => by rw [inter_univ]; exact gap S hs)
  let tests := T.filter fun S => S.card ≤ d
  have readers (x) : (tests.filter fun S => x ∈ S).card ≤ d ^ 2 := by
    refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ((load x).trans ?_)
    rw [sq]
    exact Nat.mul_le_mul_right d (by omega)
  have small (S) (hs : S ∈ tests) : S.card ≤ 1001 * (N * d) :=
    (mem_filter.mp hs).2.trans (dn.trans (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨M, ok, miss, _⟩ := round d ad _ pos le_rfl G (fun _ : Unit => univ)
    (fun _ e => if e ∈ (univ : Finset E) then (1 - 1 / ((N*d : ℕ) : ℝ)) / d else 0)
    tests (by rw [Fintype.card_unit]; exact dp) mu (fun _ _ ne => False.elim (ne rfl))
    (fun _ => law) readers small
  let X := univ.filter fun x => G.star (M ()) x = ∅
  have hx (x) : x ∈ X ↔ G.star (M ()) x = ∅ := by simp [X]
  have loss (S : Finset V) : (∑ x ∈ S, (MultiTotal.Round.missed G M x : ℝ)) =
      ((X ∩ S).card : ℝ) := by
    rw [MultiTotal.Round.missed_sum, Fintype.sum_unique, TotalColoring.Round.losses]
    have eq : S.filter (TotalColoring.Round.free (G.view (M default))) = X ∩ S := by
      ext x
      simp only [mem_filter, mem_inter, G.view_free, hx]
      exact and_comm
    rw [eq]
  have upper (x) : ((G.view univ).neighborFinset x).card ≤ d := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (view_degree G univ x).trans (reg x).le
  have few (x) : Extraction.degreeTo (G.view univ) X x ≤ 18 * error d := by
    let S := (G.view univ).neighborFinset x
    have est := miss S (mem_filter.mpr ⟨nbr x, upper x⟩)
    rw [loss, Fintype.card_unit, Nat.cast_one, one_mul] at est
    have unit : 1 ≤ error d := by simpa [error, Split.err] using Split.err_mono dp
    have size' : (S.card : ℝ) / ((N * d : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr pos)).mpr (Nat.cast_le.mpr ((upper x).trans dn))
    rw [nbr_count]
    change ((X ∩ S).card : ℝ) ≤ _
    change |((X ∩ S).card : ℝ) - _| ≤ 17 * error d at est
    linarith only [unit, size', (abs_le.mp est).2]
  obtain ⟨W, good⟩ := Sampling.sample_set (approx d ld) dp T size load
  have room (x) : 2 * (18 * error d) ≤ Extraction.degreeTo (G.view univ) W x := by
    have twice := distinct_neighbors G mu x
    rw [reg, ← SimpleGraph.card_neighborFinset_eq_degree] at twice
    have twice' : (d : ℝ) ≤ 2 * ((G.view univ).neighborFinset x).card := by exact_mod_cast twice
    have hi := mul_le_mul_of_nonneg_right twice' (show 0 ≤ rate d by unfold rate; positivity)
    rw [mean_eq dp] at hi
    rw [nbr_count]
    linarith only [hi, (abs_le.mp (good _ (nbr x))).1, twice_sep big]
  obtain ⟨B, Z, valid, dis, sub, degrees⟩ :=
    second_matching G (ok ()).2 hx room few dp
  have mono (S) : ((Z ∩ S).card : ℝ) ≤ (W ∩ S).card :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter sub Subset.rfl))
  refine ⟨M (), B, Z, (ok ()).2, valid, dis, degrees,
    fun S hs => (mono S).trans (sample_cap dp (by omega) one (size S hs) (good S hs)), ?_⟩
  intro S hs small
  have ub := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr small)
    (show 0 ≤ rate d by unfold rate; positivity)
  rw [mean_eq dp] at ub
  have nn : 0 ≤ error d := by unfold error; positivity
  linarith only [ub, nn, twice_sep big, mono S, (abs_le.mp (good S hs)).2]

end
end MultiTotal.Factor
