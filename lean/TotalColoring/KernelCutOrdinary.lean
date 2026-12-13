import TotalColoring.KernelDormant
import TotalColoring.ExtractionCuts
import TotalColoring.Host

/-! Section 7. A virtual edge from the live zone lies in an ordinary
block. The virtual edges leaving the live portion of a set therefore
survive stripping and contribute to the actual edge cut. -/

namespace TotalColoring.Host.Parts

open Finset Extraction
open scoped Classical

theorem cut_embedding_le {A B : Type} [Fintype A] [Fintype B]
    (J : SimpleGraph A) (H : SimpleGraph B) [DecidableRel J.Adj] [DecidableRel H.Adj]
    (e : A ↪ B) {D : Finset A} {U : Finset B} (sub : D.map e ⊆ U)
    (edges : ∀ x ∈ D, ∀ y ∉ D, J.Adj x y → e y ∉ U ∧ H.Adj (e x) (e y)) :
    cut J D ≤ cut H U := by
  refine le_trans (b := cross H (D.map e) Uᶜ) ?_ (cross_mono H sub (Subset.refl _))
  rw [cut, cross, cross, sum_map]
  apply sum_le_sum
  intro x hx
  rw [degreeTo, degreeTo, ← card_map e]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
  obtain ⟨out, edge⟩ := mem_filter.mp hy
  obtain ⟨miss, adj⟩ := edges x hx y (mem_compl.mp out) edge
  exact mem_filter.mpr ⟨mem_compl.mpr miss, adj⟩

private theorem inner_covered {I W : Type} [Fintype I] {A : I → Type}
    (E : ∀ i, A i ↪ W) {D : Finset W} {x : W} (hx : x ∈ inner E D) :
    ∃ i u, E i u = x := by
  obtain ⟨i, _, hit⟩ := mem_biUnion.mp hx
  obtain ⟨u, _, rfl⟩ := mem_map.mp hit
  exact ⟨i, u, rfl⟩

private theorem inner_miss {I W : Type} [Fintype I] {A : I → Type}
    (E : ∀ i, A i ↪ W) {D : Finset W} {x : W} (hx : x ∈ D) (miss : x ∉ inner E D) :
    ∀ i u, E i u ≠ x := away E (mem_sdiff.mpr ⟨hx, miss⟩)

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {L β β' : ℝ} {d : ℕ} (R : P.Rows G L d)

theorem virtual_live {x y : P.Vertex G L d} (live : x ∈ P.liveZone G L d)
    (edge : (P.virtuals G R).Adj x y) : y ∈ P.liveZone G L d := by
  obtain ⟨i, u, v, rfl, rfl, _⟩ := edge
  apply (P.mem_liveZone G L d _).mpr
  intro j paired hit
  obtain ⟨w, _, eq⟩ := mem_map.mp hit
  have same := P.separate G L d _ _ _ _ eq
  subst j
  exact (P.mem_liveZone G L d _).mp live i paired (mem_map.mpr ⟨u, mem_univ _, rfl⟩)

private theorem virtual_exit {U D : Finset (P.Vertex G L d)}
    (part : ∀ x, x ∈ D ↔ x ∈ U ∧ x ∈ P.liveZone G L d) :
    cut (P.virtuals G R) D ≤ cut (P.strip G L d (P.host G R)) U := by
  have sub : D ⊆ U := fun x hx => ((part x).mp hx).1
  refine cut_embedding_le _ _ (.refl _) (by simpa using sub) ?_
  intro x hx y out edge
  have live := ((part x).mp hx).2
  have live' := P.virtual_live G R live edge
  refine ⟨fun inside => out ((part y).mpr ⟨inside, live'⟩), ?_⟩
  exact ⟨Or.inr edge, P.aux_away G x ((P.mem_liveZone G L d x).mp live),
    P.aux_away G y ((P.mem_liveZone G L d y).mp live')⟩

private theorem virtual_cut (realized : P.Realized G R β') (D : Finset (P.Vertex G L d))
    (small : (D.card : ℝ) ≤ L * d) :
    17 / 20 * (d : ℝ) * (inner (P.embed G L d) D).card ≤ cut (P.virtuals G R) D := by
  let T := inner (P.embed G L d) D
  let J := P.virtuals G R
  have lower : 9 / 10 * (d : ℝ) * T.card ≤ ∑ x ∈ D, (J.degree x : ℝ) := by
    calc
      _ = ∑ _x ∈ T, 9 / 10 * (d : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ T, (J.degree x : ℝ) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨i, u, rfl⟩ := inner_covered _ hx
        exact realized.virtual_degree i u
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inner_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have split : (∑ x ∈ D, degreeTo J D x) + cut J D = ∑ x ∈ D, (J.degree x : ℝ) := by
    rw [cut, cross, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => degreeTo_compl J D x
  have sparse : ∑ x ∈ D, degreeTo J D x ≤ 1 / 20 * d * T.card :=
    P.virtual_bound G R realized.padding small
  change 17 / 20 * (d : ℝ) * T.card ≤ cut J D
  linarith only [lower, split, sparse]

variable [DecidableEq (P.Vertex G L d)]

theorem cut_ordinary (realized : P.Realized G R β') (U : Finset (P.Vertex G L d))
    (small : (U.card : ℝ) ≤ L * d)
    (few : cut (P.strip G L d (P.host G R)) U ≤ 6 * β * (d : ℝ) ^ 2) :
    (((U ∩ P.liveZone G L d).filter fun x =>
      ¬ ∃ y : V, P.exterior y ∧ x = .inl y).card : ℝ) ≤ 8 * β * d := by
  let D := U ∩ P.liveZone G L d
  let T := inner (P.embed G L d) D
  have size : (D.card : ℝ) ≤ L * d :=
    (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans small
  have sub : (D.filter fun x => ¬ ∃ y : V, P.exterior y ∧ x = .inl y) ⊆ T := by
    intro x hx
    obtain ⟨inside, no⟩ := mem_filter.mp hx
    by_contra miss
    obtain ⟨y, eq, hy⟩ := P.outside G (inner_miss (P.embed G L d) inside miss)
    exact no ⟨y, hy, eq⟩
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  rcases Nat.eq_zero_or_pos d with zero | pos
  · have le := (Nat.cast_le (α := ℝ)).mpr (card_le_card (inner_subset (P.embed G L d) D))
    exact (le.trans size).trans_eq (by simp [zero])
  have dp : (0 : ℝ) < d := by exact_mod_cast pos
  have exit := P.virtual_exit G R (D := D) (U := U) (fun _ => mem_inter)
  have cap : 17 / 20 * (d : ℝ) * T.card ≤ 6 * β * (d : ℝ) ^ 2 :=
    (P.virtual_cut G R realized D size).trans (exit.trans few)
  apply le_of_mul_le_mul_right _ dp
  linarith only [cap, mul_nonneg dp.le (Nat.cast_nonneg (α := ℝ) T.card)]

end TotalColoring.Host.Parts
