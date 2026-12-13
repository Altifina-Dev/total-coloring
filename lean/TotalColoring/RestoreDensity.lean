import TotalColoring.RoundRemainder

/-! Separate a test set by copies. In each copy the original
density bound applies to the vertices of the test lying there.
All further internal incidences are charged to the bound per vertex. -/

namespace TotalColoring.Restore

open Finset SimpleGraph Extraction

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]

private def sectionAt (T : Finset (C × V)) (i : C) :=
  univ.filter fun x => (i, x) ∈ T

private theorem sum_sections (T : Finset (C × V)) (f : C × V → ℝ) :
    (∑ z ∈ T, f z) = ∑ i, ∑ x ∈ sectionAt T i, f (i, x) := by
  calc
    _ = ∑ z : C × V, if z ∈ T then f z else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [sectionAt, sum_filter]

theorem density (G : SimpleGraph V) (H : SimpleGraph (C × V))
    [DecidableRel G.Adj] [DecidableRel H.Adj] {N : ℕ} {k b : ℝ}
    (gap : ∀ S : Finset V, S.card ≤ N → 2 * Split.edges G S ≤ k * S.card)
    (added : ∀ i x,
      (((H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2)).card : ℝ) ≤ b)
    (T : Finset (C × V)) (small : T.card ≤ N) :
    2 * Split.edges H T ≤ (k + b) * T.card := by
  have cap (i : C) : (sectionAt T i).card ≤ N := by
    refine le_trans ?_ small
    apply card_le_card_of_injOn (fun x => (i, x))
    · exact fun _ hx => (mem_filter.mp hx).2
    · exact fun _ _ _ _ eq => congrArg Prod.snd eq
  have row (i : C) (x : V) :
      degreeTo H T (i, x) ≤ degreeTo G (sectionAt T i) x + b := by
    let extra := (H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2)
    let localRow := (sectionAt T i).filter (G.Adj x)
    have sub : T.filter (H.Adj (i, x)) ⊆ localRow.image (Prod.mk i) ∪ extra := by
      rintro ⟨j, y⟩ h
      obtain ⟨inside, adj⟩ := mem_filter.mp h
      by_cases good : i = j ∧ G.Adj x y
      · obtain ⟨rfl, edge⟩ := good
        exact mem_union.mpr (.inl (mem_image.mpr
          ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, inside⟩, edge⟩, rfl⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr
          ⟨(H.mem_neighborFinset _ _).mpr adj, good⟩))
    have count : (T.filter (H.Adj (i, x))).card ≤ localRow.card + extra.card :=
      (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
    refine le_trans ?_ (add_le_add_right (added i x) (degreeTo G (sectionAt T i) x))
    unfold degreeTo
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr count
  have target : (k + b) * T.card = ∑ _z ∈ T, (k + b) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [Split.edges, ← sum_degreeTo_self, target, sum_sections T (degreeTo H T),
    sum_sections T (fun _ => k + b)]
  apply sum_le_sum
  intro i _
  refine (sum_le_sum (fun x _ => row i x)).trans ?_
  rw [sum_add_distrib, sum_degreeTo_self, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have bound := gap _ (cap i)
  unfold Split.edges at bound
  linarith only [bound]

end TotalColoring.Restore
