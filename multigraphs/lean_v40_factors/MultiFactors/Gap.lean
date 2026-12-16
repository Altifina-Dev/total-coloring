import MultiFactors.Relative

/-!
The degree gap following estimates (i)–(iii) in Proposition 14.3.
The induced count on the ordinary vertices includes artificial
edges. At a high vertex every edge counted by the representative
test leaves the regular set, so at most 0.26k incidences can be
internal. Charging twice this amount covers every remaining edge.
-/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split
open scoped Classical

variable {V E J : Type} [Fintype E] [DecidableEq E] {G : Graph V E} {p : ℕ}
    (P : Plan G J p) {A F : Finset E} {D k n : ℕ} {g ε : ℝ}

theorem gap_low
    (induced : ∀ S ⊆ P.X, S.card ≤ n →
      |mass F (inSet G S)/k - mass A (inSet G S)/D| ≤ ε * S.card)
    (original : ∀ S ⊆ P.X, S.card ≤ n →
      2 * ((G.inside S ∩ A).card:ℝ) ≤ (1-2*g)*D*S.card)
    (room : 2*ε ≤ g) (kp : 0 < k) (dp : 0 < D) :
    ∀ S ⊆ P.X, S.card ≤ n →
      2 * ((G.inside S ∩ F).card:ℝ) ≤ (1-g)*k*S.card := by
  intro S sub size
  have move := (abs_le.mp (induced S sub size)).2
  rw [mass_card,mass_card] at move
  have old : 2 * (((G.inside S ∩ A).card:ℝ)/D) ≤ (1-2*g)*S.card := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [original S sub size]
  have new : 2 * (((G.inside S ∩ F).card:ℝ)/k) ≤ (1-g)*S.card := by
    linarith only [old,move,mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) S.card)]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at new
  linarith only [new]

omit [DecidableEq E] in
private theorem inside_iff {S : Finset V} {e : E} :
    e ∈ G.inside S ↔ G.a e ∈ S ∧ G.b e ∈ S := by
  simp [Graph.inside]

variable [DecidableEq V]

theorem reps_inside (F : Finset E) (S : Finset V) (sub : S ⊆ P.X ∪ P.W) (x : V) :
    (G.star (G.inside S ∩ F) x).card + P.count F (.reps x) ≤ (G.star F x).card := by
  let B := F.filter (cellMatch G P.X P.W P.cell P.side P.realEdge (.reps x))
  have from_reps : B ⊆ G.star F x := by
    intro e he
    obtain ⟨mem,_,hit⟩ := mem_filter.mp he
    refine G.mem_star.mpr ⟨mem,?_⟩
    rcases hit with h | h
    · exact .inl h.1
    · exact .inr h.1
  have dis : Disjoint (G.star (G.inside S ∩ F) x) B := by
    refine disjoint_left.mpr ?_
    intro e inside tested
    obtain ⟨a,b⟩ := inside_iff.mp (mem_inter.mp (G.mem_star.mp inside).1).1
    obtain ⟨_,_,hit⟩ := mem_filter.mp tested
    rcases hit with h | h
    · exact (mem_union.mp (sub b)).elim h.2.2.1 h.2.2.2
    · exact (mem_union.mp (sub a)).elim h.2.2.1 h.2.2.2
  change _ + B.card ≤ _
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (filter_subset_filter _ inter_subset_right) from_reps)

private theorem charge (G : Graph V E) (F : Finset E) (S T : Finset V) :
    ((G.inside S ∩ F).card:ℝ) ≤ ((G.inside (S \ T) ∩ F).card:ℝ) +
      ∑ x ∈ T, ((G.star (G.inside S ∩ F) x).card:ℝ) := by
  have sub : G.inside S ∩ F ⊆ (G.inside (S \ T) ∩ F) ∪
      T.biUnion (G.star (G.inside S ∩ F)) := by
    intro e he
    by_cases a : G.a e ∈ T
    · exact mem_union_right _ (mem_biUnion.mpr ⟨G.a e,a,G.mem_star.mpr ⟨he,.inl rfl⟩⟩)
    by_cases b : G.b e ∈ T
    · exact mem_union_right _ (mem_biUnion.mpr ⟨G.b e,b,G.mem_star.mpr ⟨he,.inr rfl⟩⟩)
    obtain ⟨inside,mem⟩ := mem_inter.mp he
    obtain ⟨ha,hb⟩ := inside_iff.mp inside
    exact mem_union_left _ (mem_inter.mpr ⟨inside_iff.mpr
      ⟨mem_sdiff.mpr ⟨ha,a⟩,mem_sdiff.mpr ⟨hb,b⟩⟩,mem⟩)
  have bound := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_biUnion_le))
  exact_mod_cast bound

theorem gap
    (low : ∀ S ⊆ P.X, S.card ≤ n →
      2 * ((G.inside S ∩ F).card:ℝ) ≤ (1-g)*k*S.card)
    (regular : ∀ x ∈ P.W, (G.star F x).card = k)
    (reps : ∀ x ∈ P.W, 0.74*(k:ℝ) ≤ P.count F (.reps x))
    (small : g ≤ 0.48) :
    ∀ S ⊆ P.X ∪ P.W, S.card ≤ n →
      2 * ((G.inside S ∩ F).card:ℝ) ≤ (1-g)*k*S.card := by
  intro S sub size
  let T := S ∩ P.W
  have rest : S \ T ⊆ P.X := by
    intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (sub mem)).resolve_right fun w => out (mem_inter.mpr ⟨mem,w⟩)
  have first := low (S \ T) rest ((card_le_card sdiff_subset).trans size)
  have each (x : V) (hx : x ∈ T) :
      ((G.star (G.inside S ∩ F) x).card:ℝ) ≤ 0.26*k := by
    have high := (mem_inter.mp hx).2
    have cap := P.reps_inside F S sub x
    rw [regular x high] at cap
    have cast : ((G.star (G.inside S ∩ F) x).card:ℝ) + P.count F (.reps x) ≤ k :=
      by exact_mod_cast cap
    linarith only [cast,reps x high]
  have sum : (∑ x ∈ T, ((G.star (G.inside S ∩ F) x).card:ℝ)) ≤ T.card * (0.26*k) := by
    refine (sum_le_sum each).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  have parts : (S.card:ℝ) = ((S \ T).card:ℝ) + T.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card (show T ⊆ S from inter_subset_left)).symm
  rw [parts]
  linarith only [first,sum,charge G F S T,
    mul_le_mul_of_nonneg_right small (show 0 ≤ (k:ℝ)*T.card by positivity)]

end MultiTotal.Division.Plan
