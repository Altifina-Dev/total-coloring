import MultiDivision.Incidences
import MultiDivision.Ordinary
import MultiTotal.Counts

/-! On a whole ordinary replacement the added names are internal.
Every such name gives two incidences of its color. This also applies
to a singleton replacement, where there are no internal names. -/

namespace MultiTotal.Graph.Painting

open Finset
open scoped Classical
noncomputable section

variable {V E L C : Type} [Fintype E] {G : Graph V E} (A : G.Painting L)
    [DecidableEq L]

theorem coverage_boundary (S : Finset V) (i : L) :
    A.coverage S i = ((G.boundary S).filter fun f => A.color f = i).card +
      2 * ((G.inside S).filter fun f => A.color f = i).card := by
  let R := univ.filter fun f => A.color f = i
  have cut : (G.boundary S).filter (fun f => A.color f = i) =
      R.filter fun f => ¬ (G.a f ∈ S ↔ G.b f ∈ S) := by
    ext f
    simp [boundary,R,and_comm]
  have inner : (G.inside S).filter (fun f => A.color f = i) =
      R.filter fun f => G.a f ∈ S ∧ G.b f ∈ S := by
    ext f
    simp [inside,R,and_comm]
  rw [← A.color_incidences,MultiTotal.Group.incidences,G.sum_inc,cut,inner,
    card_filter,card_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases a : G.a f ∈ S <;> by_cases b : G.b f ∈ S <;> simp [a,b]

variable [Fintype L] [Fintype C] (m : ℕ) (h : C → ℕ) (e : L ↪ C)

theorem ordinary_single (w : V)
    (names : ∀ i, h (e i) = ((G.boundary {w}).filter fun f => A.color f = i).card)
    (quota : Fintype.card C - 2*m ≤ G.deg w) (small : 2*G.deg w ≤ Fintype.card L) :
    (Ordinary.columns m h).card ≤ 2*m := by
  have inner : G.inside {w} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun f hf => ?_
    obtain ⟨_,a,b⟩ := mem_filter.mp hf
    exact G.ne f ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  have hits (i) : h (e i) = A.coverage {w} i := by
    simp [names,A.coverage_boundary,inner]
  refine Ordinary.single m h e ?_ ?_ quota small
  · intro i
    rw [hits,coverage]
    exact (card_filter_le _ _).trans (card_singleton _).le
  · simp_rw [hits]
    rw [A.coverage_total,sum_singleton]

theorem ordinary_replaced [DecidableEq V] (X : Finset V) (w : V) (off : w ∉ X)
    {b τ : ℕ} {θ : ℝ} (slack : MultiTotal.Group.Slack (Fintype.card L) b θ (G.deg w) τ)
    (small : (∑ x ∈ X, (Fintype.card L - G.deg x)) ≤ τ)
    (names : ∀ i, h (e i) = ((G.boundary (insert w X)).filter fun f => A.color f = i).card)
    (cap : ∀ i, h (e i) ≤ m)
    (quota : ((Fintype.card C - 2*m : ℕ) : ℝ) ≤ θ*Fintype.card L/2) :
    (Ordinary.columns m h).card ≤ 2*m ∧
      θ*Fintype.card L/2 ≤ ((Ordinary.columns m h).card : ℝ) := by
  let a := fun i => (X.filter fun x => ¬ A.hit i x).card
  let z := fun i => (({w} : Finset V).filter fun x => ¬ A.hit i x).card
  refine Ordinary.replaced m h e a z (k := X.card) slack ?_ ?_ ?_ cap ?_ quota
  · exact fun _ => (card_filter_le _ _).trans (card_singleton _).le
  · unfold z
    rw [A.coverage_misses,sum_singleton]
    have := slack.half
    omega
  · unfold a
    rwa [A.coverage_misses]
  intro i
  let S := insert w X
  have missed : (S.filter fun x => ¬ A.hit i x).card = z i + a i := by
    have sep : Disjoint {w} X := disjoint_singleton_left.mpr off
    unfold S
    rw [← singleton_union,filter_union,card_union_of_disjoint
      (sep.mono (filter_subset _ _) (filter_subset _ _))]
  have count : A.coverage S i + (S.filter fun x => ¬ A.hit i x).card = X.card + 1 :=
    (card_filter_add_card_filter_not (s := S) (A.hit i)).trans (card_insert_of_notMem off)
  rw [A.coverage_boundary,missed] at count
  rw [names]
  exact ⟨((G.inside S).filter fun f => A.color f = i).card,by unfold S at *; omega⟩

end
end MultiTotal.Graph.Painting
