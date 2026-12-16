import MultiTotal.Uniform
import MultiTotalNext.Round

/-! Pass from Lemma 7.2 on a regular spanning subgraph to the law
used in Lemma 7.3. All unused edge names have marginal zero. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E) (F : Finset E)

def spanning : Graph V ↥F where
  a e := G.a e.val
  b e := G.b e.val
  ne e := G.ne e.val

variable [DecidableEq E]

theorem spanning_star (M : Finset ↥F) (x : V) :
    G.star (M.image Subtype.val) x = ((G.spanning F).star M x).image Subtype.val := by
  rw [star, filter_image]
  rfl

theorem spanning_deg (x : V) : (G.spanning F).deg x = (G.star F x).card := by
  have eq : (univ : Finset ↥F).image Subtype.val = F := by ext e; simp
  have h := congrArg Finset.card (G.spanning_star F univ x)
  rw [eq, card_image_of_injective _ Subtype.val_injective] at h
  exact h.symm

variable [Fintype E]

theorem spanning_inside (S : Finset V) :
    ((G.spanning F).inside S).card = (G.inside S ∩ F).card := by
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, e.property⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨h, hf⟩ := mem_inter.mp he
    exact ⟨⟨e, hf⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩, rfl⟩

omit [DecidableEq E] in
theorem spanning_mu [Fintype V] : (G.spanning F).mu ≤ G.mu := by
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y _
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    (G.bundle_le x y)
  exact fun _ he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩

theorem lift_law {a b : ℝ} (law : Round.Law (G.spanning F) univ (fun _ => a) b) :
    Round.Law G F (fun e => if e ∈ F then a else 0) b := by
  obtain ⟨w, ⟨nn, mass, edge⟩, good, miss⟩ := law.dist
  let f (M : Finset ↥F) := M.image Subtype.val
  have sub (M) : f M ⊆ F := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact i.property
  let p (M : Finset E) := ∑ i with f i = M, w i
  have agg (P : Finset E → Prop) [DecidablePred P] :
      (∑ M, if P M then p M else 0) = ∑ i, if P (f i) then w i else 0 := by
    have term (M : Finset E) : p M = ∑ i, if f i = M then w i else 0 := sum_filter _ _
    simp_rw [term]
    rw [← sum_filter, sum_comm]
    simp
  refine ⟨p, ⟨fun M => sum_nonneg fun i _ => nn i, (sum_fiberwise univ f w).trans mass, ?_⟩,
    ?_, ?_⟩
  · intro e
    rw [agg (fun M => e ∈ M)]
    by_cases h : e ∈ F
    · have eq (M) : e ∈ f M ↔ (⟨e,h⟩ : ↥F) ∈ M := by
        constructor
        · intro he
          obtain ⟨i, hi, same⟩ := mem_image.mp he
          exact (show i = ⟨e,h⟩ from Subtype.ext same) ▸ hi
        · exact fun he => mem_image.mpr ⟨_, he, rfl⟩
      simp only [eq, edge, h, ite_true]
    · have no (M) : e ∉ f M := fun he => h (sub M he)
      simp [no, h]
  · intro M hM
    obtain ⟨i, hi, pos⟩ := (sum_pos_iff_of_nonneg (s := univ.filter fun i => f i = M)
      (fun i _ => nn i)).mp hM
    rw [← (mem_filter.mp hi).2]
    refine ⟨sub i, fun x => ?_⟩
    rw [show f i = i.image Subtype.val by rfl, G.spanning_star,
      card_image_of_injective _ Subtype.val_injective]
    exact (good i pos).2 x
  · intro x
    rw [agg (fun M => G.star M x = ∅)]
    simpa only [f, G.spanning_star, image_eq_empty] using miss x

variable [Fintype V] {k n₀ : ℕ} {b : ℝ}

/-- The regular gap condition supplies a law on the actual edge names. -/
theorem uniform_law (reg : ∀ v, (G.star F v).card = k) (hm : G.mu ≤ 2)
    (np : 0 < n₀) (hb : 0 < b) (hk : 2 / b + 2 ≤ (k : ℝ))
    (gap : ∀ U : Finset V, U.card ≤ n₀ →
      2 * ((G.inside U ∩ F).card : ℝ) ≤ (1 - b) * k * U.card) :
    Round.Law G F (fun e => if e ∈ F then (1 - 1 / (n₀ : ℝ)) / k else 0) (1 / (n₀ : ℝ)) := by
  obtain ⟨p, hp, ok, miss⟩ := (G.spanning F).uniform_marginals
    (fun x => (G.spanning_deg F x).trans (reg x)) ((G.spanning_mu F).trans hm) np hb hk
    (fun U h => by rw [G.spanning_inside]; exact gap U h)
  exact G.lift_law F ⟨p, hp, fun M hM => ⟨subset_univ _, ok M hM⟩, miss⟩

end
end MultiTotal.Graph
