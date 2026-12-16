import MultiRounding.Theorem

/-!
Project the rounded matchings onto the original names of their
factors. This preserves usage on tests of original names. Every
auxiliary pair has two representative endpoints, so the projection
also preserves the entire star at each regular vertex.
-/

namespace MultiTotal.Division

open Finset Distribution Rounding TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (P : C → Layer G I) (q : ∀ c, (P c).Law)
  (M : C → Finset (Pooled G P q))

def retained (c : C) := univ.filter fun e : E => Sum.inl e ∈ M c

@[simp] theorem mem_retained (c : C) (e : E) :
    e ∈ retained G P q M c ↔ Sum.inl e ∈ M c := by
  simp [retained]

theorem retained_matching (c : C) (hm : (pool G P q).Matching (M c)) :
    G.Matching (retained G P q M c) := by
  intro x
  have sub : (G.star (retained G P q M c) x).map Function.Embedding.inl ⊆
      (pool G P q).star (M c) x := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_map.mp hf
    obtain ⟨mem,inc⟩ := G.mem_star.mp he
    exact (pool G P q).mem_star.mpr ⟨(mem_retained G P q M c e).mp mem,inc⟩
  simpa only [card_map] using (card_le_card sub).trans (hm x)

theorem retained_good [Fintype (Pooled G P q)]
    (good : ∀ c, M c ⊆ available G P q c ∧ (pool G P q).Matching (M c)) (c : C) :
    retained G P q M c ⊆ (P c).F ∧ G.Matching (retained G P q M c) := by
  refine ⟨?_,retained_matching G P q M c (good c).2⟩
  intro e he
  exact (available_inl G P q c e).mp ((good c).1 ((mem_retained G P q M c e).mp he))

theorem retained_disjoint (dis : Pairwise fun i j => Disjoint (M i) (M j)) :
    Pairwise fun i j => Disjoint (retained G P q M i) (retained G P q M j) := by
  intro i j ne
  exact disjoint_left.mpr fun e hi hj => disjoint_left.mp (dis ne)
    ((mem_retained G P q M i e).mp hi) ((mem_retained G P q M j e).mp hj)

theorem retained_inter [DecidableEq (Pooled G P q)] (R : Finset E) (c : C) :
    M c ∩ R.map Function.Embedding.inl =
      (retained G P q M c ∩ R).map Function.Embedding.inl := by
  ext e
  cases e <;> simp

theorem retained_usage [Fintype C] [DecidableEq (Pooled G P q)] (R : Finset E) :
    usage M (R.map Function.Embedding.inl) = usage (retained G P q M) R := by
  simp only [usage,retained_inter G P q M,card_map]

theorem retained_star (base : ∀ c, (P c).Base) (x : V)
    (reg : ∀ c, x ∈ (P c).M) (c : C) :
    (pool G P q).star (M c) x = (G.star (retained G P q M c) x).map Function.Embedding.inl := by
  ext e
  cases e with
  | inl e => simp [Graph.Inc,pool]
  | inr r =>
    obtain ⟨d,a⟩ := r
    obtain ⟨i,left,right,_⟩ := pool_auxiliary G P q d a
    have away := ((base d).groups.regular x).mp (reg d) i
    have out : ¬ (pool G P q).Inc x (.inr ⟨d,a⟩) := by
      change ¬ (a.val.1 = x ∨ a.val.2 = x)
      exact fun h => away (h.elim (fun eq => eq ▸ left) (fun eq => eq ▸ right))
    simp [out]

theorem retained_losses (base : ∀ c, (P c).Base) (S : Finset V)
    (reg : ∀ c, S ⊆ (P c).M) (c : C) :
    losses ((pool G P q).view (M c)) S = losses (G.view (retained G P q M c)) S := by
  unfold losses
  refine congrArg (fun T : Finset V => (T.card:ℝ)) (filter_congr ?_)
  intro x hx
  rw [Graph.view_free,Graph.view_free,retained_star G P q M base x (fun d => reg d hx) c]
  simp

end
end MultiTotal.Division
