import MultiRounding.Pool

/-! Mapping a matching and its probability to fresh edge names
preserves the original marginals and the vertex miss probabilities. -/

namespace MultiTotal.Rounding

open Finset Distribution TotalColoring.Edmonds
open scoped Classical
noncomputable section

section Transport

variable {V E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

private theorem rename_law (G : Graph V E) (H : Graph V F) (j : E ↪ F)
    (inc : ∀ x e, H.Inc x (j e) ↔ G.Inc x e)
    (A : Finset F) (u : E → ℝ) (p : Finset E → ℝ) (m : V → ℝ)
    (marg : Marginals u p) (supp : ∀ M, 0 < p M → G.Matching M)
    (ok : ∀ e, 0 < u e → j e ∈ A)
    (miss : ∀ x, (∑ M, if G.star M x = ∅ then p M else 0) = m x) :
    ∃ w : F → ℝ, (∀ e, w (j e) = u e) ∧ Law H A w m := by
  let t (T : Finset F) := ∑ M, if M.map j = T then p M else 0
  let w (a : F) := ∑ T, if a ∈ T then t T else 0
  have transfer (f : Finset F → ℝ) :
      (∑ T, f T * t T) = ∑ M, f (M.map j) * p M := by
    simp only [t,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun M _ => ?_
    simp [mul_ite]
  have stars (M : Finset E) (x : V) :
      H.star (M.map j) x = (G.star M x).map j := by
    unfold Graph.star
    rw [filter_map]
    congr 1
    ext e
    simp only [mem_filter,Function.comp_apply,inc]
  have hit {M : Finset E} (hm : 0 < p M) {e : E} (he : e ∈ M) : 0 < u e := by
    rw [← marg.2.2 e]
    have bound := single_le_sum (f := fun N : Finset E => if e ∈ N then p N else 0)
      (fun N _ => by split <;> [exact marg.1 N; exact le_rfl]) (mem_univ M)
    exact hm.trans_le (by simpa only [ite_eq_left he] using bound)
  refine ⟨w, ?_, ⟨t, ⟨?_, ?_, fun _ => rfl⟩, ?_, ?_⟩⟩
  · intro e
    have eq := transfer (fun T => if j e ∈ T then 1 else 0)
    simpa only [ite_mul,one_mul,zero_mul,mem_map',marg.2.2,w] using eq
  · intro T
    exact sum_nonneg fun M _ => by split <;> [exact marg.1 M; exact le_rfl]
  · simpa only [one_mul,marg.2.1] using transfer (fun _ => 1)
  · intro T pos
    have pre : ∃ M, 0 < p M ∧ M.map j = T := by
      by_contra no
      apply pos.ne'
      refine sum_eq_zero fun M _ => ?_
      split
      · next eq =>
          exact le_antisymm (le_of_not_gt (fun hm => no ⟨M,hm,eq⟩)) (marg.1 M)
      · rfl
    obtain ⟨M,hm,rfl⟩ := pre
    constructor
    · intro a ha
      obtain ⟨e,he,rfl⟩ := mem_map.mp ha
      exact ok e (hit hm he)
    · intro x
      rw [stars,card_map]
      exact supp M hm x
  · intro x
    have eq := transfer (fun T => if H.star T x = ∅ then 1 else 0)
    simpa only [ite_mul,one_mul,zero_mul,stars,map_eq_empty,miss] using eq

end Transport

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (P : C → Layer G I) (q : ∀ c, (P c).Law)
  [Fintype (Pooled G P q)] [DecidableEq (Pooled G P q)]

theorem pool_law :
    ∃ w : C → Pooled G P q → ℝ, (∀ c e, w c (.inl e) = (P c).weight e) ∧
      ∀ c, Law (pool G P q) (available G P q c) (w c) (q c).m := by
  have ok (c) (e : E ⊕ AugEdge (q c).a)
      (pos : 0 < augWeight (P c).weight (q c).a e) :
      addFactor G P q c e ∈ available G P q c := by
    cases e with
    | inl e =>
      apply (available_inl G P q c e).mpr
      by_contra h
      simp [augWeight,Layer.weight,h] at pos
    | inr r => exact (available_inr G P q c ⟨c,r⟩).mpr rfl
  choose w agree laws using fun c => rename_law (aug G (q c).a) (pool G P q)
    (addFactor G P q c) (addFactor_inc G P q c) (available G P q c)
    (augWeight (P c).weight (q c).a) (q c).prob (q c).m
    (q c).marg (q c).supp (ok c) (q c).miss
  exact ⟨w,fun c e => agree c (.inl e),laws⟩

end
end MultiTotal.Rounding
