import MultiTotalNext.RoundOrient
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
For the first orientation in Lemma 14.2, supplement the two
layers by parallel edges between copies of each deficient vertex.
No new edge meets a vertex of full degree.
-/

namespace MultiTotal.Division

open Finset Factor
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E) {F : Finset E} {k : ℕ}

private abbrev Names (V E : Type) := (E × Bool) ⊕ (V × ℕ)

private def layers : Graph (V × Bool) (Names V E) where
  a := Sum.elim (fun p => (G.a p.1, p.2)) (fun v => (v.1, false))
  b := Sum.elim (fun p => (G.b p.1, p.2)) (fun v => (v.1, true))
  ne := by
    rintro (⟨e, i⟩ | ⟨v,j⟩)
    · simp [G.ne e]
    · simp

variable [Fintype V] [DecidableEq V] [DecidableEq E]

private def padded (F : Finset E) (k : ℕ) : Finset (Names V E) :=
  (F ×ˢ univ).disjSum (univ.biUnion fun v =>
    ({v} : Finset V) ×ˢ range (k - (G.star F v).card))

omit [DecidableEq E] in
private theorem pad_degree (bound : ∀ x, (G.star F x).card ≤ k) (v : V) (i : Bool) :
    ((layers G).star (padded G F k) (v,i)).card = k := by
  have eq : (layers G).star (padded G F k) (v,i) =
      ((G.star F v) ×ˢ {i}).disjSum ({v} ×ˢ range (k - (G.star F v).card)) := by
    ext d
    rcases d with ⟨e,j⟩ | ⟨x,n⟩
    · simp [padded, Graph.Inc, layers, or_and_right, and_assoc]
      grind
    · by_cases h : x = v
      · subst x
        cases i <;> simp [padded, Graph.Inc, layers]
      · simp [padded, Graph.Inc, layers, h, Ne.symm h]
  rw [eq]
  simp [Nat.add_sub_of_le (bound v)]

theorem orient_full (bound : ∀ x, (G.star F x).card ≤ k) (even : Even k) :
    ∃ a b : E → V, (∀ e, G.Joins e (a e) (b e)) ∧ ∀ x, (G.star F x).card = k →
      (row a F x).card = k / 2 ∧ (row b F x).card = k / 2 := by
  obtain ⟨l,r,ends,regular,_⟩ := orient (layers G) (fun ⟨x,i⟩ =>
    pad_degree G bound x i) even
  let old (e : E) : Names V E := .inl (e,false)
  let a (e) := (l (old e)).1
  let b (e) := (r (old e)).1
  have form (e) : G.Joins e (a e) (b e) ∧ (l (old e)).2 = false := by
    have h := ends (old e)
    simp only [Graph.Joins, old, layers, Sum.elim_inl] at h
    unfold Graph.Joins a b
    unfold old
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [← h₁, ← h₂] <;> simp
  refine ⟨a,b,fun e => (form e).1,?_⟩
  intro x full
  have eq : row l (padded G F k) (x,false) = (row a F x).image old := by
    ext d
    constructor
    · intro hd
      simp only [row,mem_filter] at hd
      obtain ⟨hd,hx⟩ := hd
      have inc : (layers G).Inc (x,false) d := by
        rw [← hx]
        exact (ends d).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      rcases d with ⟨e,i⟩ | ⟨y,n⟩
      · have hi : i = false := by
          simp only [layers,Graph.Inc, Sum.elim_inl] at inc
          exact inc.elim (fun h => congrArg Prod.snd h) (fun h => congrArg Prod.snd h)
        subst i
        refine mem_image.mpr ⟨e,?_,rfl⟩
        simp only [row,mem_filter]
        exact ⟨by simpa [padded] using hd,congrArg Prod.fst hx⟩
      · have hy : y = x := by simpa [Graph.Inc,layers] using inc
        subst y
        simp [padded,full] at hd
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      simp only [row,mem_filter] at he ⊢
      obtain ⟨he,hx⟩ := he
      exact ⟨by simp [old,padded,he],Prod.ext hx (form e).2⟩
  have out := regular (x,false)
  rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst (Sum.inl.inj h))] at out
  have sum := row_add G (fun e => (form e).1) F x
  exact ⟨out,by have := Nat.even_iff.mp even; omega⟩

end
end MultiTotal.Division
