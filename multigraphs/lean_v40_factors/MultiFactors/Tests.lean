import MultiRounding.Theorem

/-! Transfer tests on original names to the pooled graph in Lemma 14.5.
No private auxiliary name enters such a test. The scope of each test
and the number of tests read at each vertex are unchanged. -/

namespace MultiTotal.Division

open Finset Distribution Rounding
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (P : C → Layer G I) (q : ∀ c, (P c).Law)

theorem lift_scope (R : Finset E) :
    scope (pool G P q) (R.map Function.Embedding.inl) = scope G R := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,eq⟩ := mem_image.mp hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp ha
    exact mem_image.mpr ⟨e,he,eq⟩
  · intro hx
    obtain ⟨e,he,eq⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨.inl e,mem_map.mpr ⟨e,he,rfl⟩,eq⟩

theorem pool_target [Fintype C] (R : Finset E) (w : C → Pooled G P q → ℝ)
    (agree : ∀ c e, w c (.inl e) = (P c).weight e) :
    target w (R.map Function.Embedding.inl) = ∑ c, ∑ e ∈ R, (P c).weight e := by
  refine sum_congr rfl fun c _ => ?_
  rw [sum_map]
  exact sum_congr rfl fun e _ => agree c e

variable [DecidableEq (Pooled G P q)] (W : Finset (Finset E)) {b : ℕ}

def liftTests : Finset (Finset (Pooled G P q)) :=
  W.image (fun R => R.map Function.Embedding.inl)

theorem lift_mem {R : Finset E} (hr : R ∈ W) :
    R.map Function.Embedding.inl ∈ liftTests G P q W :=
  mem_image_of_mem _ hr

theorem lift_scope_card (x : V) :
    ((liftTests G P q W).filter fun R => x ∈ scope (pool G P q) R).card =
      (W.filter fun R => x ∈ scope G R).card := by
  rw [liftTests,filter_image,card_image_of_injective _ (map_injective _)]
  apply congrArg Finset.card
  ext R
  simp only [mem_filter,lift_scope]

theorem lift_few (few : ∀ x, (W.filter fun R => x ∈ scope G R).card ≤ b) :
    ∀ x, ((liftTests G P q W).filter fun R => x ∈ scope (pool G P q) R).card ≤ b := by
  intro x
  rw [lift_scope_card]
  exact few x

theorem lift_size (size : ∀ R ∈ W, R.card ≤ b) :
    ∀ R ∈ liftTests G P q W, R.card ≤ b := by
  intro S hs
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
  rw [card_map]
  exact size R hr

theorem lift_stars (stars : ∀ R ∈ W, ∃ x, ∀ e ∈ R, G.Inc x e) :
    ∀ R ∈ liftTests G P q W, ∃ x, ∀ e ∈ R, (pool G P q).Inc x e := by
  intro S hs
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
  obtain ⟨x,hx⟩ := stars R hr
  refine ⟨x,?_⟩
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_map.mp ha
  exact hx e he

end
end MultiTotal.Division
