import MultiRounding.Named

/-! Pair the entries of each dyadic list while retaining every edge
name. Only the colors supported on a pair in X enter the load. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round
open scoped Classical
noncomputable section

variable {C V E : Type} {m : ℕ}

def listSum [Fintype C] (M : C → Fin (2 ^ m) → Finset E) (w : Finset E → ℝ) :=
  ∑ c, ∑ i, w (M c i)

private def pairIndex (m : ℕ) : Bool × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  Fintype.equivOfCardEq (by simp [pow_succ'])

variable (M : C → Fin (2 ^ (m + 1)) → Finset E)

def part (b : Bool) (x : C × Fin (2 ^ m)) := M x.1 (pairIndex m (b, x.2))

theorem part_mem (b : Bool) (x : C × Fin (2 ^ m)) : ∃ i, part M b x = M x.1 i :=
  ⟨pairIndex m (b, x.2), rfl⟩

theorem part_le (F : C → Finset E) (sub : ∀ c i, M c i ⊆ F c)
    (b : Bool) (x : C × Fin (2 ^ m)) : part M b x ⊆ F x.1 :=
  sub x.1 (pairIndex m (b, x.2))

variable [Fintype C]

theorem listSum_parts (w : Finset E → ℝ) :
    listSum M w = (∑ i, w (part M true i)) + ∑ i, w (part M false i) := by
  rw [listSum, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [← (pairIndex m).sum_comp (fun j => w (M c j)), Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

variable {G : Graph V E} {F : C → Finset E} {X : Finset V} {μ : ℕ}

def Overlap (G : Graph V E) (F : C → Finset E) (X : Finset V) (μ : ℕ) :=
  ∀ x ∈ X, ∀ y ∈ X, (univ.filter fun c => (G.view (F c)).Adj x y).card ≤ μ

theorem paired_load (sub : ∀ c i, M c i ⊆ F c) (overlap : Overlap G F X μ)
    (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ X) :
    load (tower G (part M true)) (tower G (part M false)) x y ≤ μ * 2 ^ (m+1) := by
  let R := univ.filter fun c => (G.view (F c)).Adj x y
  have cap : (R ×ˢ (univ : Finset (Fin (2 ^ m)))).card ≤ μ * 2 ^ (m+1) := by
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul (overlap x hx y hy) (Nat.pow_le_pow_right (by decide) (by omega))
  refine le_trans (card_le_card ?_) cap
  intro i hi
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
  rcases (mem_filter.mp hi).2 with a | b
  · exact G.view_mono (part_le M F sub true i) a.2
  · exact G.view_mono (part_le M F sub false i) b.2

theorem overlap_of_disjoint [Fintype E] (disj : Pairwise fun i j => Disjoint (F i) (F j))
    (mult : ∀ x ∈ X, ∀ y ∈ X, (G.bundle x y).card ≤ μ) :
    Overlap G F X μ := by
  intro x hx y hy
  let C' := univ.filter fun c => (G.view (F c)).Adj x y
  have hit (c) (hc : c ∈ C') : ∃ e ∈ F c, e ∈ G.bundle x y := by
    have adj := (mem_filter.mp hc).2
    obtain ⟨e, he, hj⟩ := adj
    refine ⟨e, he, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have ne := G.ne e
    unfold Graph.Joins at hj
    unfold Graph.Inc
    grind
  choose e he hb using hit
  have size : C'.attach.card = C'.card := card_attach
  change C'.card ≤ μ
  rw [← size]
  refine le_trans (card_le_card_of_injOn (fun c : C' => e c.1 c.2)
    (fun c _ => hb c.1 c.2) ?_) (mult x hx y hy)
  rintro ⟨i,hi⟩ _ ⟨j,hj⟩ _ eq
  change e i hi = e j hj at eq
  apply Subtype.ext
  change i = j
  by_contra ne
  exact disjoint_left.mp (disj ne) (he i hi) (eq.symm ▸ he j hj)

end
end MultiTotal.Rounding
