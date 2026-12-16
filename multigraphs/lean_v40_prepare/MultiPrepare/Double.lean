import MultiTotalNext.RoundDouble

/-!
The degree and multiplicity hypotheses for the odd preparation only
apply on regular vertices. When a vertex represents a core, doubling
keeps precisely the remaining copies from its own layer.
-/

namespace MultiTotal.Prepare

open Finset Factor
open scoped Classical

variable {V E : Type} [Fintype E] (G : Graph V E) (R : Finset V)

theorem double_mult [Fintype V] {μ : ℕ} (mp : 0 < μ)
    (hm : ∀ x ∈ R, ∀ y ∈ R, (G.bundle x y).card ≤ μ)
    (x : V × Bool) (hx : x ∈ R ×ˢ univ) (y : V × Bool) (hy : y ∈ R ×ˢ univ) :
    ((doubleHost G).bundle x y).card ≤ μ := by
  rcases x with ⟨v,i⟩
  rcases y with ⟨w,j⟩
  by_cases ij : i = j
  · subst j
    have sub : (doubleHost G).bundle (v,i) (w,i) ⊆
        (G.bundle v w).image (fun e => (Sum.inl (e,i) : DoubleEdge V E)) := by
      rintro (⟨e,t⟩ | u) he
      · simp only [Graph.bundle, mem_filter, mem_univ, true_and] at he
        obtain ⟨ne, a, b⟩ := he
        obtain ⟨hve,rfl⟩ := (inc_layer G _ _ _ _).mp a
        have vw : v ≠ w := fun h => ne (by rw [h])
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, vw, hve,
          ((inc_layer G _ _ _ _).mp b).1⟩, rfl⟩
      · simp only [Graph.bundle, mem_filter, mem_univ, true_and] at he
        obtain ⟨ne, a, b⟩ := he
        have eq := ((inc_join G _ _ _).mp a).symm.trans ((inc_join G _ _ _).mp b)
        exact (ne (by rw [eq])).elim
    exact (card_le_card sub).trans
      (card_image_le.trans (hm v (mem_product.mp hx).1 w (mem_product.mp hy).1))
  · have join {e : DoubleEdge V E} (he : e ∈ (doubleHost G).bundle (v,i) (w,j)) :
        e = .inr v := by
      simp only [Graph.bundle, mem_filter, mem_univ, true_and] at he
      obtain ⟨_, a, b⟩ := he
      rcases e with ⟨e,t⟩ | u
      · have hi := ((inc_layer G _ _ _ _).mp a).2
        have hj := ((inc_layer G _ _ _ _).mp b).2
        exact (ij (hi.symm.trans hj)).elim
      · exact congrArg Sum.inr ((inc_join G _ _ _).mp a)
    exact (card_le_one.mpr (fun _ a _ b => (join a).trans (join b).symm)).trans mp

variable [DecidableEq V] [DecidableEq E] (U : Finset E) (Z : Finset V)

theorem double_regular {d : ℕ} (reg : ∀ v ∈ R, G.deg v = d)
    (loss : ∀ v ∈ R, (G.star U v).card = if v ∈ Z then 2 else 1)
    (x : V × Bool) (hx : x ∈ R ×ˢ univ) :
    ((doubleHost G).star (layers (univ \ U) Z) x).card = d - 1 := by
  rcases x with ⟨v,i⟩
  have hv : v ∈ R := (mem_product.mp hx).1
  have sum := star_sub G (subset_univ U) v
  change _ + _ = G.deg v at sum
  rw [reg v hv, loss v hv] at sum
  rw [deg_layers]
  by_cases hz : v ∈ Z <;> simp only [hz, ite_true, ite_false] at sum ⊢ <;> omega

theorem double_outside (sub : Z ⊆ R) (x : V × Bool) (hx : x ∉ R ×ˢ univ) :
    ((doubleHost G).star (layers (univ \ U) Z) x).card + (G.star U x.1).card =
      G.deg x.1 := by
  rcases x with ⟨v,i⟩
  have hz : v ∉ Z := fun h => hx (mem_product.mpr ⟨sub h, mem_univ _⟩)
  rw [deg_layers, ite_eq_right hz, Nat.add_zero]
  exact star_sub G (subset_univ U) v

end MultiTotal.Prepare
