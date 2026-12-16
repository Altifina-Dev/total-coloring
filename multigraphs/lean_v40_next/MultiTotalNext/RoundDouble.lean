import MultiTotalNext.RoundReserve
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Doubling the residual host in the odd case

Use a name for each horizontal edge copy and one for every possible
vertical join. We keep only the joins on Z. Compare the doubling for
regularization in MultiTotal.RegularCopy.
-/

namespace MultiTotal.Factor

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E)

abbrev DoubleEdge (V E : Type) := (E × Bool) ⊕ V

def doubleHost : Graph (V × Bool) (DoubleEdge V E) where
  a := Sum.elim (fun p => (G.a p.1, p.2)) (fun v => (v, false))
  b := Sum.elim (fun p => (G.b p.1, p.2)) (fun v => (v, true))
  ne := by
    rintro (⟨e, i⟩ | v)
    · simp [G.ne e]
    · simp

def layers (U : Finset E) (Z : Finset V) : Finset (DoubleEdge V E) :=
  (U ×ˢ univ).disjSum Z

theorem inc_layer (v : V) (i j : Bool) (e : E) :
    (doubleHost G).Inc (v, i) (.inl (e, j)) ↔ G.Inc v e ∧ j = i := by
  simp [Graph.Inc, doubleHost, or_and_right]

theorem inc_join (v : V) (i : Bool) (w : V) :
    (doubleHost G).Inc (v, i) (.inr w) ↔ w = v := by
  cases i <;> simp [Graph.Inc, doubleHost]

variable [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem deg_layers (U : Finset E) (Z : Finset V) (v : V) (i : Bool) :
    ((doubleHost G).star (layers U Z) (v, i)).card =
      (G.star U v).card + if v ∈ Z then 1 else 0 := by
  have eq : (doubleHost G).star (layers U Z) (v, i) =
      ((G.star U v) ×ˢ {i}).disjSum (Z.filter fun w => w = v) := by
    ext e
    rcases e with ⟨e,j⟩ | w
    · simp [layers, inc_layer, and_assoc, eq_comm]
    · simp [layers, inc_join]
  rw [eq]
  by_cases hv : v ∈ Z <;> simp [hv, filter_eq']

theorem diff_layers (U R : Finset E) (Z W : Finset V) :
    layers U Z \ layers R W = layers (U \ R) (Z \ W) := by
  ext e
  rcases e with ⟨e,j⟩ | w <;> simp [layers]

variable [Fintype V] [Fintype E]

private theorem bundle_parts {X Y : Type} [Fintype Y] {H : Graph X Y}
    {v w : X} {e : Y} (h : e ∈ H.bundle v w) :
    v ≠ w ∧ H.Inc v e ∧ H.Inc w e := (mem_filter.mp h).2

omit [DecidableEq V] [DecidableEq E] in
theorem mu_doubleHost (hm : G.mu ≤ 2) : (doubleHost G).mu ≤ 2 := by
  apply Finset.sup_le
  rintro ⟨v, i⟩ _
  apply Finset.sup_le
  rintro ⟨w, j⟩ _
  by_cases hij : i = j
  · subst j
    have sub : (doubleHost G).bundle (v, i) (w, i) ⊆
        (G.bundle v w).image (fun e => (Sum.inl (e, i) : DoubleEdge V E)) := by
      rintro (⟨e, t⟩ | x) h
      · obtain ⟨hne, hv, hw⟩ := bundle_parts h
        obtain ⟨hve, rfl⟩ := (inc_layer G _ _ _ _).mp hv
        have hne' : v ≠ w := fun h => hne (by rw [h])
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hne', hve,
          ((inc_layer G _ _ _ _).mp hw).1⟩, rfl⟩
      · obtain ⟨hne, hv, hw⟩ := bundle_parts h
        have eq := ((inc_join G _ _ _).mp hv).symm.trans ((inc_join G _ _ _).mp hw)
        exact (hne (by rw [eq])).elim
    exact (card_le_card sub).trans
      (card_image_le.trans ((G.bundle_le v w).trans hm))
  · have join {e : DoubleEdge V E} (he : e ∈ (doubleHost G).bundle (v, i) (w, j)) :
        e = .inr v := by
      obtain ⟨_, hv, hw⟩ := bundle_parts he
      rcases e with ⟨e, t⟩ | x
      · have hi := ((inc_layer G _ _ _ _).mp hv).2
        have hj := ((inc_layer G _ _ _ _).mp hw).2
        exact (hij (hi.symm.trans hj)).elim
      · exact congrArg Sum.inr ((inc_join G _ _ _).mp hv)
    exact (card_le_one.mpr (fun _ hx _ hy => (join hx).trans (join hy).symm)).trans
      (by decide)

omit [Fintype V] in
theorem regular_layers {d : ℕ} {R : Finset E} {Z : Finset V}
    (reg : ∀ x, G.deg x = d)
    (loss : ∀ x, (G.star R x).card = if x ∈ Z then 2 else 1)
    (x : V × Bool) :
    ((doubleHost G).star (layers (univ \ R) Z) x).card = d - 1 := by
  rcases x with ⟨v,i⟩
  rw [deg_layers]
  have sum := star_sub G (subset_univ R) v
  change _ + _ = G.deg v at sum
  rw [reg, loss] at sum
  by_cases hv : v ∈ Z <;> simp only [hv, ite_true, ite_false] at sum ⊢ <;> omega

end
end MultiTotal.Factor
