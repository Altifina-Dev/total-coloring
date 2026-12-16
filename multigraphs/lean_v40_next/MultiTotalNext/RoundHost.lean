import MultiTotalNext.RoundGap
import MultiTotalNext.RoundDouble

/-!
# Original copies in the doubled host

Separate the two types of edge name, then estimate the initial gap
using the original gap in each layer independently.
-/

namespace MultiTotal.Factor

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) {R : Finset E} {Z : Finset V} {d N : ℕ} {β : ℝ}

omit [Fintype V] in
theorem copies_layers (loss : ∀ x, (G.star R x).card = if x ∈ Z then 2 else 1) :
    Copies (doubleHost G) Prod.snd (layers (univ \ R) Z) (layers univ ∅) := by
  constructor
  · rintro (⟨e,i⟩ | x) h
    · rfl
    · simp [layers] at h
  · rintro (⟨e,i⟩ | x) _ h
    · simp [layers] at h
    · exact Bool.false_ne_true
  · rintro ⟨x,i⟩
    rw [diff_layers, deg_layers]
    by_cases h : x ∈ Z <;> simp [Graph.star, h]
  · rintro ⟨x,i⟩
    rw [diff_layers, deg_layers]
    have eq : (univ : Finset E) \ (univ \ R) = R := by ext; simp
    rw [eq, loss]
    by_cases h : x ∈ Z <;> simp [h]

def layerPart (F : Finset (DoubleEdge V E)) (i : Bool) : Finset E :=
  univ.filter (fun e => Sum.inl (e,i) ∈ F)

theorem layer_count (F : Finset (DoubleEdge V E)) (i : Bool) (U : Finset V) :
    count (doubleHost G) F (U ×ˢ {i}) = count G (layerPart F i) U := by
  unfold count
  symm
  apply congrArg Nat.cast
  apply card_bij (fun e _ => Sum.inl (e,i))
  · intro e he
    simpa [doubleHost, Graph.inside, layerPart] using he
  · intro _ _ _ _ h
    exact congrArg Prod.fst (Sum.inl.inj h)
  · rintro (⟨e,j⟩ | x) h
    · have eq : j = i := by
        simp [doubleHost, Graph.inside] at h
        grind
      subst j
      exact ⟨e, by simpa [doubleHost, Graph.inside, layerPart] using h, rfl⟩
    · cases i <;> simp [doubleHost, Graph.inside] at h

theorem initial_layers (loss : ∀ x, (G.star R x).card = if x ∈ Z then 2 else 1)
    (gap : ∀ S : Finset V, S.card ≤ N → 2 * ((G.inside S).card : ℝ) ≤ (1 - β) * d * S.card) :
    Initial (doubleHost G) (layers (univ \ R) Z) d N β := by
  apply (copies_layers G loss).initial (doubleHost G) Prod.snd
  intro i S same small
  let U := S.image Prod.fst
  have eq : S = U ×ˢ {i} := by
    ext x
    rcases x with ⟨x,j⟩
    constructor
    · intro hx
      exact mem_product.mpr ⟨mem_image.mpr ⟨_, hx, rfl⟩, mem_singleton.mpr (same _ hx)⟩
    · intro hx
      obtain ⟨mem, jmem⟩ := mem_product.mp hx
      obtain ⟨⟨y,k⟩, h, hxy⟩ := mem_image.mp mem
      have hk : k = i := same _ h
      have hj : j = i := mem_singleton.mp jmem
      change y = x at hxy
      simpa only [hk, hj, hxy] using h
  have full : layerPart (layers univ (∅ : Finset V)) i = (univ : Finset E) := by
    ext; simp [layerPart, layers]
  rw [eq, layer_count, full, count, inter_univ, card_product, card_singleton, mul_one]
  exact gap U (card_image_le.trans small)

end
end MultiTotal.Factor
