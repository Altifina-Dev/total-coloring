import MultiAssemble.LocalCounts

/-! The palette hypotheses for a retained core, expressed in the
original vertex set and with the original colors. -/

namespace MultiTotal.Graph

open Finset Overfull
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [Fintype E] [DecidableEq C] {q : ℕ}
    (G : Graph V E)

theorem first_ready (S : Finset V) (P : V → Finset C) (e : C ≃ Fin q)
    (lists : Theorem24) (r : CoreScale) (mu : G.mu ≤ r.t)
    (order : r.minOrder lists ≤ S.card)
    (sizes : ∀ x ∈ S, (P x).card = (G.star (G.inside S) x).card)
    (even : ∀ c, Even (S.filter fun x => c ∈ P x).card)
    (rows : ∀ x ∈ S, (q : ℝ) - (P x).card ≤ r.tolerance lists * S.card)
    (columns : ∀ c, ((S.filter fun x => c ∉ P x).card : ℝ) ≤ r.tolerance lists * S.card)
    (walks : let K := G.first_retain S (fun x => (P x.val).image e)
             ∀ x y, K.shape.admissible x y →
               r.b * (K.shape.size : ℝ) ^ (r.length - 1) ≤ K.graph.namedWalkCount r.length x y) :
    (G.first_retain S (fun x => (P x.val).image e)).Ready lists r := by
  let K := G.first_retain S (fun x => (P x.val).image e)
  have size : K.shape.size = S.card := by
    change Fintype.card ↥S = S.card
    exact Fintype.card_coe S
  have col := ordinary_columns P e S (r.tolerance lists) even columns
  refine ⟨K.retained_mu.trans mu, trivial, trivial, ?_, ?_, col.1, col.2, walks, ?_⟩
  · exact order.trans_eq size.symm
  · intro x
    rw [K.retained_deg x]
    exact (card_image_of_injective _ e.injective).trans (sizes x.val x.property)
  · intro x
    change ((q - ((P x.val).image e).card : ℕ) : ℝ) ≤ r.tolerance lists * K.shape.size
    rw [size, numbered_row]
    exact rows x.val x.property

theorem shores_ready (S T : Finset V) (P : V → Finset C) (e : C ≃ Fin q)
    (lists : Theorem24) (r : CoreScale) (mu : G.mu ≤ r.t)
    (left : S.Nonempty) (right : T.Nonempty) (sep : S = T ∨ Disjoint S T)
    (order : r.minOrder lists ≤ max S.card T.card)
    (sizes : ∀ x ∈ S ∪ T, (P x).card = (G.star (G.across S T) x).card)
    (even : S = T → ∀ c, Even (S.filter fun x => c ∈ P x).card)
    (balance : S ≠ T → ∀ c, (S.filter fun x => c ∈ P x).card =
      (T.filter fun x => c ∈ P x).card)
    (rows : ∀ x ∈ S ∪ T, (q : ℝ) - (P x).card ≤
      r.tolerance lists * (max S.card T.card : ℕ))
    (colS : ∀ c, ((S.filter fun x => c ∉ P x).card : ℝ) ≤
      r.tolerance lists * (max S.card T.card : ℕ))
    (colT : ∀ c, ((T.filter fun x => c ∉ P x).card : ℝ) ≤
      r.tolerance lists * (max S.card T.card : ℕ))
    (walks : let K := G.retain_shores S T (fun x => (P x).image e)
             ∀ x y, K.shape.admissible x y →
               r.b * (K.shape.size : ℝ) ^ (r.length - 1) ≤ K.graph.namedWalkCount r.length x y) :
    (G.retain_shores S T (fun x => (P x).image e)).Ready lists r := by
  let K := G.retain_shores S T (fun x => (P x).image e)
  have size : K.shape.size = max S.card T.card := shore_size S T
  have col := shore_columns P e S T (r.tolerance lists) even balance colS colT
  refine ⟨K.retained_mu.trans mu, G.shores_fit sep (fun x => (P x).image e),
    nonempty_shores left right, order.trans_eq size.symm, ?_, col.1, col.2, walks, ?_⟩
  · intro x
    rw [K.retained_deg x]
    exact (card_image_of_injective _ e.injective).trans (sizes x.val x.property)
  · intro x
    change ((q - ((P x.val).image e).card : ℕ) : ℝ) ≤ r.tolerance lists * K.shape.size
    rw [size, numbered_row]
    exact rows x.val x.property

end
end MultiTotal.Graph
