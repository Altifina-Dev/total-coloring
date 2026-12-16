import MultiStages.LiftLayers
import MultiStages.Paid

/-! Payment of a reserve replacement remains local to its layer.
Every test in the doubled graph uses the corresponding one-copy bound. -/

namespace MultiTotal.Protect

open Finset Factor Replacements
open scoped Classical

variable {V E I : Type} {H L : Finset V}

theorem sum_receipts_layerMoves (G : Graph V E) (L : Finset V)
    (A : Bool → ↥H → Finset E) (S : Finset V) (i : Bool) :
    ∑ x ∈ S ×ˢ ({i} : Finset Bool),
      (receipts (doubleHost G) (H ×ˢ univ) (L ×ˢ univ) (layerMoves A) x : ℝ) =
      ∑ x ∈ S, (receipts G H L (A i) x : ℝ) := by
  rw [sum_product]
  simp only [sum_singleton, receipts_layerMoves]

theorem lift_paid [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Graph V E} {W R : Finset (DoubleEdge V E)}
    {F : Bool → Finset E} {A : Bool → ↥H → Finset E}
    {S : I → Finset V} {f : V → ℕ} {d : ℕ} {z η : ℝ}
    (dis : Disjoint W R)
    (h : ∀ i, Paid G (layerPart W i) (layerPart R i) (F i) H L S f d z η (A i)) :
    Paid (doubleHost G) W R (layerEdges F) (H ×ˢ univ) (L ×ˢ univ)
      (fun b : Bool × I => S b.2 ×ˢ {b.1}) (fun x => f x.1) d z η (layerMoves A) := by
  refine ⟨lift_replacements dis (fun i => (h i).moves), ?_, ?_, ?_, ?_⟩
  · rintro ⟨x,i⟩
    rw [card_star_layerEdges]
    exact (h i).charge x
  · rintro ⟨x,i⟩
    exact (h i).single x
  · rintro ⟨x,i⟩
    rw [receipts_layerMoves]
    exact (h i).arrive x
  · rintro ⟨i,b⟩
    rw [sum_receipts_layerMoves]
    exact (h i).budget b

end MultiTotal.Protect
