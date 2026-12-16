import MultiDivision.Combine
import MultiDivision.Ordinary
import MultiEarly.Estimates

/-! An early color contributes an odd column exactly when its hit
count has the wrong parity. The late palette adds at most p columns. -/

namespace MultiTotal.Placement

open Finset Graph
open scoped Classical
noncomputable section

variable {V E X F : Type} {G : Graph V E} {r p : ℕ}

theorem parity_upper_count (A : G.Painting (Fin r ⊕ Fin p)) (S : Finset V)
    (H : Graph X F) (Y : Fin r → Finset F) (v : V ↪ X)
    (hits : ∀ c, (A.coverage S (.inl c):ℝ) = Walk.hits H (Y c) (S.map v)) :
    ((Ordinary.columns S.card (A.coverage S)).card:ℝ) ≤
      Shortcut.wrong H Y (S.map v) + p := by
  let T := (univ : Finset (Fin r)).filter fun c =>
    ((S.map v).filter fun x => (H.star (Y c) x).Nonempty).card % 2 ≠ (S.map v).card % 2
  have sub : Ordinary.columns S.card (A.coverage S) ⊆ T.disjSum (univ : Finset (Fin p)) := by
    rintro (c | c) hc
    · have odd := (mem_filter.mp hc).2
      rw [Nat.odd_iff] at odd
      have eq : A.coverage S (.inl c) =
          ((S.map v).filter fun x => (H.star (Y c) x).Nonempty).card := Nat.cast_inj.mp (hits c)
      refine inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,?_⟩)
      rw [← eq,card_map]
      have := A.coverage_le_card S (.inl c)
      omega
    · exact inr_mem_disjSum.mpr (mem_univ _)
  have bound := card_le_card sub
  rw [card_disjSum,card_univ,Fintype.card_fin] at bound
  change _ ≤ (T.card : ℝ) + p
  exact_mod_cast bound

theorem parity_automatic (A : G.Painting (Fin r ⊕ Fin p)) (S : Finset V)
    (large : r + p ≤ 2*S.card) :
    (Ordinary.columns S.card (A.coverage S)).card ≤ 2*S.card :=
  Ordinary.automatic _ _ (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; exact large)

end
end MultiTotal.Placement
