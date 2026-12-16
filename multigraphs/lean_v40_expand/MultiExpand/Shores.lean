import MultiExpand.Names
import MultiEarly.Estimates
import MultiGroupBalance.Parity

/-! Each retained name contributes at the corresponding endpoints on
the two graphs. This preserves shore counts, ordinary parity, and
the signed discrepancy when the two cardinality offsets agree. -/

namespace MultiTotal.Expand

open Finset
open scoped Classical
noncomputable section

variable {V E W F : Type} {r : ℕ} {G : Graph V E} {H : Graph W F}

theorem count_coverage (Y : H.Painting (Fin r)) (L : Finset W) (K : Finset F)
    (live : ∀ x ∈ L, ∀ e, H.Inc x e → e ∈ K) (c : Fin r) :
    GroupBalance.count Y L K c = Y.coverage L c := by
  unfold GroupBalance.count Graph.Painting.coverage
  conv_rhs => rw [card_filter]
  refine sum_congr rfl fun x hx => ?_
  split
  next hit =>
    obtain ⟨e,inc,col⟩ := hit
    refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr
      ⟨e,mem_filter.mpr ⟨H.mem_star.mpr ⟨live x hx e inc,inc⟩,col⟩⟩)
    intro a ha b hb
    obtain ⟨sa,ca⟩ := mem_filter.mp ha
    obtain ⟨sb,cb⟩ := mem_filter.mp hb
    exact Y.proper (H.mem_star.mp sa).2 (H.mem_star.mp sb).2 (ca.trans cb.symm)
  next miss =>
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro e he
    obtain ⟨star,col⟩ := mem_filter.mp he
    exact miss ⟨e,(H.mem_star.mp star).2,col⟩

namespace Names

variable [DecidableEq E] {f : V → W} {K : Finset F} {j : ↥K ↪ E}
    (h : Names G H f K j) (Y : H.Painting (Fin r))

include h

theorem hits (A : Finset V) (B : Finset W) (eq : ∀ x, x ∈ A ↔ f x ∈ B) (c : Fin r) :
    Walk.hits G (classes K j Y c) A = (GroupBalance.count Y B K c : ℝ) := by
  have bound := h.boundary Y A B eq c
  rw [Shortcut.boundaryHits, inter_eq_left.mpr (classes_subset K j Y c)] at bound
  exact bound

theorem wrong (A : Finset V) (B : Finset W) (eq : ∀ x, x ∈ A ↔ f x ∈ B) :
    Shortcut.wrong G (classes K j Y) A = ((GroupBalance.wrong Y B K A.card).card : ℝ) := by
  unfold Shortcut.wrong GroupBalance.wrong
  rw [Nat.cast_inj]
  apply congrArg Finset.card
  refine filter_congr fun c _ => ?_
  have count := h.hits Y A B eq c
  rw [Walk.hits, Nat.cast_inj] at count
  rw [count]

theorem discrepancy (A B : Finset V) (L R : Finset W)
    (left : ∀ x, x ∈ A ↔ f x ∈ L) (right : ∀ x, x ∈ B ↔ f x ∈ R)
    (offset : A.card + R.card = L.card + B.card) (c : Fin r) :
    Walk.discrepancy G (classes K j Y c) A B = GroupBalance.signed Y L R K c := by
  rw [Walk.discrepancy, h.hits Y A L left c, h.hits Y B R right c, GroupBalance.signed]
  have eq : (A.card : ℝ) + R.card = L.card + B.card := by exact_mod_cast offset
  linarith only [eq]

end Names
end
end MultiTotal.Expand
