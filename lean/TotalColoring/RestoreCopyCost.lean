import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Edges between copies account exactly for the remaining deficit.
Within a copy, only the neighbors added by the exchanges cost extra. -/

namespace TotalColoring.Restore

open Finset SimpleGraph

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
    (H : SimpleGraph (C × V)) (P G : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel P.Adj] [DecidableRel G.Adj]
    {q w : V → ℕ} {t : ℕ}

theorem cross_degree (reg : H.IsRegularOfDegree t)
    (same : ∀ i x y, H.Adj (i, x) (i, y) ↔ P.Adj x y)
    (deg : ∀ x, P.degree x + q x = t) (i : C) (x : V) :
    ((H.neighborFinset (i, x)).filter fun z => i ≠ z.1).card = q x := by
  have within : ((H.neighborFinset (i, x)).filter fun z => i = z.1) =
      (P.neighborFinset x).image (Prod.mk i) := by
    ext ⟨j, y⟩
    by_cases eq : i = j
    · subst j
      simp [same]
    · simp [eq]
  have count := card_filter_add_card_filter_not (s := H.neighborFinset (i, x))
    (fun z => i = z.1)
  have inj : Function.Injective (Prod.mk i : V → C × V) := fun _ _ h => congrArg Prod.snd h
  rw [within, card_image_of_injective _ inj, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, reg (i, x), ← deg x] at count
  exact Nat.add_left_cancel count

theorem copy_cost (reg : H.IsRegularOfDegree t)
    (same : ∀ i x y, H.Adj (i, x) (i, y) ↔ P.Adj x y)
    (deg : ∀ x, P.degree x + q x = t)
    (new : ∀ x, (P.neighborFinset x \ G.neighborFinset x).card ≤ w x) (i : C) (x : V) :
    ((H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2)).card ≤ w x + q x := by
  let inside := (P.neighborFinset x \ G.neighborFinset x).image (Prod.mk i)
  let outside := (H.neighborFinset (i, x)).filter fun z => i ≠ z.1
  have cover : ((H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2)) ⊆
      inside ∪ outside := by
    rintro ⟨j, y⟩ hz
    obtain ⟨edge, extra⟩ := mem_filter.mp hz
    by_cases eq : i = j
    · subst j
      have py := (same i x y).mp ((H.mem_neighborFinset _ _).mp edge)
      have gy : y ∉ G.neighborFinset x :=
        fun e => extra ⟨rfl, (G.mem_neighborFinset _ _).mp e⟩
      exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_sdiff.mpr
        ⟨(P.mem_neighborFinset _ _).mpr py, gy⟩)))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨edge, eq⟩))
  exact ((card_le_card cover).trans (card_union_le _ _)).trans (Nat.add_le_add
    (card_image_le.trans (new x)) (cross_degree H P reg same deg i x).le)

end TotalColoring.Restore
