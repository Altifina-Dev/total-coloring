import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Group.Fin.Basic

/-! Restore the remaining deficits between copies. Opposite sides
are paired by prescribing the sum of their indices modulo d. Distinct
sums give disjoint perfect matchings on the copies of a vertex. -/

namespace TotalColoring.Restore

open Finset SimpleGraph

abbrev Copies (d : ℕ) := Bool × Fin d

private def partner {d : ℕ} (i : Copies d) (k : Fin d) : Copies d :=
  (!i.1, k - i.2)

private theorem partner_ne {d : ℕ} (i : Copies d) (k : Fin d) : partner i k ≠ i := by
  intro eq
  have bad : (!i.1) = i.1 := congrArg Prod.fst eq
  cases h : i.1 <;> simp [h] at bad

private theorem partner_twice {d : ℕ} [NeZero d] (i : Copies d) (k : Fin d) :
    partner (partner i k) k = i := by
  simp [partner, sub_sub_cancel]

theorem copies (d : ℕ) (dp : 0 < d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → ℕ) (t : ℕ)
    (low : ∀ x, q x ≤ d) (reg : ∀ x, G.degree x + q x = t) :
    ∃ (H : SimpleGraph (Copies d × V)) (_ : DecidableRel H.Adj),
      H.IsRegularOfDegree t ∧ (∀ i x y, H.Adj (i, x) (i, y) ↔ G.Adj x y) ∧
      ∀ i j x y, i ≠ j → H.Adj (i, x) (j, y) → x = y := by
  let _ : NeZero d := ⟨dp.ne'⟩
  let H : SimpleGraph (Copies d × V) := {
    Adj u v := (u.1 = v.1 ∧ G.Adj u.2 v.2) ∨
      ∃ k : Fin (q u.2), (partner u.1 (Fin.castLE (low u.2) k), u.2) = v
    symm.symm u v h := by
      rcases h with ⟨eq, adj⟩ | ⟨k, rfl⟩
      · exact .inl ⟨eq.symm, adj.symm⟩
      · exact .inr ⟨k, Prod.ext (partner_twice _ _) rfl⟩
    loopless.irrefl u h := by
      rcases h with ⟨_, adj⟩ | ⟨k, eq⟩
      · exact adj.ne rfl
      · exact partner_ne u.1 _ (congrArg Prod.fst eq) }
  let dec : DecidableRel H.Adj := fun u v => Classical.propDecidable (H.Adj u v)
  refine ⟨H, dec, ?_, ?_, ?_⟩
  · rintro ⟨i, x⟩
    let old (y : V) := (i, y)
    let extra (k : Fin (q x)) := (partner i (Fin.castLE (low x) k), x)
    have old_inj : Function.Injective old := fun _ _ e => congrArg Prod.snd e
    have extra_inj : Function.Injective extra := by
      intro k l e
      apply Fin.castLE_injective (low x)
      exact sub_left_inj.mp (congrArg (fun z : Copies d × V => z.1.2) e)
    have sep : Disjoint ((G.neighborFinset x).image old) (univ.image extra) := by
      apply Finset.disjoint_left.mpr
      intro z hz h
      obtain ⟨y, _, rfl⟩ := mem_image.mp hz
      obtain ⟨k, _, eq⟩ := mem_image.mp h
      exact partner_ne i _ (congrArg Prod.fst eq)
    have neighbors : H.neighborFinset (i, x) =
        (G.neighborFinset x).image old ∪ univ.image extra := by
      ext ⟨j, y⟩
      rw [mem_neighborFinset, mem_union]
      constructor
      · rintro (⟨eq, edge⟩ | ⟨k, eq⟩)
        · exact .inl (mem_image.mpr ⟨y, (G.mem_neighborFinset x y).mpr edge,
            Prod.ext eq rfl⟩)
        · exact .inr (mem_image.mpr ⟨k, mem_univ _, eq⟩)
      · rintro (h | h)
        · obtain ⟨z, hz, eq⟩ := mem_image.mp h
          rw [← eq]
          exact .inl ⟨rfl, (G.mem_neighborFinset x z).mp hz⟩
        · obtain ⟨k, _, eq⟩ := mem_image.mp h
          exact .inr ⟨k, eq⟩
    rw [← card_neighborFinset_eq_degree, neighbors, card_union_of_disjoint sep,
      card_image_of_injective _ old_inj, card_image_of_injective _ extra_inj,
      card_neighborFinset_eq_degree, card_univ, Fintype.card_fin, reg]
  · intro i x y
    refine ⟨?_, fun adj => .inl ⟨rfl, adj⟩⟩
    rintro (⟨_, adj⟩ | ⟨k, eq⟩)
    · exact adj
    · exact (partner_ne i _ (congrArg Prod.fst eq)).elim
  · intro i j x y ne adj
    rcases adj with ⟨eq, _⟩ | ⟨k, eq⟩
    · exact (ne eq).elim
    · exact congrArg Prod.snd eq

end TotalColoring.Restore
