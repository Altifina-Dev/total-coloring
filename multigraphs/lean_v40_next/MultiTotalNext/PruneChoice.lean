import MultiTotal.Simple
import TotalColoring.SlotsTightHall

/-! Distinct short-side targets for Lemma 7.6. A vertex needing q
deletions is represented by q slots. In each block every nonempty
collection of slots has at least as many available targets as there
are slots in the entire block. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I]

abbrev UnitsAt (q : V → ℕ) := (x : V) × Fin (q x)

omit [Fintype I] in
theorem units_count (q : V → ℕ) (S : Finset V) :
    (univ.filter fun p : UnitsAt q => p.1 ∈ S).card = ∑ x ∈ S, q x := by
  let T := univ.filter fun p : UnitsAt q => p.1 ∈ S
  have sub : (T : Set (UnitsAt q)).MapsTo Sigma.fst S := fun _ h => (mem_filter.mp h).2
  change T.card = _
  rw [card_eq_sum_card_fiberwise sub]
  refine sum_congr rfl fun x hx => ?_
  have eq : T.filter (fun p => p.1 = x) =
      (univ : Finset (Fin (q x))).image (fun j => (⟨x,j⟩ : UnitsAt q)) := by
    ext ⟨y,j⟩
    constructor
    · intro h
      have e : y = x := (mem_filter.mp h).2
      subst y
      exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
    · intro h
      obtain ⟨z, _, e⟩ := mem_image.mp h
      have hxy : x = y := congrArg Sigma.fst e
      subst y
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have inj : Function.Injective (fun j : Fin (q x) => (⟨x,j⟩ : UnitsAt q)) := by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj h).2
  rw [eq, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

def load (q : V → ℕ) (block : V → I) (i : I) := ∑ x ∈ univ.filter (fun x => block x = i), q x

omit [Fintype I] in
theorem load_eq (q : V → ℕ) (block : V → I) (i : I) :
    (univ.filter fun p : UnitsAt q => block p.1 = i).card = load q block i := by
  simpa only [mem_filter, mem_univ, true_and, load] using
    units_count q (univ.filter fun x => block x = i)

theorem assign_targets (q : V → ℕ) (block : V → I) (pool : V → Finset V)
    (same : ∀ x, 0 < q x → ∀ y ∈ pool x, block y = block x)
    (many : ∀ x, 0 < q x → load q block (block x) ≤ (pool x).card) :
    ∃ f : UnitsAt q → V, Function.Injective f ∧ ∀ p, f p ∈ pool p.1 := by
  let row (p : UnitsAt q) := pool p.1
  apply (all_card_le_biUnion_card_iff_existsInjective' row).mp
  intro T
  have split : (T : Set (UnitsAt q)).MapsTo (fun p => block p.1) ↑(univ : Finset I) :=
    fun _ _ => mem_univ _
  have split' : (T.biUnion row : Set V).MapsTo block ↑(univ : Finset I) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise split, card_eq_sum_card_fiberwise split']
  refine sum_le_sum fun i _ => ?_
  rcases (T.filter fun p => block p.1 = i).eq_empty_or_nonempty with none | ⟨p,hp⟩
  · rw [none, card_empty]
    exact Nat.zero_le _
  obtain ⟨inT, eq⟩ := mem_filter.mp hp
  have pos : 0 < q p.1 := Nat.zero_lt_of_lt p.2.isLt
  refine (card_le_card (filter_subset_filter _ (subset_univ T))).trans ?_
  rw [load_eq, ← eq]
  apply (many p.1 pos).trans
  exact card_le_card fun y hy =>
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, inT, hy⟩, same p.1 pos y hy⟩

end
end MultiTotal.Protect
