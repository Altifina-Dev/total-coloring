import TotalColoring.SlotsPairedGreedy

/-!
# Coloring a part with a sparse graph of boundary edges

Use a private palette on one side, then overwrite the paired vertices
with the chosen pair colors. The two palettes are disjoint, so the cap
survives and each pair color occurs with its prescribed multiplicity.
-/

namespace TotalColoring.Paired

open Finset
open scoped Classical

variable {V X C : Type*} [DecidableEq V] [DecidableEq C]

structure Filled (A : Finset V) (palette : Finset C) (ban : V → Finset C)
    (S : Finset X) (proj : X → V) (extra : V → Finset V) (g : X → C) (v : ℕ) (f : V → C) : Prop where
  allowed : ∀ x ∈ A, f x ∉ ban x
  source : ∀ x ∈ A, f x ∈ palette ∨ ∃ p ∈ S, proj p = x ∧ f x = g p
  proper : ∀ x ∈ A, ∀ y ∈ A, y ∈ extra x → f x ≠ f y
  cap : ∀ c, (A.filter fun x => f x = c).card ≤ v
  common : ∀ c, (S.filter fun p => g p = c).card ≤ (A.filter fun x => f x = c).card

theorem fill [Fintype C] [Nonempty C] {A : Finset V} (palette : Finset C)
    {ban : V → Finset C} {S : Finset X} {proj : X → V} {g : X → C} {v : ℕ}
    (image : ∀ p ∈ S, proj p ∈ A) (inj : Set.InjOn proj S)
    (banned : ∀ p ∈ S, g p ∉ ban (proj p)) (diff : ∀ p ∈ S, g p ∉ palette)
    (count : ∀ c, (S.filter fun p => g p = c).card ≤ v)
    (pos : 0 < v) {b z : ℝ} (few : ∀ x ∈ A, ((ban x).card : ℝ) ≤ b)
    (extra : V → Finset V) (symm : ∀ x y, y ∈ extra x → x ∈ extra y) (irrf : ∀ x, x ∉ extra x)
    {h : ℝ} (sparse : ∀ x, ((extra x).card : ℝ) ≤ h)
    (proper : ∀ p ∈ S, ∀ q ∈ S, proj q ∈ extra (proj p) → g p ≠ g q)
    (room : b + h + z < palette.card) (budget : (A.card : ℝ) ≤ z * v) :
    ∃ f : V → C, Filled A palette ban S proj extra g v f := by
  obtain ⟨T, sub, size, u, ok⟩ := greedy A palette ban (fun x y => y ∈ extra x)
    symm (fun x _ => irrf x) (k := A.card) pos few (h := h)
    (fun T _ ht => by
      obtain ⟨x, hx, notin⟩ := exists_mem_notMem_of_card_lt_card ht
      have le : T.filter (fun y => y ∈ extra x) ⊆ extra x := fun _ h => (mem_filter.mp h).2
      exact ⟨x, mem_sdiff.mpr ⟨hx, notin⟩, (Nat.cast_le.mpr (card_le_card le)).trans (sparse x)⟩)
    room budget
  have eq := eq_of_subset_of_card_le sub size.ge
  subst T
  let r (p : ↥S) := proj p.val
  have ri : Function.Injective r := fun p q h => Subtype.ext (inj p.property q.property h)
  let f := Function.extend r (fun p => g p.val) u
  have old (p : X) (hp : p ∈ S) : f (proj p) = g p :=
    ri.extend_apply (fun p => g p.val) u ⟨p, hp⟩
  have src (x : V) : f x = u x ∨ ∃ p ∈ S, proj p = x ∧ f x = g p := by
    by_cases h : ∃ p, r p = x
    · obtain ⟨p, rfl⟩ := h
      exact .inr ⟨p.val, p.property, rfl, old p.val p.property⟩
    · exact .inl (Function.extend_apply' _ _ _ h)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases src x with h | ⟨p, hp, rfl, h⟩
    · rw [h]
      exact (ok.allowed _ hx).2
    · rw [h]
      exact banned _ hp
  · intro x hx
    rcases src x with h | h
    · exact .inl (h.symm ▸ (ok.allowed x hx).1)
    · exact .inr h
  · intro x hx y hy adj same
    rcases src x with a | ⟨p, hp, rfl, a⟩ <;> rcases src y with b | ⟨q, hq, rfl, b⟩
    · exact ok.proper _ hx _ hy adj (a.symm.trans (same.trans b))
    · exact diff q hq ((a.symm.trans (same.trans b)) ▸ (ok.allowed _ hx).1)
    · exact diff p hp ((b.symm.trans (same.symm.trans a)) ▸ (ok.allowed _ hy).1)
    · exact proper _ hp _ hq adj (a.symm.trans (same.trans b))
  · intro c
    by_cases hc : c ∈ palette
    · apply (card_le_card _).trans (ok.cap c)
      intro x hx
      obtain ⟨mem, eq⟩ := mem_filter.mp hx
      rcases src x with h | ⟨p, hp, _, h⟩
      · exact mem_filter.mpr ⟨mem, h.symm.trans eq⟩
      · exact (diff p hp ((h.symm.trans eq).symm ▸ hc)).elim
    · have sub : (A.filter fun x => f x = c) ⊆ (S.filter fun p => g p = c).image proj := by
        intro x hx
        obtain ⟨mem, eq⟩ := mem_filter.mp hx
        rcases src x with h | ⟨p, hp, out, h⟩
        · exact (hc ((h.symm.trans eq) ▸ (ok.allowed _ mem).1)).elim
        · exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, h.symm.trans eq⟩, out⟩
      exact ((card_le_card sub).trans card_image_le).trans (count c)
  · intro c
    have sub : (S.filter fun p => g p = c).image proj ⊆ A.filter fun x => f x = c := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨mem, eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨image p mem, (old p mem).trans eq⟩
    have le := card_le_card sub
    rw [card_image_iff.mpr (inj.mono (show (↑(S.filter fun p => g p = c) : Set X) ⊆ ↑S
      from filter_subset _ _))] at le
    exact le

end TotalColoring.Paired
