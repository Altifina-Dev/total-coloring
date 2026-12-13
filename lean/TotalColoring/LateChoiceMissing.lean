import TotalColoring.LateChoice
import TotalColoring.LateDegree

/-! Choose missing colors at waiting vertices. The graph imposing
vertex conflicts may differ from the graph carrying the edge classes. -/

namespace TotalColoring.LateChoice

open Finset Oriented.System
open scoped Classical

variable {V C Z : Type} (J : SimpleGraph V) (Y : Finset V)

/-- It suffices that each available color at a vertex is also available
at at most one waiting neighbor. Any two distinct colors can be used
as the slots when the list is larger. -/
theorem of_missing (missing : V → Finset C)
    (many : ∀ x ∈ Y, 2 ≤ (missing x).card)
    (sparse : ∀ x ∈ Y, ∀ c ∈ missing x, (Y.filter fun y => J.Adj x y ∧ c ∈ missing y).card ≤ 1) :
    ∃ f : ↥Y → C, (∀ x, f x ∈ missing x.val) ∧
      ∀ x y, J.Adj x.val y.val → f x ≠ f y := by
  let slot (x : Y) : Fin 2 ↪ ↥(missing x.val) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact many x.val x.property))
  let color (s : ↥Y × Fin 2) := (slot s.1 s.2).val
  have one (s) : (univ.filter (conflict J Y color s)).card ≤ 1 := by
    let N := Y.filter fun y => J.Adj s.1.val y ∧ color s ∈ missing y
    have low : N.card ≤ 1 := sparse s.1.val s.1.property _ (slot s.1 s.2).property
    have hit (t : ↥Y × Fin 2) (h : conflict J Y color s t) : t.1.val ∈ N := by
      refine mem_filter.mpr ⟨t.1.property, h.1, ?_⟩
      rw [h.2]
      exact (slot t.1 t.2).property
    apply card_le_one.mpr
    rintro ⟨y, i⟩ hy ⟨z, k⟩ hz
    have a := (mem_filter.mp hy).2
    have b := (mem_filter.mp hz).2
    have eq : y = z := Subtype.ext (card_le_one.mp low _ (hit _ a) _ (hit _ b))
    subst z
    exact Prod.ext rfl ((slot y).injective (Subtype.ext (a.2.symm.trans b.2)))
  obtain ⟨pick, ok⟩ := choose_slots J Y color one
  exact ⟨fun x => color (x, pick x), fun x => (slot x (pick x)).property, ok⟩

variable [Fintype C]

theorem of_classes_map {G : SimpleGraph Z} (A : Classes G C) (e : V → Z)
    (many : ∀ x ∈ Y, 2 ≤ (univ.filter fun c => A.free c (e x)).card)
    (sparse : ∀ x ∈ Y, ∀ c, A.free c (e x) →
      (Y.filter fun y => J.Adj x y ∧ A.free c (e y)).card ≤ 1) :
    ∃ f : ↥Y → C, (∀ x, A.free (f x) (e x.val)) ∧ ∀ x y, J.Adj x.val y.val → f x ≠ f y := by
  let missing (x : V) := univ.filter fun c => A.free c (e x)
  have one (x : V) (hx : x ∈ Y) (c : C) (hc : c ∈ missing x) :
      (Y.filter fun y => J.Adj x y ∧ c ∈ missing y).card ≤ 1 := by
    simpa only [missing, mem_filter, mem_univ, true_and] using
      sparse x hx c (mem_filter.mp hc).2
  obtain ⟨f, free, ok⟩ := of_missing J Y missing many one
  exact ⟨f, fun x => (mem_filter.mp (free x)).2, ok⟩

theorem of_classes {G : SimpleGraph V} (A : Classes G C)
    (many : ∀ x ∈ Y, 2 ≤ (univ.filter fun c => A.free c x).card)
    (sparse : ∀ x ∈ Y, ∀ c, A.free c x → (Y.filter fun y => J.Adj x y ∧ A.free c y).card ≤ 1) :
    ∃ f : ↥Y → C, (∀ x, A.free (f x) x.val) ∧ ∀ x y, J.Adj x.val y.val → f x ≠ f y :=
  of_classes_map J Y A id many sparse

/-- Two colors are missing whenever the waiting degree is at least two
below the palette size. This applies even to partial edge classes. -/
theorem of_degree [Fintype Z] {G : SimpleGraph Z} [DecidableRel G.Adj]
    (A : Classes G C) (e : V → Z)
    (degree : ∀ x ∈ Y, G.degree (e x) + 2 ≤ Fintype.card C)
    (sparse : ∀ x ∈ Y, ∀ c, A.free c (e x) →
      (Y.filter fun y => J.Adj x y ∧ A.free c (e y)).card ≤ 1) :
    ∃ f : ↥Y → C, (∀ x, A.free (f x) (e x.val)) ∧ ∀ x y, J.Adj x.val y.val → f x ≠ f y := by
  refine of_classes_map J Y A e ?_ sparse
  intro x hx
  have count := A.remainder_degree (e x)
  have room := degree x hx
  omega

end TotalColoring.LateChoice
