import TotalColoring.EdmondsData

/-! Contract the complement of an odd set to one additional vertex.
Lifting cuts preserves their weights and preserves parity. -/

namespace TotalColoring.Edmonds

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {l r : E → V} {w : E → ℝ}

def project (S : Finset V) (x : V) : Option ↥S :=
  if h : x ∈ S then some ⟨x, h⟩ else none

def keep (l r : E → V) (w : E → ℝ) (S : Finset V) (e : E) :=
  if l e ∈ S ∨ r e ∈ S then w e else 0

@[simp] theorem project_none {S : Finset V} {x : V} : project S x = none ↔ x ∉ S := by
  by_cases h : x ∈ S <;> simp [project, h]

@[simp] theorem project_some {S : Finset V} {x : V} {y : ↥S} :
    project S x = some y ↔ x = (y : V) := by
  by_cases h : x ∈ S
  · simp [project, h, Subtype.ext_iff]
  · have ne : x ≠ (y : V) := fun eq => h (eq ▸ y.property)
    simp [project, h, ne]

theorem cross_none (l r : E → V) (S : Finset V) :
    cross (project S ∘ l) (project S ∘ r) {none} = cross l r S := by
  ext e
  simp only [mem_cross, mem_singleton, Function.comp_apply, project_none]
  tauto

theorem cross_some (l r : E → V) (S : Finset V) (v : ↥S) :
    cross (project S ∘ l) (project S ∘ r) {some v} = cross l r {v.val} := by
  ext e
  simp

theorem wt_keep (l r : E → V) (w : E → ℝ) (S : Finset V) (T : Finset (Option ↥S)) :
    wt (keep l r w S) (cross (project S ∘ l) (project S ∘ r) T) =
      wt w (cross (project S ∘ l) (project S ∘ r) T) := by
  apply sum_congr rfl
  intro e he
  rw [keep, ite_eq_left]
  by_contra! h
  apply mem_cross.mp he
  simp only [Function.comp_apply, project_none.mpr h.1, project_none.mpr h.2]

variable [Fintype V]

theorem cross_compl (l r : E → V) (S : Finset V) : cross l r Sᶜ = cross l r S := by
  ext e
  simp only [mem_cross, mem_compl]
  tauto

theorem Feasible.even (h : Feasible l r w) : Even (Fintype.card V) := by
  by_contra hn
  have odd : Odd (univ : Finset V).card := by
    rw [card_univ]
    exact Nat.not_even_iff_odd.mp hn
  have bad := h.cut univ odd
  simp [wt, cross] at bad
  exact (not_le_of_gt one_pos) bad

private theorem lift_cut (l r : E → V) (S : Finset V) (T : Finset (Option ↥S))
    (absent : none ∉ T) (odd : Odd T.card) :
    ∃ U : Finset V, Odd U.card ∧
      cross (project S ∘ l) (project S ∘ r) T = cross l r U := by
  let U := univ.filter fun x => project S x ∈ T
  have card : U.card = T.card := by
    apply card_bij (fun x _ => project S x)
    · exact fun _ hx => (mem_filter.mp hx).2
    · intro a ha b hb eq
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      have ina : a ∈ S := by
        by_contra na
        rw [project_none.mpr na] at ha'
        exact absent ha'
      have inb : b ∈ S := by
        by_contra nb
        rw [project_none.mpr nb] at hb'
        exact absent hb'
      simpa [project, ina, inb, Subtype.ext_iff] using eq
    · rintro (_ | b) hb
      · exact False.elim (absent hb)
      · exact ⟨b.val, mem_filter.mpr ⟨mem_univ _, by rwa [project_some.mpr (rfl : b.val = b.val)]⟩,
          project_some.mpr rfl⟩
  refine ⟨U, card.symm ▸ odd, ?_⟩
  ext e
  simp [U]

theorem Feasible.contract (h : Feasible l r w) (S : Finset V) (odd : Odd S.card)
    (tight : wt w (cross l r S) = 1) :
    Feasible (project S ∘ l) (project S ∘ r) (keep l r w S) := by
  constructor
  · intro e
    unfold keep
    split
    · exact h.nn e
    · exact le_rfl
  · intro e eq
    simp only [Function.comp_apply] at eq
    rw [keep]
    split
    next hit =>
      apply h.loop
      rcases hit with a | b
      · have z := eq.symm.trans ((project_some (y := ⟨l e, a⟩)).mpr rfl)
        exact (project_some.mp z).symm
      · exact project_some.mp (eq.trans ((project_some (y := ⟨r e, b⟩)).mpr rfl))
    · rfl
  · rintro (_ | v)
    · rw [wt_keep, cross_none, tight]
    · rw [wt_keep, cross_some, h.unit]
  · intro T ht
    rw [wt_keep]
    by_cases hit : none ∈ T
    · have oc : Odd Tᶜ.card := by
        rw [card_compl, Fintype.card_option, Fintype.card_coe, Nat.odd_iff]
        rw [Nat.odd_iff] at odd ht
        have := card_le_univ T
        rw [Fintype.card_option, Fintype.card_coe] at this
        omega
      obtain ⟨U, ou, eq⟩ := lift_cut l r S Tᶜ (by simpa using hit) oc
      rw [← cross_compl _ _ T, eq]
      exact h.cut U ou
    · obtain ⟨U, ou, eq⟩ := lift_cut l r S T hit ht
      rw [eq]
      exact h.cut U ou

end
end TotalColoring.Edmonds
