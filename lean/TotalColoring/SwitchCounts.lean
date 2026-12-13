import TotalColoring.SwitchClasses

/-! Count colour classes changed at a vertex and vertices changed in a
part. Each retained path is open, so the two counts inherit the test
bounds from a single good run. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] {n : ℕ}

theorem changed_colors (K : Trial V C n → Prop) (x : V) :
    (univ.filter fun c => changed K c x).card ≤
      (univ.filter fun q => K q ∧ x ∈ visits q).card := by
  let paths := univ.filter fun q => K q ∧ x ∈ visits q
  have sub : (univ.filter fun c => changed K c x) ⊆ paths.image Prod.fst := by
    intro c hc
    obtain ⟨q, hq, eq, visit⟩ := (mem_filter.mp hc).2
    exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hq, visit⟩, eq⟩
  exact (card_le_card sub).trans card_image_le

theorem changed_vertices (K : Trial V C n → Prop) (c : C) (Y : Finset V) :
    (Y.filter (changed K c)).card ≤
      (2 * n + 4) * (univ.filter fun q => K q ∧ q.1 = c ∧ ¬Disjoint (visits q) Y).card := by
  let paths := univ.filter fun q => K q ∧ q.1 = c ∧ ¬Disjoint (visits q) Y
  have sub : Y.filter (changed K c) ⊆ paths.biUnion visits := by
    intro x hx
    obtain ⟨hy, q, hq, eq, visit⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hq, eq,
      not_disjoint_iff.mpr ⟨x, visit, hy⟩⟩, visit⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  rw [mul_comm]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum (s := paths) (fun q _ => visits_card q)

variable {Z I J : Type} [DecidableEq Z] {R : ℕ} {W : VacancyData (Trial V C n) Z C R}
    {B : BitTable (Trial V C n) R} {K : Trial V C n → Run (Trial V C n) R → Prop}
    {A : I → Finset Z} {U : J → Finset (Trial V C n)} {k : J → ℕ}
    {z : Run (Trial V C n) R} (good : W.GoodRun B K A U k z)

include good in
theorem retained_card_lt (j : J) (E : Trial V C n → Prop) [DecidablePred E]
    (cover : ∀ q, K q z → E q → q ∈ U j) :
    (univ.filter fun q => K q z ∧ E q).card < k j := by
  refine lt_of_le_of_lt ?_ (good.loads j)
  unfold Schedule.openCount
  apply card_le_card
  intro q hq
  obtain ⟨_, kept, hit⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨cover q kept hit, (good.opened q kept).2⟩

include good in
theorem changed_colors_lt (j : J) (x : V) (cover : ∀ q, K q z → x ∈ visits q → q ∈ U j) :
    (univ.filter fun c => changed (fun q => K q z) c x).card < k j :=
  lt_of_le_of_lt (changed_colors (fun q => K q z) x)
    (retained_card_lt good j (fun q => x ∈ visits q) cover)

include good in
theorem changed_vertices_lt (j : J) (c : C) (Y : Finset V)
    (cover : ∀ q, K q z → q.1 = c → ¬Disjoint (visits q) Y → q ∈ U j) :
    (Y.filter (changed (fun q => K q z) c)).card < (2 * n + 4) * k j := by
  refine lt_of_le_of_lt (changed_vertices (fun q => K q z) c Y) ?_
  apply Nat.mul_lt_mul_of_pos_left _ (by omega)
  exact retained_card_lt good j (fun q => q.1 = c ∧ ¬Disjoint (visits q) Y)
    (fun q h hit => cover q h hit.1 hit.2)

end
end TotalColoring.Oriented.System
