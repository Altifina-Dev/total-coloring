import TotalColoring.SlotsTightLoads

/-!
# Admissible permutations within a part

Two row bounds suffice for Hall's condition. Each slot is allowed at
least c times. Only a small exceptional set of groups may omit more
than c slots, and all groups omit at most r. For an exchange the
individual row and column of the assigned incidence give a sharper
count, with one further group reserved.
-/

namespace TotalColoring.Tight

open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def column (allow : X → X → Prop) (s : X) := univ.filter fun x => allow x s

def omitted (allow : X → X → Prop) (x : X) := univ.filter fun s => ¬allow x s

structure Room (allow : X → X → Prop) (c r : ℕ) : Prop where
  columns : ∀ s, c ≤ (column allow s).card
  rows : ∀ x, (omitted allow x).card ≤ r
  exceptional : (univ.filter fun x => c < (omitted allow x).card).card + r ≤ Fintype.card X

theorem Room.start {allow : X → X → Prop} {c r : ℕ} (h : Room allow c r) :
    (assignments allow).Nonempty := by
  let row := column allow
  have hall (T : Finset X) : T.card ≤ (T.biUnion row).card := by
    by_cases empty : T = ∅
    · simp [empty]
    by_cases small : T.card ≤ c
    · obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr empty
      exact (small.trans (h.columns s)).trans (card_le_card fun _ hx =>
        mem_biUnion.mpr ⟨s, hs, hx⟩)
    have miss (x) (out : x ∉ T.biUnion row) : T.card ≤ (omitted allow x).card := by
      apply card_le_card
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _, fun a =>
        out (mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, a⟩⟩)⟩
    by_cases middle : T.card ≤ r
    · have sub : (T.biUnion row)ᶜ ⊆ univ.filter fun x => c < (omitted allow x).card :=
        fun x hx => mem_filter.mpr ⟨mem_univ _, (not_le.mp small).trans_le
          (miss x (mem_compl.mp hx))⟩
      have count := card_le_card sub
      rw [card_compl] at count
      have := h.exceptional
      omega
    · have eq : T.biUnion row = univ := by
        apply eq_univ_of_forall
        exact fun x => Classical.byContradiction fun hx => middle ((miss x hx).trans (h.rows x))
      rw [eq, card_univ]
      exact card_le_univ _
  obtain ⟨f, inj, good⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩)
  refine ⟨e.symm, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro x
  have eq : f (e.symm x) = x := e.apply_symm_apply x
  have step := (mem_filter.mp (good (e.symm x))).2
  rw [eq] at step
  exact step

/-- A forbidden row incidence removes at most one exchange, by
injectivity of the assignment. -/
theorem options_bound (allow : X → X → Prop) (p : Equiv.Perm X) (x z : X) :
    (column allow (p x)).card ≤ (options allow p x z).card + (omitted allow x).card + 1 := by
  have sub : column allow (p x) ⊆
      insert z (options allow p x z ∪ (omitted allow x).image p.symm) := by
    intro y hy
    by_cases eq : y = z
    · exact mem_insert.mpr (.inl eq)
    by_cases h : allow x (p y)
    · exact mem_insert.mpr (.inr (mem_union_left _
        (mem_filter.mpr ⟨mem_univ _, eq, (mem_filter.mp hy).2, h⟩)))
    · exact mem_insert.mpr (.inr (mem_union_right _ (mem_image.mpr
        ⟨p y, mem_filter.mpr ⟨mem_univ _, h⟩, p.symm_apply_apply _⟩)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))

def Plenty (allow : X → X → Prop) (w : X → ℝ) : Prop :=
  ∀ x s, allow x s →
    1 ≤ w s * (((column allow s).card : ℝ) - (omitted allow x).card - 1)

theorem Plenty.many {allow : X → X → Prop} {w : X → ℝ} (h : Plenty allow w)
    (pos : ∀ s, 0 ≤ w s) (p : Equiv.Perm X) (hp : p ∈ assignments allow) (x z : X) :
    1 ≤ w (p x) * (options allow p x z).card := by
  have le : ((column allow (p x)).card : ℝ) ≤
      ((options allow p x z).card : ℝ) + (omitted allow x).card + 1 := by
    exact_mod_cast options_bound allow p x z
  exact (h x _ ((mem_filter.mp hp).2 x)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [le]) (pos _))

end
end TotalColoring.Tight
