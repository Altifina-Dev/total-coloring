import TotalColoring.SelectionMenuRows

/-!
# Recovering the two path choices

The closed neighbourhood of the centre meets each path in a unique
end. Those two ends determine the label of an unordered path pair up
to reversal. Only one orientation occurs in the menu.
-/

namespace TotalColoring.Selection.MenuData

open Finset

noncomputable section

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  (D : MenuData P V C)

def three (x y z : V) := D.graph.closed x ∪ D.graph.closed y ∪ D.graph.closed z

def four (x y z : V) (p : P) := D.three x y z ∪ D.graph.closed (D.other y p)

def menu (x : V) (c : C) (H : Finset (V × V)) : Menu (V × V) P where
  pairs := H
  first i := D.avoid i.1 c (D.three x i.1 i.2)
  second i p := D.avoid i.2 c (D.four x i.1 i.2 p)

/-- Both labels are actual neighbours and are available in the requested colour. -/
def labels (x : V) (c : C) :=
  nonedges D.graph.closed (((D.graph.closed x).erase x) \ D.missed c)

variable {x y z : V} {c : C} {p q : P} {H : Finset (V × V)}

theorem label_ends {i : V × V} (hi : i ∈ D.labels x c) :
    i.1 ∈ D.graph.closed x ∧ i.2 ∈ D.graph.closed x ∧ i.2 ∉ D.graph.closed i.1 ∧
    i.1 ∉ D.missed c ∧ i.2 ∉ D.missed c := by
  obtain ⟨hy, hz, h⟩ := mem_nonedges.mp hi
  obtain ⟨hy, hm⟩ := mem_sdiff.mp hy
  obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
  exact ⟨(mem_erase.mp hy).2, (mem_erase.mp hz).2, h, hm, hn⟩

theorem mem_choices {i : V × V} :
    ⟨i, p, q⟩ ∈ (D.menu x c H).choices ↔ i ∈ H ∧
      p ∈ D.avoid i.1 c (D.three x i.1 i.2) ∧
      q ∈ D.avoid i.2 c (D.four x i.1 i.2 p) := by
  simp only [Menu.choices, menu, mem_sigma]

def sole (x y : V) (p : P) : Prop :=
  y ∈ D.graph.closed x ∧ y ∈ D.graph.ends p ∧
    ∀ t ∈ D.graph.ends p, t ∈ D.graph.closed x → t = y

theorem sole_unique (hy : D.sole x y p) (hz : D.sole x z p) : y = z :=
  hz.2.2 _ hy.2.1 hy.1

theorem sole_of_avoid {S : Finset V} (hy : y ∈ D.graph.closed x)
    (hp : p ∈ D.avoid y c S) (hS : D.graph.closed x ⊆ S) : D.sole x y p := by
  obtain ⟨hr, ho⟩ := mem_filter.mp hp
  refine ⟨hy, (mem_filter.mp (mem_inter.mp hr).1).2, ?_⟩
  intro t ht hx
  rw [D.endpoints hr, mem_insert, mem_singleton] at ht
  rcases ht with h | h
  · exact h
  · exact (ho (h ▸ hS hx)).elim

theorem recover (hs : H ⊆ D.labels x c) {i : V × V}
    (h : ⟨i, p, q⟩ ∈ (D.menu x c H).choices) :
    i ∈ H ∧ D.sole x i.1 p ∧ D.sole x i.2 q := by
  obtain ⟨hi, hp, hq⟩ := D.mem_choices.mp h
  obtain ⟨hy, hz, _⟩ := D.label_ends (hs hi)
  exact ⟨hi, D.sole_of_avoid hy hp (fun _ ht => mem_union_left _ (mem_union_left _ ht)),
    D.sole_of_avoid hz hq
      (fun _ ht => mem_union_left _ (mem_union_left _ (mem_union_left _ ht)))⟩

theorem distinct (hs : H ⊆ D.labels x c) {i : V × V}
    (h : ⟨i, p, q⟩ ∈ (D.menu x c H).choices) : p ≠ q := by
  rintro rfl
  obtain ⟨hi, hy, hz⟩ := D.recover hs h
  have he := D.sole_unique hy hz
  have hr := D.refl i.1 (D.closed_sub x hy.1)
  exact (D.label_ends (hs hi)).2.2.1 (he ▸ hr : i.2 ∈ D.graph.closed i.1)

/-- The three exclusions for the first row and the fourth exclusion
for the second row separate every real end of the first path from
every end of the second. -/
theorem separated (hn : z ∉ D.graph.closed y)
    (hp : p ∈ D.avoid y c (D.three x y z))
    (hq : q ∈ D.avoid z c (D.four x y z p)) :
    q ∉ D.graph.testedAt D.real p := by
  obtain ⟨hp, hpo⟩ := mem_filter.mp hp
  obtain ⟨hq, hqo⟩ := mem_filter.mp hq
  have sep (t : V) (ht : t ∈ D.graph.ends p) (u : V) (hu : u ∈ D.graph.ends q) :
      u ∉ D.graph.closed t := by
    rw [D.endpoints hp, mem_insert, mem_singleton] at ht
    rw [D.endpoints hq, mem_insert, mem_singleton] at hu
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · exact hn
    · exact fun h => hqo (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    · exact fun h => hpo (mem_union_right _ (D.closed_symm h))
    · exact fun h => hqo (mem_union_right _ h)
  intro h
  obtain ⟨t, ht, hr, h⟩ := (D.graph.mem_tested D.real).mp h
  rcases h with hu | ⟨_, u, hn', hu⟩
  · exact sep t ht t hu (D.refl t hr)
  · exact sep t ht u hu hn'

theorem compatible (hs : H ⊆ D.labels x c) (w : Choice (V × V) P)
    (h : w ∈ (D.menu x c H).choices) :
    w.2.1 ≠ w.2.2 ∧ w.2.1 ∈ D.graph.nearby x c ∧ w.2.2 ∈ D.graph.nearby x c ∧
    w.2.2 ∉ (D.graph.tests D.real D.closedOn).tested w.2.1 := by
  obtain ⟨i, p, q⟩ := w
  obtain ⟨hi, hp, hq⟩ := D.mem_choices.mp h
  obtain ⟨hy, hz, hn, _⟩ := D.label_ends (hs hi)
  exact ⟨D.distinct hs h,
    (D.graph.nearby_rows x c p).mpr ⟨_, hy, (mem_filter.mp hp).1⟩,
    (D.graph.nearby_rows x c q).mpr ⟨_, hz, (mem_filter.mp hq).1⟩,
    D.separated hn hp hq⟩

theorem injective (hs : H ⊆ D.labels x c) (orient : ∀ i ∈ H, i.swap ∉ H) :
    Set.InjOn Choice.paths ((D.menu x c H).choices : Set (Choice (V × V) P)) := by
  rintro ⟨i, p, q⟩ h ⟨j, r, s⟩ k he
  obtain ⟨hi, hp, hq⟩ := D.recover hs h
  obtain ⟨hj, hr, hs'⟩ := D.recover hs k
  have hne := D.distinct hs h
  change ({p, q} : Finset P) = {r, s} at he
  have hp' : p ∈ ({r, s} : Finset P) := by rw [← he]; simp
  have hq' : q ∈ ({r, s} : Finset P) := by rw [← he]; simp
  simp only [mem_insert, mem_singleton] at hp' hq'
  rcases hp' with hpr | hps <;> rcases hq' with hqr | hqs
  · exact (hne (hpr.trans hqr.symm)).elim
  · subst r s
    have hij := Prod.ext (D.sole_unique hp hr) (D.sole_unique hq hs')
    subst j
    rfl
  · subst r s
    have hij : i.swap = j := Prod.ext (D.sole_unique hq hr) (D.sole_unique hp hs')
    exact (orient i hi (hij.symm ▸ hj)).elim
  · exact (hne (hps.trans hqs.symm)).elim

end

end TotalColoring.Selection.MenuData
