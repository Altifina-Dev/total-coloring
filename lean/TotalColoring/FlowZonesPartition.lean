import TotalColoring.Zones

/-! Partition disjoint sets into groups of at most m consecutive
indices. Each group can receive at most one surviving terminal of a
given color, so the whole set receives at most its number of groups. -/

namespace TotalColoring.Flow.Group

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] (K : Finset (Finset V)) (m : ℕ)

def rank (U : Finset V) (x : V) :=
  if h : x ∈ U then (U.equivFin ⟨x, h⟩).val else 0

def core (x : V) :=
  if h : ∃ U ∈ K, x ∈ U then h.choose else ∅

def group (x : V) :=
  (core K x).filter fun y => rank (core K x) y / m = rank (core K x) x / m

theorem cases_core (x : V) : core K x = ∅ ∨ core K x ∈ K ∧ x ∈ core K x := by
  unfold core
  split
  · rename_i h
    exact Or.inr h.choose_spec
  exact Or.inl rfl

theorem roots (x : V) : group K m x = ∅ ∨ x ∈ group K m x := by
  rcases cases_core K x with empty | ⟨_, hx⟩
  · exact Or.inl (by simp [group, empty])
  exact Or.inr (mem_filter.mpr ⟨hx, rfl⟩)

theorem subset (x : V) : group K m x ⊆ core K x := filter_subset _ _

theorem size (mp : 0 < m) (x : V) : (group K m x).card ≤ m := by
  let U := core K x
  refine le_trans (b := (range m).card) ?_ (card_range _).le
  refine card_le_card_of_injOn (fun y => rank U y % m)
    (fun y _ => mem_range.mpr (Nat.mod_lt _ mp)) ?_
  intro y hy z hz eq
  have quot : rank U y / m = rank U z / m :=
    (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
  have same : rank U y = rank U z := by
    calc
      _ = rank U y % m + m * (rank U y / m) := (Nat.mod_add_div _ _).symm
      _ = rank U z % m + m * (rank U z / m) := congrArg₂ (· + ·) eq (congrArg (m * ·) quot)
      _ = _ := Nat.mod_add_div _ _
  have first : y ∈ U := subset K m x hy
  have second : z ∈ U := subset K m x hz
  simp only [rank, dite_eq_left first, dite_eq_left second] at same
  exact congrArg Subtype.val (U.equivFin.injective (Fin.ext same))

variable (sep : (K : Set (Finset V)).PairwiseDisjoint id)
include sep

theorem core_eq {U : Finset V} (hu : U ∈ K) {x : V} (hx : x ∈ U) : core K x = U := by
  have h : ∃ T ∈ K, x ∈ T := ⟨U, hu, hx⟩
  rw [core, dite_eq_left h]
  exact by_contra fun ne => disjoint_left.mp (sep h.choose_spec.1 hu ne) h.choose_spec.2 hx

theorem same (x : V) (y : V) (hy : y ∈ group K m x) : group K m y = group K m x := by
  have mem := subset K m x hy
  rcases cases_core K x with empty | ⟨hit, _⟩
  · simp [empty] at mem
  unfold group
  rw [core_eq K sep hit mem, (mem_filter.mp hy).2]

theorem terminal_count {C : Type} [Fintype V] [Fintype C] [DecidableEq C] {n k : ℕ}
    (P : Trial V C n → Prop) (c : C) (mp : 0 < m) (U : Finset V) (hu : U ∈ K)
    (space : U.card ≤ k * m)
    (one : ∀ y, ((testsAt n c (endsIn (group K m y))).filter P).card ≤ 1) :
    ((testsAt n c (endsIn U)).filter P).card ≤ k := by
  let index (p : Trial V C n) := rank U p.2.2.1 / m
  refine le_trans (b := (range k).card) ?_ (card_range _).le
  refine card_le_card_of_injOn index ?_ ?_
  · intro p hp
    have hit : p.2.2.1 ∈ U := (mem_filter.mp (mem_filter.mp hp).1).2.2
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul mp).mpr
    rw [rank, dite_eq_left hit]
    exact (U.equivFin ⟨_, hit⟩).isLt.trans_le space
  intro p hp q hq eq
  have hit : p.2.2.1 ∈ U := (mem_filter.mp (mem_filter.mp hp).1).2.2
  have localMem (r : Trial V C n) (hr : r ∈ (testsAt n c (endsIn U)).filter P)
      (same : index r = index p) : r ∈ (testsAt n c (endsIn (group K m p.2.2.1))).filter P := by
    obtain ⟨hc, ok⟩ := mem_filter.mp hr
    obtain ⟨_, col, inside⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, col, ?_⟩, ok⟩
    change r.2.2.1 ∈ group K m p.2.2.1
    rw [group, core_eq K sep hu hit]
    exact mem_filter.mpr ⟨inside, same⟩
  exact card_le_one.mp (one p.2.2.1) p (localMem p hp rfl) q (localMem q hq eq.symm)

end
end TotalColoring.Flow.Group
