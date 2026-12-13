import TotalColoring.SelectionMenuPairs
import TotalColoring.SelectionVacancyInduction

/-!
# Admissible path rows at a nonadjacent neighbour pair

Start with the full family of weighted paths. Give weight zero to paths
whose ends meet in a closed neighbourhood. The construction below then
keeps only paths with their opposite end outside three or four closed
neighbourhoods. Their weights are unchanged by this convention.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]

/-- At an incident vertex, read the opposite endpoint. -/
def oppositeEnd (a b : P → V) (y : V) (p : P) := if a p = y then b p else a p

/-- Inputs for the high-degree alternative. A private leaf lies outside
`real`. The bound on a matrix entry is needed only for a pair of real
vertices, even when some paths have leaves. -/
structure MenuData (P V C : Type*) [Fintype P] [DecidableEq P] [DecidableEq V]
    [DecidableEq C] where
  graph : Incidence P V C
  real : Finset V
  closedOn : graph.closedOn real
  refl : ∀ x ∈ real, x ∈ graph.closed x
  leaves : ∀ x ∉ real, graph.closed x = ∅
  a : P → V
  b : P → V
  ends : ∀ p, graph.ends p = {a p, b p}
  degree : ℝ
  beta : ℝ
  tau : ℝ
  tau₁ : ℝ
  missed : C → Finset V
  missBound : ℝ
  full : P → ℝ
  degree_ge : 5 ≤ degree
  size : ∀ x, ((graph.closed x).card : ℝ) ≤ degree + 1
  nonneg : ∀ p, 0 ≤ full p
  upper : ∀ x c, ∑ p ∈ graph.row x c, full p ≤ 1
  lower : ∀ x ∈ real, ∀ c, x ∉ missed c → 1 - tau ≤ ∑ p ∈ graph.row x c, full p
  entry : ∀ x ∈ real, ∀ w ∈ real, ∀ c,
    ∑ p ∈ (graph.row x c).filter (fun p => oppositeEnd a b x p = w), full p ≤
      tau₁ / degree
  tau₁_nonneg : 0 ≤ tau₁
  row_loss : tau + 5 * tau₁ ≤ 1 / 2
  pair_loss : 2 * missBound * degree ≤ beta * degree ^ 2 / 4 - beta * degree ^ 2 / 10
  dense : ∀ x ∈ real, (1 - beta / 100) * degree ≤ ((graph.closed x).erase x).card →
    beta * degree ^ 2 / 4 ≤ (nonedges graph.closed ((graph.closed x).erase x)).card ∧
    ∀ c, ((((graph.closed x).erase x) ∩ missed c).card : ℝ) ≤ missBound

namespace MenuData

variable (D : MenuData P V C)

/-- Retain the original path type with zero rates for excluded paths. -/
def weight (p : P) := if D.b p ∈ D.graph.closed (D.a p) then 0 else D.full p

theorem closed_sub (x : V) : D.graph.closed x ⊆ D.real := by
  by_cases h : x ∈ D.real
  · exact fun y hy => (D.closedOn _ h y hy).1
  · rw [D.leaves x h]
    exact empty_subset _

theorem closed_symm {x y : V} (h : y ∈ D.graph.closed x) : x ∈ D.graph.closed y := by
  by_cases hx : x ∈ D.real
  · exact (D.closedOn _ hx y h).2
  · rw [D.leaves x hx] at h
    exact (notMem_empty _ h).elim

theorem weight_bound (p : P) : 0 ≤ D.weight p ∧ D.weight p ≤ D.full p := by
  unfold weight
  split
  · exact ⟨le_rfl, D.nonneg p⟩
  · exact ⟨D.nonneg p, le_rfl⟩

theorem weights (p : P) : 0 ≤ D.weight p ∧ D.weight p ≤ 1 := by
  have hp : p ∈ D.graph.row (D.a p) (D.graph.colour p) := by
    simp [Incidence.row, Incidence.incident, Incidence.family, D.ends]
  exact ⟨(D.weight_bound p).1, (D.weight_bound p).2.trans
    ((single_le_sum (f := D.full) (fun q _ => D.nonneg q) hp).trans (D.upper _ _))⟩

theorem rows (x : V) (c : C) : ∑ p ∈ D.graph.row x c, D.weight p ≤ 1 :=
  (sum_le_sum (fun p _ => (D.weight_bound p).2)).trans (D.upper x c)

def other (x : V) (p : P) := oppositeEnd D.a D.b x p

def avoid (x : V) (c : C) (S : Finset V) :=
  (D.graph.row x c).filter (fun p => D.other x p ∉ S)

theorem endpoints {x : V} {c : C} {p : P} (hp : p ∈ D.graph.row x c) :
    D.graph.ends p = {x, D.other x p} := by
  have hx : x ∈ D.graph.ends p := (mem_filter.mp (mem_inter.mp hp).1).2
  rw [D.ends] at hx ⊢
  simp only [mem_insert, mem_singleton] at hx
  by_cases ha : D.a p = x
  · simp [other, oppositeEnd, ha]
  · have hb := hx.resolve_left (Ne.symm ha)
    rw [other, oppositeEnd, ite_eq_right ha, hb, pair_comm]

theorem retained {x : V} {c : C} {p : P} (hp : p ∈ D.graph.row x c)
    (h : D.other x p ∉ D.graph.closed x) : D.weight p = D.full p := by
  unfold weight
  apply ite_eq_right
  intro hadj
  apply h
  by_cases ha : D.a p = x
  · rw [other, oppositeEnd, ite_eq_left ha, ← ha]
    exact hadj
  · have hx : x ∈ D.graph.ends p := (mem_filter.mp (mem_inter.mp hp).1).2
    rw [D.ends] at hx
    simp only [mem_insert, mem_singleton] at hx
    rw [other, oppositeEnd, ite_eq_right ha, hx.resolve_left (Ne.symm ha)]
    exact D.closed_symm hadj

theorem avoid_mass {x : V} (hx : x ∈ D.real) {c : C} (hc : x ∉ D.missed c)
    {S : Finset V} (hS : S ⊆ D.real) (hself : D.graph.closed x ⊆ S)
    (hsize : (S.card : ℝ) ≤ 4 * (D.degree + 1)) :
    1 / 2 ≤ ∑ p ∈ D.avoid x c S, D.weight p := by
  have heq : ∑ p ∈ D.avoid x c S, D.weight p = ∑ p ∈ D.avoid x c S, D.full p := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hr, h⟩ := mem_filter.mp hp
    exact D.retained hr (fun h' => h (hself h'))
  rw [heq]
  refine admissible_row (D.graph.row x c) _ S
    (fun w => (D.graph.row x c).filter (fun p => D.other x p = w))
    _ D.nonneg (by linarith only [D.degree_ge]) D.tau₁_nonneg D.row_loss hsize
    (D.lower x hx c hc) (filter_subset _ _) ?_ (fun w hw => D.entry x hx w (hS hw) c)
  intro p hp
  obtain ⟨hr, hn⟩ := mem_sdiff.mp hp
  have he : D.other x p ∈ S := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hr, h⟩)
  exact ⟨D.other x p, he, mem_filter.mpr ⟨hr, rfl⟩⟩

end MenuData

end

end TotalColoring.Selection
