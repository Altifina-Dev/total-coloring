import MultiEntry.Budget
import MultiEntry.Local
import MultiEntry.Union
import MultiEntry.Wall

/-! The induced estimate for a union of cells and an arbitrary
ordinary vertex set, on the reserve in one original copy. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

open Layers
variable [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (P : Plan G J p) (lab : (Bool × V) → V → Fin p → Bool)
    {W : Finset V} {s d k n j : ℕ} {z : ℝ} {U : Finset ((Bool × E) ⊕ V)}

local notation "H" => (graph G (pair V))
local notation "Q" => (plan P (pair V) (fun _ => False) lab)
local notation "A₀" => (copies Bool V (univ : Finset E))
local notation "A₁" => (active Bool (univ \ D) W)


open Factor TotalColoring.Split

def region (I : Finset J) (Y : Finset V) :=
  univ.filter (fun x => ∃ i ∈ I, P.cell x = some i) ∪ Y

theorem selected {N : ℕ} (h : Touch G D W s d) (dk : k ≤ d)
    (real : ∀ e, P.realEdge e) (good : (Q).Good A₁ U d k n z) (a : Bool)
    (zp : 0 < z) (np : 0 < n) (eq : n = N*s)
    (cap : 15+2*j*(a₁ p z+5)+(a₁ p z+5)+2*Plan.price p j z ≤ 2*err s)
    (I : Finset J) (few : I.card ≤ j) (Y : Finset V) (sub : Y ⊆ P.X)
    (size : (region P I Y).card ≤ n) :
    |mass (edgeSlice U a) (inSet G (region P I Y)) -
      (k:ℝ)/s*mass univ (inSet G (region P I Y))| ≤ 4*N*(s:ℝ)^((7:ℝ)/4) := by
  let L := univ.filter (fun x => ∃ i ∈ I, P.cell x = some i)
  have ys : Y.card ≤ n := (card_le_card (subset_union_right : Y ⊆ L ∪ Y)).trans size
  have ls : L.card ≤ n := (card_le_card (subset_union_left : L ⊆ L ∪ Y)).trans size
  have cost := union_error P univ (edgeSlice U a) (fun e _ => real e) (fun e _ => real e)
    I Y sub (low_bound P lab h dk good a Y sub ys) (reserve_into P lab h dk good a)
    (reserve_degree_error P lab h dk good a) (wall_bound P lab h dk zp good a I few ls)
  have pos := Plan.cost_pos p zp
  exact union_budget cost cap (by positivity) (Plan.price_pos p j zp).le h.le np eq few ys ls

end
end MultiTotal.Entry
