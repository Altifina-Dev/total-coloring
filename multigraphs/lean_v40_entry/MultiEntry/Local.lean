import MultiEntry.Readout
import MultiCopies.Counts

/-! Exact class and degree allowances for the reserve in one copy. -/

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

theorem reserve_regular (good : (Q).Good A₁ U d k n z) (a : Bool)
    (x : V) (hx : x ∈ P.X ∪ P.W) :
    (G.star (edgeSlice U a) x).card = k ∨ (G.star (edgeSlice U a) x).card = k-1 := by
  obtain ⟨le,ge⟩ := restrict_degree G U a x
  have eq := good.regular (a,x) (by simpa only [plan_X,plan_W] using mem_union.mp hx)
  omega

theorem reserve_class (h : Touch G D W s d) (dk : k ≤ d)
    (good : (Q).Good A₁ U d k n z) (a : Bool) (x : V) (hx : x ∈ P.X ∪ P.W) (i : Fin p) :
    |(P.cl (edgeSlice U a) x i:ℝ) - (k:ℝ)/s*P.cl univ x i| ≤ a₁ p z+5 := by
  have pre := good.classes (a,x) (by simpa only [plan_X,plan_W] using mem_union.mp hx) i
  have bound := h.readout dk good.sub (at_class Q (a,x) i) pre
  simpa only [plan_cl] using bound

theorem reserve_degree_error (h : Touch G D W s d) (dk : k ≤ d)
    (good : (Q).Good A₁ U d k n z) (a : Bool) (x : V) :
    |((G.star (edgeSlice U a) x).card:ℝ) - (k:ℝ)/s*G.deg x| ≤ a₁ p z+5 := by
  have bound := h.readout dk good.sub (at_degree H (a,x)) (good.degree (a,x))
  simpa only [star_copies,card_map,Graph.deg] using bound

theorem reserve_group (h : Touch G D W s d) (dk : k ≤ d)
    (good : (Q).Good A₁ U d k n z) (a : Bool) (x : V) (i : J) :
    |(P.count (edgeSlice U a) (.group x i):ℝ) - (k:ℝ)/s*P.count univ (.group x i)| ≤
      a₁ p z+5 := by
  have bound := h.readout dk good.sub (at_group Q (a,x) (a,i)) (good.cells _)
  simpa only [plan_group] using bound

theorem reserve_into (h : Touch G D W s d) (dk : k ≤ d)
    (good : (Q).Good A₁ U d k n z) (a : Bool) (x : V) (i : J) :
    |(P.count (edgeSlice U a) (.into x i):ℝ) - (k:ℝ)/s*P.count univ (.into x i)| ≤
      a₁ p z+5 := by
  have bound := h.readout dk good.sub (at_into Q (a,x) (a,i)) (good.cells _)
  simpa only [plan_into] using bound

end
end MultiTotal.Entry
