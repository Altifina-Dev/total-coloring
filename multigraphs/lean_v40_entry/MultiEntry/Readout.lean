import MultiEntry.Estimate
import MultiEntry.Touch
import MultiEntry.Restrict

/-! Any local count after restricting the reserved factor to its
original copy. The preliminary step, split and restriction together
cost at most the split error plus five. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

open Layers
variable [Fintype E] [DecidableEq E] [DecidableEq V]
    {W : Finset V} {s d k : ℕ} {U : Finset ((Bool × E) ⊕ V)}
    {t : ℝ} {a : Bool} {x : V}

local notation "H" => (graph G (pair V))
local notation "A₀" => (copies Bool V (univ : Finset E))
local notation "A₁" => (active Bool (univ \ D) W)
local notation "A₂" => (copies Bool V (edgeSlice U a))

theorem Touch.readout (h : Touch G D W s d) (dk : k ≤ d)
    (sub : U ⊆ A₁) {f : Finset ((Bool × E) ⊕ V) → ℕ}
    (loc : AtVertex H (a,x) f)
    (split : |(f U:ℝ) - (k:ℝ)/d*(f A₁:ℝ)| ≤ t) :
    |(f A₂:ℝ) - (k:ℝ)/s*(f A₀:ℝ)| ≤ t+5 := by
  have cap : f A₀ ≤ s := by
    refine (loc.bound _).trans ?_
    rw [star_copies,card_map]
    exact h.bound x
  have prep := loc.change (pair_removed D W) (pair_added D W)
  refine absolute_error h.positive dk h.le h.near (Nat.cast_nonneg _) (Nat.cast_le.mpr cap)
    prep ?_ split
  rw [active_degree,pair_star]
  have budget := h.edits x
  by_cases hw : x ∈ W
  · rw [ite_eq_left hw] at budget ⊢
    obtain ⟨le,ge⟩ := restrict_count G U a x loc
    have low : (f A₂:ℝ) ≤ f U := Nat.cast_le.mpr le
    have high : (f U:ℝ) ≤ f A₂ + (1:ℝ) := by exact_mod_cast ge
    have c : (G.star D x).card ≤ 2 := by omega
    rw [abs_of_nonpos (sub_nonpos.mpr low),Nat.cast_add,Nat.cast_one]
    have c' : ((G.star D x).card:ℝ) ≤ 2 := by exact_mod_cast c
    linarith only [high,c']
  · have no : Sum.inr x ∉ U := fun hit => hw ((inr_mem_active Bool _ _ _).mp (sub hit))
    rw [restrict_count_exact G U a x loc no,sub_self,abs_zero,zero_add,ite_eq_right hw,add_zero]
    rw [ite_eq_right hw,add_zero] at budget
    exact_mod_cast budget

end
end MultiTotal.Entry
