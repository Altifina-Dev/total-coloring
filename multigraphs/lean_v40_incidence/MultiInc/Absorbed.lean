import MultiSurvive.Small
import MultiTrade.Supply

/-! Only the absorbed vertices need to be removed from the first
side of a dominated core. At every original vertex the initial
degree already bounds the number of late colors seen. -/

namespace MultiTotal.Graph.Extraction

open Finset TotalColoring.Host Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    (X : G.Extraction D n N J α r a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first

theorem few_absorbed (reg : ∀ x, G.deg x = D) (np : 3 ≤ N)
    (i : ↥X.A ⊕ X.later.idx) (hi : X.smallPart c i) :
    ∃ U : Finset V, (U.card:ℝ) ≤ 3*rate N n*D ∧
      ∀ x ∈ (P).part i, x ∉ U → ((G.star (G.keptEdges (P)) x).card:ℝ) ≤ 3*rate N n*D := by
  rcases i with t|i
  · exact False.elim hi
  have added : (((Z).added G D i).card:ℝ) ≤ 2*rate N n*D :=
    (Z).added_size X.bound X.positive (X.later.budget (T)) i
  have nn : 0 ≤ rate N n := by unfold rate; positivity
  have dn := Nat.cast_nonneg (α := ℝ) D
  refine ⟨(Z).added G D i,by linarith only [added,mul_nonneg nn dn],?_⟩
  intro x hx out
  have enlarged : x ∈ (Z).enlarged G D i := hx
  have old := (mem_union.mp enlarged).resolve_right out
  have deg : (1 - 1/(n:ℝ))*D ≤ G.edgeTo ((Z).enlarged G D ((Z).paired i)) x :=
    (X.later.initial_degree i x old).trans (G.edgeTo_mono ((Z).old_sub G D _) x)
  rw [(Z).retained_degree X.bound X.positive enlarged] at deg
  rw [G.kept_missing (P) reg hx,
    (Z).hostParts_later X.bound X.positive X.first (X.later.host_away (T)) i]
  have low : 1/(n:ℝ) ≤ rate N n := le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (show 1 ≤ N by omega))
  linarith only [deg,mul_le_mul_of_nonneg_right low dn,mul_nonneg nn dn]

end
end MultiTotal.Graph.Extraction

namespace MultiTotal.Trade

open Finset
open scoped Classical
noncomputable section

variable {V E C L : Type} [Fintype C] [Fintype L] {G : Graph V E}

theorem late_hits {R : Finset E} (M : (G.spanning R).Painting (C ⊕ L)) (x : V) :
    ((late C L).filter (fun c => M.hit c x)).card ≤ (G.star R x).card := by
  rw [← G.spanning_deg,← M.hit_card]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

end
end MultiTotal.Trade
