import MultiRegions.Base
import MultiGrouped.ExtractBounds
import MultiTotalNext.FirstCombined

/-! Each mixed core comes from one selected piece. Its two original
shores together have at most N d vertices. We allow another d vertices
on each shore for the simultaneous absorption. -/

namespace MultiTotal.Tests

open Finset Graph Graph.Selection Physical
open scoped Classical
noncomputable section

private theorem mixed_mem {V I J : Type} {P : TotalColoring.Host.Parts I V} (C : Grouping P J)
    (i : I) (hi : i ∈ C.K) (fixed : P.opposite i = i) : i ∈ (mixed C).K :=
  mem_filter.mpr ⟨hi,fixed⟩

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction d n N m α r a β γ)
    (L : X.later.Tests)

local notation "hostP" => X.later.hostParts L X.bound X.positive X.first
local notation "hostC" => X.grouping L
local notation "Z" => X.later.absorb L

theorem contacts (scale : 3*rate N n ≤ 100*r) :
    First.Contacts G.underlying d r ((Z).exterior G d) ((Z).targets G d X.A) :=
  (Z).contacts X.bound X.positive X.first (X.outside L) X.old (X.later.budget L) scale

theorem neighbor_kept (x : V) (hx : x ∈ (Z).exterior G d) (y : V)
    (_hy : y ∈ (Z).exterior G d) (adj : G.underlying.Adj x y) :
    ∃ e ∈ G.keptEdges hostP, G.Joins e x y := by
  obtain ⟨ne,e,ax,ay⟩ := adj
  have keep : e ∈ G.star (G.keptEdges hostP) x := by
    rw [G.kept_exterior hostP ((X.group_exterior L x).mpr hx)]
    exact G.mem_star.mpr ⟨mem_univ _,ax⟩
  refine ⟨e,(G.mem_star.mp keep).1,?_⟩
  unfold Inc at ax ay
  unfold Joins
  grind

private theorem later_head (i : Core hostC) :
    ∃ j : X.later.idx, (mixed hostC).head i = Sum.inr j := by
  cases h : (mixed hostC).head i with
  | inl s =>
    exact ((mixed hostC).free i (by rw [h]; exact mixed_mem hostC _ (X.group_first L s) rfl)).elim
  | inr j => exact ⟨j,rfl⟩

private theorem original_size (s : X.later.cores) : s.val.card ≤ N*d := by
  let p := X.later.data s
  rw [p.eq,card_map]
  refine le_trans (card_le_univ _) ?_
  rw [Fintype.card_coe]
  exact p.size

private theorem added_size (small : 2*rate N n ≤ 1) (j : X.later.idx) :
    ((Z).added G d j).card ≤ d := by
  have h := (Z).added_size X.bound X.positive (X.later.budget L) j
  exact Nat.cast_le (α := ℝ) |>.mp (h.trans (mul_le_of_le_one_left (Nat.cast_nonneg d) small))

private theorem enlarged_mem (j : X.later.idx) (x : V) (hx : x ∈ (Z).enlarged G d j) :
    x ∈ j.val.1.val ∨ x ∈ (Z).added G d j :=
  (mem_union.mp hx).imp_left fun a => X.later.part_sub j a

variable [DecidableEq V]

theorem incl (x : V) (hx : x ∈ (Z).exterior G d) :
    orig hostC G N d x ∈ live hostC G N d :=
  exterior_live hostC G N d x ((X.group_exterior L x).mpr hx)

private theorem body_bound (small : 2*rate N n ≤ 1) (i : Core hostC) :
    ((mixed hostC).body i).card ≤ (N+2)*d := by
  obtain ⟨j,hj⟩ := later_head X L i
  let additions := (Z).added G d
  have sub : (mixed hostC).body i ⊆ j.val.1.val ∪ (additions j ∪ additions (X.later.pair j)) := by
    intro x hx
    rw [Grouping.mem_body,hj] at hx
    change x ∈ (Z).enlarged G d j ∨ x ∈ (Z).enlarged G d (X.later.pair j) at hx
    rcases hx with h | h
    · rcases enlarged_mem X L j x h with old | new
      · exact mem_union_left _ old
      exact mem_union_right _ (mem_union_left _ new)
    · rcases enlarged_mem X L (X.later.pair j) x h with old | new
      · rw [X.later.pair_core] at old
        exact mem_union_left _ old
      exact mem_union_right _ (mem_union_right _ new)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.add_mul,two_mul]
  exact Nat.add_le_add (original_size X j.val.1)
    ((card_union_le _ _).trans (Nat.add_le_add (added_size X L small j)
      (added_size X L small (X.later.pair j))))

private theorem core_card {I J : Type} {P : TotalColoring.Host.Parts I V} (C : Grouping P J)
    (G : Graph V E) (N d : ℕ) (i : Core C) :
    (Regions.cores C G N d i).card = ((mixed C).body i).card := by
  rw [Regions.cores,Physical.union_eq,card_map]

theorem upper_of_rate (small : 2*rate N n ≤ 1) (i : Core hostC) :
    ((Regions.cores hostC G N d i).card:ℝ) ≤ ((N:ℝ)+2)*d := by
  rw [core_card]
  exact_mod_cast body_bound X L small i

theorem upper (c : Cutoffs N n) (i : Core hostC) :
    ((Regions.cores hostC G N d i).card:ℝ) ≤ ((N:ℝ)+2)*d :=
  upper_of_rate X L (by linarith only [c.scale,c.spread,c.width]) i

end
end MultiTotal.Tests
