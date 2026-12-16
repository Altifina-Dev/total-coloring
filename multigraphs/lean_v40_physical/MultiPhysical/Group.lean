import MultiPhysical.Inside
import MultiPhysical.Private
import MultiAccounting.Conclusion

/-! On grouped cores the retained coloring preserves both the
misses and the counts of actual names. Private pairs stay in one
ordinary block or cross the two shores of one paired block. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ δ η b : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J]

private def decision (B : Packing C G μ d θ) (U : Type) : DecidableEq (B.Point U) :=
  inferInstance

private theorem same_index {U E₀ : Type} [Fintype U] [DecidableEq E₀]
    {H : Graph (V ⊕ U) E₀} {A : Finset E₀} {S : Support C G H A d}
    (R : Setup B S p) [inst : DecidableEq (B.Point U)] {x y : B.Point U}
    (pair : Iteration.ValidPair R.frame x y) : B.ix x = B.ix y := by
  have eq : inst = decision B U := Subsingleton.elim _ _
  subst inst
  unfold decision at pair
  obtain ⟨_,j,hx,hy,_⟩ := pair
  rw [R.block,B.mem_block] at hx hy
  exact hx.trans hy.symm

variable {Q : G.PadGraphs C.pads N d} {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    {X : Finset (Finset (B.Point (C.Aux G N d)))} {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N δ η b M D F)

local notation "shore" => B.shore (C.Aux G N d)
local notation "K" => ground C G Q

include h in
theorem ordinary_pair (i : J) (fixed : P.opposite (C.head i) = C.head i)
    (c : Fin t) (x y : B.Point (C.Aux G N d)) (xy : (x,y) ∈ D c) :
    x ∈ shore i true ↔ y ∈ shore i true := by
  have empty := Accounting.ordinary_empty R i fixed
  rw [R.part_eq] at empty
  have full (z : B.Point (C.Aux G N d)) : z ∈ shore i true ↔ B.ix z = some i := by
    rw [B.mem_shore]
    refine ⟨And.left,fun hz => ⟨hz,?_⟩⟩
    cases side : B.side z with
    | true => rfl
    | false =>
      have mem := (B.mem_shore i false z).mpr ⟨hz,side⟩
      rw [empty] at mem
      exact (notMem_empty _ mem).elim
  rw [full,full,same_index R (h.family.pairs c x y xy)]

theorem ordinary_private (i : J) (fixed : P.opposite (C.head i) = C.head i) :
    ∀ e ∉ surviving M D K,
      (unionGraph h.family K).a e ∈ shore i true ↔ (unionGraph h.family K).b e ∈ shore i true :=
  private_same h.family K _ (ordinary_pair R h i fixed)

theorem paired_private (g : Accounting.Grouped B (C.support G Q reg) M D F b)
    (i : J) (paired : P.opposite (C.head i) ≠ C.head i) :
    GroupBalance.Across (unionGraph h.family K) (shore i true) (shore i false)
      (surviving M D K) := by
  refine private_across h.family K _ _ ?_
  intro c x y xy
  obtain ⟨l,r⟩ := (g.paired i paired).2.2.1 c x y xy
  exact ⟨l,r.symm⟩

theorem group_free (i : J) (w : Bool) :
    (∑ x ∈ shore i w, ((coloring h.family K).freeCount x : ℝ)) =
      misses ((C.support G Q reg).graph B) M D F (shore i w) :=
  same_free_sum h.family K _ (group_stays B Q i w) (group_away B N i w)

theorem group_hits (i : J) (w : Bool) :
    (∑ c, (GroupBalance.count (coloring h.family K) (shore i w) (surviving M D K) c : ℝ)) =
      hits ((C.support G Q reg).graph B) M (shore i w) := by
  rw [surviving,total_actual]
  refine sum_congr rfl fun c _ => sum_congr rfl fun x hx => ?_
  have eq : ((C.support G Q reg).graph B).star (cut M K c) x =
      ((C.support G Q reg).graph B).star (M c) x := by
    ext e
    rw [Graph.mem_star,Graph.mem_star,mem_cut]
    exact ⟨fun he => ⟨he.1.1,he.2⟩,
      fun he => ⟨⟨he.1,group_stays B Q (reg := reg) i w x hx e he.2⟩,he.2⟩⟩
  rw [eq]

end
end MultiTotal.Physical
