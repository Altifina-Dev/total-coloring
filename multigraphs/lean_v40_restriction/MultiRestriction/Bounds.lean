import MultiRestriction.Data
import MultiRestriction.Costs
import MultiIteration.Regular
import MultiIteration.Shores
import MultiTransition.Cell

/-! Charges for the first doubling are paid only on the sampled
joining vertices. No such vertex represents a grouped core. -/

namespace MultiTotal.Restriction

open Finset Division Division.Frame Layers TotalColoring.Split Iteration Projection
open scoped Classical
noncomputable section

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    {t s : ℕ} {δ : ℝ} {M : Fin t → Finset E} {D F : Fin t → Finset (V × V)}
    {W : Finset V} {u : Finset V → ℝ} {a₀ : ℝ} [Fintype E]

structure Bounds (T : Frame P C) (L Z : I → Finset V) (H : Finset (Finset V))
    (W : Finset V) (N : ℕ) (δ η a₀ : ℝ)
    (M : Fin t → Finset E) (D F : Fin t → Finset (V × V)) : Prop where
  slots : ∀ x, added F x ≤ (T.D:ℝ)^((4:ℝ)/5)
  one : ∀ x ∈ P.X ∪ P.W, misses G M D F {x} ≤ (T.D:ℝ)^((4:ℝ)/5)
  tests : ∀ Y ∈ H, misses G M D F Y ≤ 4*(Y.card:ℝ)+(T.D:ℝ)^((4:ℝ)/5)
  large : ∀ Y ∈ H, ((W ∩ Y).card:ℝ) ≤ 2002*N*(T.D:ℝ)^((7:ℝ)/8) →
    misses G M D F Y ≤ (1100+4100/δ)*T.D
  near : ∀ Y ∈ H, Y.card ≤ T.D → ((W ∩ Y).card:ℝ) ≤ 2*(T.D:ℝ)^((7:ℝ)/8) →
    misses G M D F Y ≤ (100+100/δ)*T.D/N
  side : ∀ i, |misses G M D F (L i) - misses G M D F (Z i)| ≤
    2*η*T.D/δ+2*(T.D:ℝ)^((4:ℝ)/5)
  total : ∀ i, misses G M D F (part P i true) + misses G M D F (part P i false) ≤
    1.4*T.size i
  gap : ∀ i, (part P i false).Nonempty →
    |misses G M D F (part P i true) - misses G M D F (part P i false)| ≤ 5*a₀*T.D

variable (h : Trace T L Z w H A W N s (3*a₀) η δ M D F u)

include h

theorem Trace.upper (sz : T.n = N*T.D) (Y : Finset V) (hy : Y ∈ H) {e : ℝ}
    (cap : ((W ∩ Y).card:ℝ) ≤ e) :
    misses G M D F Y ≤ t*((Y.card:ℝ)/((N*T.D:ℕ):ℝ)) +
      regularCost T.D N T.μ t s Y.card δ + e := by
  have cmp := (abs_le.mp (h.tests.regular Y hy)).2
  rw [sz] at cmp
  exact sub_le_iff_le_add'.mp (le_trans (h.change Y).2 cap) |>.trans
    (add_le_add (sub_le_iff_le_add'.mp cmp) le_rfl)

theorem Trace.exact_group (reg : W ⊆ P.X ∪ P.W) (i : J) (v : Bool) :
    misses G M D F (part P i v) = u (part P i v) := by
  have dis : Disjoint W (part P i v) := by
    refine disjoint_left.mpr fun x hx hp => ?_
    obtain ⟨_,out,cell,_⟩ := mem_filter.mp hp
    exact Transition.reps_out T i x ((T.mem_B i x).mpr ⟨out,cell⟩) (reg hx)
  obtain ⟨lo,hi⟩ := h.change (part P i v)
  rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,Nat.cast_zero] at hi
  exact sub_eq_zero.mp (le_antisymm hi lo)

theorem Trace.bounds [DecidableEq E]
    (sz : T.n = N*T.D) (eps : T.ε = 1/Real.log T.D)
    (big : ∀ i, (T.D:ℝ)/(2*T.μ) ≤ T.size i)
    (c : Costs T.D N T.μ t s δ η a₀) (test : Regular P L Z H T.D N a)
    (shore : Shores T L Z w N) (small : ∀ i, w i ≤ η)
    (reg : W ⊆ P.X ∪ P.W)
    (left : ∀ i, ((W ∩ L i).card:ℝ) ≤ 2002*N*(T.D:ℝ)^((7:ℝ)/8))
    (right : ∀ i, ((W ∩ Z i).card:ℝ) ≤ 2002*N*(T.D:ℝ)^((7:ℝ)/8)) :
    Bounds T L Z H W N δ η a₀ M D F := by
  have part_bounds (i : J) := c.group _ (big i) _ _
    ((h.tests.total i).trans c.prices.total)
  have cap (Y : Finset V) : ((W ∩ Y).card:ℝ) ≤ Y.card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  refine ⟨fun x => (h.slots x).trans c.prices.slots,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have le := h.upper sz _ (test.one x hx) (cap _)
    rw [card_singleton,Nat.cast_one] at le
    exact le.trans c.single
  · intro Y hy
    exact (h.upper sz Y hy (cap Y)).trans (c.prices.regular _)
  · intro Y hy cost
    exact (h.upper sz Y hy cost).trans (c.prices.large _ (test.sets Y hy).2)
  · intro Y hy few cost
    exact (h.upper sz Y hy cost).trans (c.prices.small _ few)
  · intro i
    have dev := (h.tests.side i).trans (c.prices.side _)
    rw [sz] at dev
    obtain ⟨l,u⟩ := h.change (L i)
    obtain ⟨r,v⟩ := h.change (Z i)
    exact c.shore _ _ (shore.order i) _ (small i) (shore.offset i) _ _ _ _ dev l
      (u.trans (left i)) r (v.trans (right i))
  · intro i
    rw [h.exact_group reg,h.exact_group reg]
    exact (part_bounds i).1
  · intro i ne
    rw [h.exact_group reg,h.exact_group reg]
    apply (part_bounds i).2
    rw [← eps]
    exact (h.tests.gap i ne).trans (add_le_add le_rfl c.prices.total)

end
end MultiTotal.Restriction
