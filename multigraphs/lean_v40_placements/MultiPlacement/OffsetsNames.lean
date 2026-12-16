import MultiPlacement.EarlyNames
import MultiDivision.Signed
import MultiTransfer.Discrepancy

/-! Outside the ungrouped ordinary parts every surviving active
incidence has an original name. Coverage transfers one color at
a time, before taking the signed difference of the two shores. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical Walk
open scoped Classical
noncomputable section

variable {V E I J F L : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "H" => expanded C G Q
local notation "v" => orig C G N d
local notation "O" => Regions.ordinary C G N d

theorem off_part (i : I) (hi : i ∉ C.K ∨ P.opposite i ≠ i) :
    ∀ x ∈ P.part i, v x ∉ O := by
  intro x hx mem
  obtain ⟨j,hj,hx'⟩ := (Regions.orig_ordinary C G x).mp mem
  have eq := P.unique hx hx'
  subst j
  obtain ⟨inside,fixed⟩ := mem_filter.mp hj
  exact hi.elim (fun h => h inside) (fun h => h fixed)

variable (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (Y : Finset (Edge (activeGraph C G Q) (vertices C G N d) E))
    (sub : Y ⊆ reserved C G Q univ)
    {K : Graph V F} {M : K.Painting L}

include pads sub

set_option maxHeartbeats 480000 in
theorem off_star (x : V) (out : v x ∉ O) :
    (G.star (names C G Q Y) x).card = ((H).star Y (v x)).card := by
  rw [names,Graph.star,filter_map,card_map]
  apply card_bij (fun q _ => edge C G Q q)
  · intro q hq
    obtain ⟨a,b⟩ := mem_filter.mp hq
    exact (H).mem_star.mpr ⟨(mem_filter.mp a).2,(edge_inc C G Q x q).mpr b⟩
  · exact fun _ _ _ _ eq => (edge C G Q).injective eq
  · intro e he
    obtain ⟨q,rfl⟩ := (original C G Q _).mp (Contacts.off_base C G Q pads x out Y sub he)
    obtain ⟨a,b⟩ := (H).mem_star.mp he
    exact ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,
      (edge_inc C G Q x q).mp b⟩,rfl⟩

set_option maxHeartbeats 480000 in
theorem off_coverage (S : Finset V) (off : ∀ x ∈ S, v x ∉ O)
    (c : L) (hit : ∀ x, M.hit c x ↔ (G.star (names C G Q Y) x).Nonempty) :
    (M.coverage S c : ℝ) = hits (H) Y (S.map v) := by
  rw [Painting.coverage,hits,filter_map,card_map]
  apply congrArg (fun T : Finset V => (T.card : ℝ))
  refine filter_congr fun x hx => (hit x).trans ?_
  change _ ↔ ((H).star Y (v x)).Nonempty
  rw [← card_pos,← card_pos,off_star C G Q pads Y sub x (off x hx)]

set_option maxHeartbeats 480000 in
theorem offset_eq (i : I) (pair : P.opposite i ≠ i)
    (c : L) (hit : ∀ x, M.hit c x ↔ (G.star (names C G Q Y) x).Nonempty) :
    (M.offset (P.part i) (P.part (P.opposite i))
      (((P.part i).card:ℤ)-(P.part (P.opposite i)).card) c : ℝ) =
    Walk.discrepancy (H) Y ((P.part i).map v) ((P.part (P.opposite i)).map v) := by
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm pair
  simp only [Painting.offset,Int.cast_sub,Int.cast_natCast,Walk.discrepancy,card_map]
  rw [off_coverage C G Q pads Y sub _ (off_part C G i (.inr pair)) c hit,
    off_coverage C G Q pads Y sub _ (off_part C G _ (.inr other)) c hit]

end
end MultiTotal.Placement
