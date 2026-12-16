import MultiTransfer.Visits

/-! The parts tested for changes are the restrictions of the padded
blocks to the active graph. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d

def testPart (N d : ℕ) (i : I) :=
  visitClip (active G P N d) (padSet (G.padEmbed P N d) i)

theorem testPart_disjoint : Pairwise fun i j =>
    Disjoint (testPart G P N d i) (testPart G P N d j) := by
  intro i j ne
  refine disjoint_left.mpr ?_
  intro v hv hw
  have hi := (block_pad G P _ _).mp (mem_visitClip.mp hv)
  have hj := (block_pad G P _ _).mp (mem_visitClip.mp hw)
  exact ne (Option.some.inj (hi.symm.trans hj))

theorem testPart_size (host : ∀ x, (H).deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i)) (np : 0 < N) (i : I) :
    ((testPart G P N d i).card : ℝ) ≤ 4002*(N:ℝ)*d := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (visit_size G P Q host pads np _ (visit_union G P Q i))
  exact fun _ hx => mem_visitClip.mpr (mem_union_left _ (mem_visitClip.mp hx))

end
end MultiTotal.Stage
