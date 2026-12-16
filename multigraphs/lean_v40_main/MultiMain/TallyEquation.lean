import MultiMain.Tally
import MultiMain.TallyHost
import MultiMain.OffsetTally
import MultiMain.StageTotals
import MultiMain.PortTally

/-! The exact identity of Section 7 after the last restriction.
A boundary incidence is a nonvirtual incidence at an original vertex.
The other nonvirtual incidences occur at ports, never at blanks. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] (U : Fin r → Finset (↥C ⊕ J.edgeSet))

local notation "H" => onHost G P Q C J
local notation "A" => G.padEmbed P N d

def usedBase (j : Fin r) := U j ∩ baseNames G P Q C J

def boundaryCount (i : I) (j : Fin r) :=
  ∑ x : ↥(P.part i), ((H).star (usedBase G P Q C J U j) (.inl x.val)).card

def auxCount (i : I) (j : Fin r) :=
  hits (H) (ports G P N d i) (usedBase G P Q C J U j)

theorem used_old (j : Fin r) :
    ∀ e ∈ usedBase G P Q C J U j, ∃ t : ↥C, e = Sum.inl t ∧ t.val.isLeft :=
  fun _ he => (base_mem G P Q C J).mp (mem_inter.mp he).2

theorem short_empty (i : I) (j : Fin r) :
    hits (H) (padSide (A) (i,false)) (usedBase G P Q C J U j) = 0 := by
  refine sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero
    ((base_degree G P Q C J _ (used_old G P Q C J U j) x).trans_eq ?_)
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
  rcases z with z | z
  · cases (mem_filter.mp hz).2
  · exact G.nonvirtual_short P i z

theorem long_split (i : I) (j : Fin r) :
    hits (H) (padSide (A) (i,true)) (usedBase G P Q C J U j) =
      boundaryCount G P Q C J U i j + auxCount G P Q C J U i j := by
  let w (x) := ((H).star (usedBase G P Q C J U j) x).card
  have eq : (∑ x ∈ padSide (A) (i,true), w x) =
      ∑ x : G.PadLong P N d i, w ((A) i (.inl x)) := by
    rw [padSide,sum_map,sum_filter,Fintype.sum_sum_type]
    simp
  have zero : (∑ z : G.PadBlank P N d i, w ((A) i (.inl (.inr (.inr z))))) = 0 := by
    refine sum_eq_zero fun z _ => Nat.eq_zero_of_le_zero
      ((base_degree G P Q C J _ (used_old G P Q C J U j) _).trans_eq ?_)
    exact G.nonvirtual_long P i (.inr (.inr z))
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,zero,add_zero] at eq
  have aux : auxCount G P Q C J U i j = ∑ p : G.PadPort P d i,
      w (.inr (.inl ⟨i,p⟩)) := sum_ports G P N d i w
  rw [aux]
  exact eq

theorem tally_identity (ready : Ready N d) (bounds : G.PadBounds P N d)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
       (side G P N d true) (side G P N d false) x y)
    (thin : ∀ j, (H).Matching (U j)) (i : I) :
    (∑ j, (boundaryCount G P Q C J U i j : ℝ)) +
      (∑ j, (auxCount G P Q C J U i j : ℝ)) =
      (r:ℝ) * G.padOffset P d i -
        (totalMiss G P (Round.missed (H) U) i true - totalMiss G P (Round.missed (H) U) i false) := by
  have eq := hits_balance (H) U thin (padSide (A) (i,true)) (padSide (A) (i,false))
    (baseNames G P Q C J) (fun j => virtual_opposite G P Q C J pads safe (U j) i)
    (short_empty G P Q C J U i)
  have cut := offset_sides G P ready bounds i
  have split (j) := long_split G P Q C J U i j
  unfold usedBase at split
  simp only [split,sum_add_distrib,cut] at eq
  have cast := congrArg (Nat.cast : ℕ → ℝ) eq
  push_cast at cast
  unfold totalMiss
  linarith only [cast]

end
end MultiTotal.Stage
