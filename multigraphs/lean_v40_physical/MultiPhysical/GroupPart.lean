import MultiPhysical.Group
import MultiPhysical.PartCount

/-! For a grouped part, count the surviving original names on its
projected shore. The embedding tests membership of each actual name
in the prescribed set of active edges, excluding all private pairs. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ δ η b : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    {X : Finset (Finset (B.Point (C.Aux G N d)))} {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N δ η b M D F)

local notation "K" => ground C G Q
local notation "T" => vertices C G N d
local notation "H" => activeGraph C G Q

theorem mask_iff (U : Finset ↥(G.activePad P C.K C.opp Q)) (e : ↥(surviving M D K)) :
    embed H T E h.family e ∈ select H T E U ↔
      e.val ∈ mask (cut M K) D (emptyPairs _ t) U := by
  let z := source (cut M K) D (emptyPairs _ t) e
  let a : ↥K := ⟨z.2.val,cut_le M K z.1 z.2.property⟩
  exact (mem_select H T U a).trans (mask_source (cut M K) D (emptyPairs _ t) U e).symm

theorem group_part (P₀ : PairedParts (B.Point (C.Aux G N d))) (i : J) (w : Bool) :
    PartCount (fun x : ↥T => B.project x.val) (surviving M D K)
      (embed H T E h.family) (coloring h.family K) P₀ (sides B N) d δ
      ((if w then C.L i else C.R i).map (orig C G N d)) (select H T E univ)
      (.grouped (B.shore (C.Aux G N d) i w).card) 0 := by
  refine ⟨B.shore (C.Aux G N d) i w,surviving M D K,?_,Subset.refl _,?_,
    fun no => False.elim no,le_rfl⟩
  · cases w
    · exact group_right B N i
    · exact group_left B N i
  · intro e
    have eq := mask_iff R h univ e
    rw [mask_univ] at eq
    exact eq

end
end MultiTotal.Physical
