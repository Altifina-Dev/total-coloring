import MultiPhysical.Start

/-! The late graph uses the first summand of the expanded host.
All actual names lie there, and the reserve also uses just this summand. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    {d N r : ℕ} (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d)
    [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]

local notation "H" => expanded C G Q
local notation "T" => vertices C G N d
local notation "K" => ground C G Q

def left (Y : Fin r → Finset (H).EdgeType) : Finset (H).EdgeType :=
  reserved C G Q univ \ univ.biUnion Y

theorem allowed {W Z X U : Type} [Fintype W] [DecidableEq W]
    {p : ℕ} {D₀ : Graph W ↥(G.activePad P C.K C.opp Q)} {P₀ : Plan D₀ Z p}
    {A : Frame P₀ X} {L R : U → Finset W} {O S : Finset ↥(G.activePad P C.K C.opp Q)}
    {M : Fin r → Finset ↥(G.activePad P C.K C.opp Q)} {D F : Fin r → Finset (W × W)}
    (fam : Restriction.Family A L R S M D F)
    (Y : (unionGraph fam (K)).Painting (Fin r))
    {Y₂ : Fin r → Finset (H).EdgeType}
    (sub : ∀ c, Y₂ c ⊆ Expand.classes (surviving M D (K))
      (embed (activeGraph C G Q) (T) E fam) Y c ∪ reserved C G Q O) :
    ∀ c, Y₂ c ⊆ reserved C G Q univ := by
  intro c e he
  rcases mem_union.mp (sub c he) with h | h
  · obtain ⟨a,_,rfl⟩ := (Expand.mem_classes _ _ Y).mp h
    exact (mem_select (activeGraph C G Q) (T) univ _).mpr (mem_univ _)
  · exact select_mono (activeGraph C G Q) (T) (subset_univ O) h

end
end MultiTotal.Residual
