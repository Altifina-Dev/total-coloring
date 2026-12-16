import MultiRecolor.Host
import MultiLate.After

/-! The discrepancy on a pair of active sides is exactly the signed
boundary count of the recoloring from the balance theorem. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}

variable {G P Q}

variable {e : ↥(active G P N d) → Option K} {F₀ : Finset (G.padHost P Q).EdgeType} {T : Fin r → Finset (G.padHost P Q).EdgeType}

set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
theorem Joint.before (data : Joint G P Q (X) A B S e F₀ R r h u γ η L T)
    (setting : ReserveSetting G P Q A B S θ η γ t k) (v : K) :
    Walk.Before (fun c : Fin r => Walk.discrepancy (H₀) (narrow (H) (X) (T c)) (A v) (B v)) d η := by
  obtain ⟨C,J,dec,avoid,safe,deg,U,matchU,dis,virt,miss,cl,tot,cnt,a,ok,back,names,tests⟩ := data
  obtain ⟨i,hi,ha,hb⟩ := setting.sides v
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm hi
  have hitA := congrArg Finset.card ha
  have hitB := congrArg Finset.card hb
  rw [card_map,card_map] at hitA hitB
  have eq : (fun c : Fin r => Walk.discrepancy (H₀) (narrow (H) (X) (T c)) (A v) (B v)) =
      signedCount G P Q C J (paintClass a) i := by
    funext c
    unfold Walk.discrepancy
    rw [narrow_hits (H) (X) (back.inside c), narrow_hits (H) (X) (back.inside c)]
    change Walk.hits (H) (T c) ((A v).map (put (X))) -
      Walk.hits (H) (T c) ((B v).map (put (X))) - _ = _
    rw [ha,hb,hitA,hitB,back.paired_hits setting.pads safe i hi c,
      back.paired_hits setting.pads safe _ other c]
    rfl
  rw [eq,Walk.Before,Fintype.card_fin]
  exact ok.paired.discrepancy i hi

end
end MultiTotal.Stage
