import MultiLate.Vertices
import MultiLate.Early
import MultiLate.Estimate
import MultiLate.ReserveChange
import MultiLate.PairReserve

/-! The estimates at the beginning of Section 11 apply to one family
of early matchings. The uncolored graph still includes every reserve
and boundary name outside those matchings. -/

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



structure Remaining (A B : K → Finset (↥(active G P N d))) (S : Finset (↥(active G P N d)))
    (R : Finset (H).EdgeType) (F : Finset E) (Y : Fin r → Finset (↥((H).inside (X))))
    (paint : ↥(X) → Option (Fin r)) (p : ℕ) (η κ δ : ℝ) : Prop where
  contacts : EarlyBounds G P Q Y η
  balance : ∀ i, After (fun c => discrepancy (H₀) (Y c) (A i) (B i)) d η
    (Walk.width (A i) (B i)) κ δ (10^8)
  keep : narrow (H) (X) (G.liftNames P Q F) ⊆ uncolored Y
  degree : ∀ v ∈ S, ((H₀).star (uncolored Y) v).card + r =
      d + (if paint v = none then 0 else 1)
  paired : ∀ i, P.opposite i ≠ i → ∀ x ∈ P.part i,
    (((H₀).star (uncolored Y) (original G P N d x)).card : ℝ) ≤ (p:ℝ) - p/10
  used : ∀ v, (((H₀).star (narrow (H) (X) R \ uncolored Y) v).card : ℝ) ≤
    3*(d:ℝ)^((7:ℝ)/8)
  survive : ∀ v, ∀ D ⊆ narrow (H) (X) R, (((H₀).star D v).card : ℝ) -
    3*(d:ℝ)^((7:ℝ)/8) ≤ ((H₀).star (uncolored Y ∩ D) v).card

variable {G P Q} {m p : ℕ} {e : ↥(active G P N d) → Option K}
    {T : Fin r → Finset (G.padHost P Q).EdgeType} {Y : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))} {κ δ : ℝ}

local notation "Z" => fun c => narrow (H) (X) (T c)

set_option maxHeartbeats 3200000 in
theorem Joint.reserves (data : Joint G P Q (X) A B S e (G.liftNames P Q F) R' r h u γ η L T)
    (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    (scale : LateScale d N m γ η t)
    (changes : SiteCounts (H₀) (Z) Y (testPart G P N d) m d)
    (new : ∀ a, (H₀).Matching (Y a)) (sep : Pairwise fun i j => Disjoint (Y i) (Y j)) :
    (∀ v, (((H₀).star (narrow (H) (X) R \ uncolored Y) v).card : ℝ) ≤
      3*(d:ℝ)^((7:ℝ)/8)) ∧
    ∀ v, ∀ D ⊆ narrow (H) (X) R, (((H₀).star D v).card : ℝ) -
      3*(d:ℝ)^((7:ℝ)/8) ≤ ((H₀).star (uncolored Y ∩ D) v).card := by
  obtain ⟨C,J,dec,avoid,safe,deg,U,matchU,dis,virt,miss,cl,tot,cnt,a,ok,back,names,tests⟩ := data
  have old := fun w => narrow_matching (H) (X) (back.matching w)
  have oldsep := narrow_pairwise (H) (X) back.separate
  have loss := narrow_reserve_cost (H) (X) T R R' _ back.avoid c.first.cost
  constructor
  · intro v
    refine (changes.reserve_used old new oldsep sep v _ (loss v (Subset.refl _))).trans ?_
    linarith only [scale.cost,scale.log]
  · intro v D sub
    refine le_trans ?_ (changes.reserve_lower old new oldsep sep v D (loss v sub))
    linarith only [scale.cost,scale.log]

end
end MultiTotal.Stage
