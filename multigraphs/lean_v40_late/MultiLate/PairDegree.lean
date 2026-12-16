import MultiLate.Physical
import MultiLate.Virtual
import MultiLate.ContactChange
import MultiLate.Live
import MultiPath.Joint

/-! At an original vertex of a paired part, subtract the incidences
already colored on the boundary. The virtual correction to that
coverage cancels the virtual correction to the full degree. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

private theorem remainder_bound {V E I : Type} [Fintype E] [DecidableEq E] {G : Graph V E}
    {d m r : ℕ} {T Y : Fin r → Finset E} {parts : I → Finset V}
    (changes : SiteCounts G T Y parts m d) (old : ∀ c, G.Matching (T c))
    (thin : ∀ c, G.Matching (Y c)) (sep : Pairwise fun i j => Disjoint (Y i) (Y j))
    (v : V) {dv dr : ℝ} (degree : (G.deg v : ℝ) + dv = d)
    (colored : (r:ℝ) - dv + dr - 2*allowance d ≤ ∑ c, ((G.star (T c) v).card : ℝ)) :
    ((G.star (uncolored Y) v).card : ℝ) ≤
      (d:ℝ) - r - dr + 2*allowance d + (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2 := by
  have delta := (abs_le.mp (changes.color_total old thin v univ)).1
  have split := congrArg (Nat.cast : ℕ → ℝ) (star_uncolored_sum G sep univ v)
  simp only [inter_univ, Nat.cast_add, Nat.cast_sum] at delta split
  unfold Graph.deg at degree
  linarith only [colored, degree, delta, split]

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r h m : ℕ} {Q : G.PadGraphs P N d}
    {γ η u L : ℝ} {F R : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {e : ↥(active G P N d) → Option K} {T : Fin r → Finset (G.padHost P Q).EdgeType}
    {Y : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}

set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem Joint.pair_degree_raw (data : Joint G P Q (X) A B S e F R r h u γ η L T)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (host : ∀ v, (H).deg v = d)
    (changes : SiteCounts (H₀) (fun c => narrow (H) (X) (T c)) Y (testPart G P N d) m d)
    (thin : ∀ c, (H₀).Matching (Y c)) (sep : Pairwise fun i j => Disjoint (Y i) (Y j))
    {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) :
    (((H₀).star (uncolored Y) (original G P N d x)).card : ℝ) ≤
      (d:ℝ) - r - virtualCount G P Q R x +
        2*allowance d + (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2 := by
  obtain ⟨C,J,dec,avoid,safe,deg,U,matchU,dis,virt,miss,cl,tot,cnt,a,ok,back,names,tests⟩ := data
  refine remainder_bound changes (fun c => narrow_matching (H) (X) (back.matching c))
    thin sep _ (pair_active_degree G P Q pads host hi hx) ?_
  have paid := virtual_coverage G P Q C J U R matchU virt miss x
  have keep := congrArg (Nat.cast : ℕ → ℝ) (boundary_star_total G P Q C J U a dis x)
  simp only [Nat.cast_sum] at keep
  refine (paid.trans_eq keep.symm).trans (sum_le_sum fun c _ => ?_)
  rw [← back.physical_star names, narrow_star (H) (X) (back.inside c)]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ inter_subset_left))

end
end MultiTotal.Stage
