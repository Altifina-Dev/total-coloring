import MultiRecolor.Host
import MultiLate.ContactChange
import MultiLate.Physical

/-! Boundary incidences at original vertices, counted with physical
edge names. The estimates keep the contribution of the chosen paths
explicit until the last large-degree threshold. -/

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



def contacts (Y : Fin r → Finset (↥((H).inside (X)))) (i : I) (c : Fin r) : ℝ :=
  hits (H₀) ((P.part i).map (original G P N d))
    (Y c ∩ narrow (H) (X) (univ.filter fun e => Sum.isLeft e))

def pathError (d m : ℕ) : ℝ := (d:ℝ)^((7:ℝ)/8) + (2*(m:ℝ)+4)*(Real.log d)^2

def sumError (N d : ℕ) (γ : ℝ) : ℝ :=
  (14*(N:ℝ)+50000/γ)*d + ((N:ℝ)+2)*d*((d:ℝ)^((7:ℝ)/8) + (Real.log d)^2)

structure ContactBounds (Y : Fin r → Finset (↥((H).inside (X)))) (m : ℕ) (γ : ℝ) : Prop where
  ordinary : ∀ i, P.opposite i = i → ∀ c,
    contacts G P Q Y i c ≤ density G P d i*d + 3*10^8*(d:ℝ)^((1:ℝ)/3) + pathError d m
  paired : ∀ i, P.opposite i ≠ i → ∀ c,
    contacts G P Q Y i c ≤ 2 + density G P d i*(d:ℝ)^2/r + pathError d m
  total : ∀ i, |(∑ c, contacts G P Q Y i c) - r*density G P d i*d| ≤ sumError N d γ

variable {G P Q} {m : ℕ} {e : ↥(active G P N d) → Option K} {F₀ : Finset (G.padHost P Q).EdgeType}
    {T : Fin r → Finset (G.padHost P Q).EdgeType} {Y : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}

local notation "D₀" => narrow (H) (X) (univ.filter fun e => Sum.isLeft e)
local notation "Z" => fun c => narrow (H) (X) (T c)

set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem Joint.contact_bounds (data : Joint G P Q (X) A B S e F₀ R r h u γ η L T)
    (bounds : G.PadBounds P N d)
    (changes : SiteCounts (H₀) (Z) Y (testPart G P N d) m d)
    (new : ∀ c, (H₀).Matching (Y c)) :
    ContactBounds G P Q Y m γ := by
  obtain ⟨C,J,dec,avoid,safe,deg,U,matchU,dis,virt,miss,cl,tot,cnt,a,ok,back,names,tests⟩ := data
  have old := fun c => narrow_matching (H) (X) (back.matching c)
  have hitsEq (i c) :
      hits (H₀) ((P.part i).map (original G P N d)) (narrow (H) (X) (T c) ∩ (D₀)) =
      boundaryCount G P Q C J (paintClass a) i c := by
    rw [narrow_contact (H) (X) (back.inside c),map_original_part]
    exact back.physical_hits names i c
  have cost (i : I) (c : Fin r) : contacts G P Q Y i c ≤
      boundaryCount G P Q C J (paintClass a) i c + pathError d m := by
    have bd := (abs_le.mp (changes.contact old new (original_testPart G P N d i) (D₀) c)).2
    rw [hitsEq] at bd
    exact (sub_le_iff_le_add'.mp bd)
  constructor
  · intro i hi c
    exact (cost i c).trans (add_le_add_left (ok.ordinary i hi c) _)
  · intro i hi c
    exact (cost i c).trans (add_le_add_left (ok.paired.bound i hi c) _)
  · intro i
    have bd := changes.contact_total old new ((P.part i).map (original G P N d)) (D₀)
    simp only [hitsEq,card_map] at bd
    have same := congrArg (Nat.cast : ℕ → ℝ) (boundary_total G P Q C J U a dis i)
    simp only [Nat.cast_sum] at same
    rw [same] at bd
    have sz : ((P.part i).card : ℝ) ≤ ((N:ℝ)+2)*d := by exact_mod_cast bounds.size i
    refine (abs_sub_le _ (∑ c, (boundaryCount G P Q C J U i c : ℝ)) _).trans ?_
    rw [sumError, add_comm |(∑ c, contacts G P Q Y i c) - ∑ c, (boundaryCount G P Q C J U i c : ℝ)|]
    exact add_le_add (cnt.part i) (bd.trans (mul_le_mul_of_nonneg_right sz (by positivity)))

end
end MultiTotal.Stage
