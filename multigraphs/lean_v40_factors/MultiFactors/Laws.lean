import MultiFactors.Base
import MultiFactors.Compare
import MultiFactors.Saved
import MultiFactors.Padding
import MultiDistribution.Theorem

/-! Supply the hypotheses of Lemma 14.4 from the fixed host, its
original comparison estimates and the tracked counts. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer Factor
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {F : Finset E} {k : ℕ}


variable [Fintype E] {T} {j : ℕ} {b η : ℝ}

theorem Track.copy_valid (h : T.Track F k j b T.ε) (o : T.Ground j b η)
    (legal : T.Legal F) (kp : 0 < k) : (T.copies F k).Valid := by
  refine h.copies kp o.dp o.en (by linarith only [o.room]) o.loss (o.dp.trans_le o.dn)
    o.same (fun e he => (legal.tags e he).mp) o.pad o.ends o.large o.sparse ?_ ?_
  · intro x hx
    obtain ⟨i,hi,ok⟩ := legal.virt x hx
    exact ⟨i,hi,ok F (Subset.refl _)⟩
  · intro x hx
    obtain ⟨i,hi,ok⟩ := legal.art x hx
    exact ⟨i,hi,ok F (Subset.refl _)⟩

variable [Fintype J] [Fintype C] [DecidableEq C]

theorem Track.law (h : T.Track F k j b T.ε) (o : T.Ground j b η)
    (original : T.Original) (legal : T.Legal F) (kp : 0 < k)
    (rate : (T.μ:ℝ) ≤ T.g*k) (fits : (T.budget F k).Fits) :
    (T.layer F k).Base ∧ Nonempty (T.layer F k).Law := by
  have base := h.base o legal kp rate
  exact ⟨base,lemma_14_4 base (h.copy_valid o legal kp)
    (h.cells kp o.mp o.dp o.pad o.regular o.mult o.home o.quant)
    fits (h.comparison o legal original)⟩

theorem Ground.start (o : T.Ground j b η) (original : T.Original)
    (legal : T.Legal T.A) (rate : (T.μ:ℝ) ≤ T.g*T.D) (fits : (T.budget T.A T.D).Fits) :
    (T.layer T.A T.D).Base ∧ Nonempty (T.layer T.A T.D).Law :=
  (T.initial (fun x hx => o.regular x (mem_union.mpr hx)) j o.bn o.en).law
    o original legal o.dp rate fits

end
end MultiTotal.Division.Frame
