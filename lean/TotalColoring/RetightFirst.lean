import TotalColoring.RetightData
import TotalColoring.RetainImage
import TotalColoring.SlotsTightPlan

/-! Each first-family piece keeps its induced graph. Its index is fixed
by reversal, so it receives the sharper boundary estimate. -/

namespace TotalColoring

open Finset Extraction Host
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}

variable {a : CoreAllowances}
    (data : Prepared G d a.μ w L r ε σ α K J A P parts)
    (paint : data.f.family.Painted G d (exteriorSet G d a.μ A P parts)
      (tightFamily G d a.μ ε A P parts) (a.μ/4))
    (reg : G.IsRegularOfDegree d) (scale : RetightScale a w ε d)

include paint reg scale in
theorem Prepared.retight_first (S : ↥A) (R : Retained G S.val S.val) :
    Nonempty (R.C.First paint.paint S.val w) := by
  let i : PairFamily.Index (sides A data.q) := ⟨.inl S,(S.val,S.val),Or.inl rfl⟩
  have mapped : univ.map R.C.inclusion.toEmbedding = data.f.family.part i := by
    rw [← R.left_univ rfl]
    exact R.left
  have load : (data.f.family.load G i : ℝ) ≤ 100*w*d^2 := by
    rw [data.f.family.retight_load G reg]
    exact (data.data.pack.first.core S.val S.property).cut
  exact ⟨⟨R.ordinary rfl,R.equiv rfl,R.maps rfl,fun c =>
    scale.ordinary load (paint.ordinary R.C univ i mapped rfl c)⟩⟩

include paint in
theorem Prepared.retight_old (S : ↥A) (c : Fin (d+2)) :
    ((S.val.filter fun v => paint.paint.adjacentColor v c).card : ℝ) ≤
      (1 - (a.μ/4)/2)*d :=
  paint.old S.val (mem_union_left _ S.property) c

end
end TotalColoring
