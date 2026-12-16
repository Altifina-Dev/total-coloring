import MultiPrepare.Sites
import MultiPrepare.Charge
import MultiPrepare.Preliminary

/-! All choices for the odd-degree preparation, including the two
kinds of regular-neighbor tests and the specified padding tests. -/

namespace MultiTotal.Graph.Setup

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

open Division Division.Frame

variable [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}

open Prepare TotalColoring.EvenHost
variable (R : Setup B S p) {N : ℕ}

variable [Fintype F] [DecidableRel G.underlying.Adj] {n m j l : ℕ}
    {α : ℕ → ℝ} {β γ r a b η z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}

set_option maxHeartbeats 600000 in
theorem repair (layout : R.frame.Layout Y L η θ) (v : R.frame.Values N j b η β)
    (s : Parameters μ N j R.frame.g b η θ z β γ)
    (q : StageScale p 2 μ N j d l R.frame.g b η θ z β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (dp : 2 ≤ d) (mult : G.mu ≤ μ) (hm : H.mu ≤ μ) (cs : CanSample N μ d)
    (Z : Finset (Finset (B.Point U))) (large : ∀ T ∈ Z, (T.card:ℝ) ≤ 2001*N*d)
    (load : ∀ x, (Z.filter fun T => x ∈ T).card ≤ 2*d) :
    ∃ M X D F' W, Repair (S.graph B) R.regularSet B.ix M X (R.neighborhoods ∪ Z) N μ d D F' W := by
  have sm : 8*θ ≤ 1 := (s.cap.le.trans (min_le_left _ _)).trans (by norm_num)
  have tests := R.tests reg hm sm dp s.np v.size
  have size := R.tests_small reg sm
  obtain ⟨M,_,X,sub,thin,miss,few⟩ :=
    Prepare.first layout v s q degree reg odd tests (fun T h => (size T h).2)
      (fun T h => (size T h).1)
  obtain ⟨sz,ld⟩ := R.sample_tests reg sm s.np Z large load
  obtain ⟨D,W,h⟩ := cs (S.graph B) R.regularSet X M (R.neighborhoods ∪ Z)
    sub (fun x hx => (miss x (sub hx)).mp hx) (R.bundle_le hm)
    (fun x => few _ (R.aux_mem x)) (fun x => mem_union_left _ (R.aux_mem x)) sz ld
  have small (i : J) : ((Prepare.across (S.graph B) X (B.block U i)).card:ℝ) ≤
      19.08*μ*d*error d := by
    have old := orig_bound B R.regularSet R.regular_iff S mult sub
      (fun y => few _ (R.old_mem y)) i (layout.up i)
    exact old
  obtain ⟨F',hf⟩ := allocate (S.graph B) R.regularSet B.ix (B.block U) B.mem_block
    Y.positive s.mp R.regular_deg (R.degree_le sm) sub small
  exact ⟨M,X,D,F',W,thin,sub,miss,h,hf⟩

end
end MultiTotal.Graph.Setup
