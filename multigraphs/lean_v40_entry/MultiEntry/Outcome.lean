import MultiEntry.Begin
import MultiEntry.ReserveResult

/-! One choice of preliminary edits and first split. Both the
reserved and working sets keep the original edge names. -/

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


variable [DecidableRel G.underlying.Adj] {n m j : ℕ}
    {α : ℕ → ℝ} {β γ r a b η z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}

open Entry Layers

def Started (Z : Finset (Finset (B.Point U))) (N j : ℕ) (b η z t : ℝ)
    (Y : G.Extraction d n N m α r a β γ) (L : Y.later.Tests) : Prop :=
  ∃ D W d', R.Parity Z N D W d' ∧ ∃ (idx : B.Point U → Option (Fin p)), ∃ k M,
    let T := enlarge R.frame (Entry.pair (B.Point U)) idx
    let A' := Layers.active Bool (univ \ D) W
    T.Layout Y L η θ ∧ T.Legal A' ∧ T.Track A' d' j (2*b/3) (5/((d-1:ℕ):ℝ)) ∧
    FirstSplit T A' M d' k j (2*b/3) (5/((d-1:ℕ):ℝ)+t) z ∧
    ∀ c, Reserved R.frame (edgeSlice M c) k N j z

variable {l : ℕ} {t : ℝ}

set_option maxHeartbeats 600000 in
theorem reserve_start (layout : R.frame.Layout Y L η θ) (v : R.frame.Values N j b η β)
    (s : Parameters μ N j R.frame.g b η θ z β γ)
    (q : StageScale p 2 μ N j d l R.frame.g b η θ z β)
    (sc : FirstScale p μ j d b η θ z t)
    {Z : Finset (Finset (B.Point U))} (h : R.Prepared Z N) :
    R.Started Z N j b η z t Y L := by
  have small : 8*θ ≤ 1 := (s.cap.le.trans (min_le_left _ _)).trans (by norm_num)
  obtain ⟨D,W,d',par,idx,lay,legal,tr⟩ := R.begin_graph layout sc.positive small s.mp sc.big
    s.en j h (by linarith only [s.bn] : 0 ≤ 2*b/3) sc.budget
  let T := enlarge R.frame (Entry.pair (B.Point U)) idx
  have vt : T.Values N j b η β :=
    frame_values R.frame _ (fun _ => False) (artLab idx) ∅ v
  have start : d-1 ≤ d' := by have := par.touch.near; omega
  obtain ⟨k,M,split⟩ := divide_first T lay vt s q sc tr legal start par.touch.le par.even
  refine ⟨D,W,d',par,idx,k,M,lay,legal,tr,split,?_⟩
  have bound (i : J) : (((R.frame.layer R.frame.A R.frame.D).B i).card:ℝ) ≤
      numberBound μ d (2*η*d^2) θ := by
    rw [R.block]
    exact R.capacity layout sc.positive i
  exact reserve_result R.frame layout v s q sc rfl bound par.touch split

end
end MultiTotal.Graph.Setup
