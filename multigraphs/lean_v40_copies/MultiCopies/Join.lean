import MultiCopies.Gate
import MultiCopies.Artificial
import MultiCopies.Vertical
import MultiCopies.Layout

/-! A legal working graph in several copies, with a choice of
cross-copy names. The same index continues to count artificial
names in all subsequent restrictions of the active set. -/

namespace MultiTotal.Layers

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E F K J C U B : Type} {G : Graph V E} {p : ℕ} [Fintype K]
    {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F)
    [Fintype V] [DecidableEq V] [DecidableEq K] [DecidableEq E] [DecidableEq F] [Fintype F]

variable {A : Graph U B} [Fintype U] [Fintype B] [DecidableRel A.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : A.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E]

def enlarge (idx : V → Option (Fin p)) := frame T H (fun _ => False) (artLab idx) ∅

theorem enlarge_layout (h : T.Layout Y L η θ) (mp : 0 < T.μ) (idx : V → Option (Fin p)) :
    (enlarge T H idx).Layout Y L η θ :=
  frame_layout T H _ _ _ h mp (by simp)

theorem enlarge_legal (h : T.Layout Y L η θ) (mp : 0 < T.μ)
    {S : Finset E} (legal : T.Legal S) :
    ∃ idx : V → Option (Fin p), ∀ B : Finset F,
      (∀ f ∈ B, (H.a f).1 ≠ (H.b f).1) → (∀ x y, (H.bundle x y ∩ B).card ≤ T.μ) →
      (enlarge T H idx).Legal (active K S B) := by
  obtain ⟨idx,art⟩ := artificial_index T legal
  let R := enlarge T H idx
  let Q := plan P H (fun _ => False) (artLab idx)
  have old : R.Legal (copies K F S) := legal_copies T H _ _ _ legal
  have layout := enlarge_layout T H h mp idx
  have hn := virtual_pos R layout mp
  have point (x : K × V) (hx : x ∈ Q.X ∪ Q.W) : x.2 ∈ P.X ∪ P.W := by
    rcases x with ⟨k,x⟩
    simpa only [Q,mem_union,plan_X,plan_W] using hx
  refine ⟨idx,?_⟩
  intro B cross hm
  rw [active_eq]
  refine legal_add R old hn ?_ ?_ layout.pad (fun x => idx x.2)
    (carry_index T H _ _ _ idx art) ?_
  · rintro (z | f) hf
    · exact (inl_notMem_vertical B z hf).elim
    refine ⟨id,?_,fun eq => cross f ((inr_mem_vertical E K B f).mp hf) (congrArg (Prod.fst : K × C → K) eq)⟩
    simp [R,enlarge,frame]
  · intro x hx y hy
    rw [← active_eq]
    exact active_mult G H S B (P.X ∪ P.W) T.μ legal.mult cross hm x
      (point x hx) y (point y hy)
  · rintro (z | f) hf x _ i
    · exact (inl_notMem_vertical B z hf).elim
    change decide (idx x.2 = some i) = true ↔ _
    exact decide_eq_true_iff

end
end MultiTotal.Layers
