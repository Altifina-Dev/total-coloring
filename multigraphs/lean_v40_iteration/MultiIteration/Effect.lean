import MultiIteration.Batch
import MultiTransition.Theorem
import MultiSwitch.Theorem

/-! The selection, directed erasures and virtual exchanges share
the same edge names and the same working graph. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Transition Switch Restore

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)} {A O S : Finset E}
    {N j g a : ℕ} {b η e : ℝ}
    [Fintype E] [Fintype J] {l i : ℕ} {θ z : ℝ}
    {V₀ E₀ : Type} {G₀ : Graph V₀ E₀} [Fintype V₀] [Fintype E₀]
    [DecidableRel G₀.underlying.Adj] {n m : ℕ} {α : ℕ → ℝ} {β γ ρ ξ : ℝ}
    [DecidableEq J] [Fintype I]

variable {Y : G₀.Extraction T.D n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}
variable {k : ℕ} (x : Batch T A L Z H N j (2^l) k b)

structure Effect (T : Frame P C) (L Z : I → Finset V) (w : I → ℝ)
    (A O S : Finset E) (H : Finset (Finset V)) (g j l N k : ℕ) (b z : ℝ)
    (x : Batch T A L Z H N j (2^l) k b) (Q : V → Finset E) (K U : Finset E)
    (r : V → ℕ) : Prop where
  chosen : Chosen G (A \ univ.biUnion x.sel.kept) (A ∩ T.A) (P.X ∪ P.W) (tasks T A L Z H)
    (need G (P.X ∪ P.W) x.sel.kept) Q T.D N (2^l) T.μ (20*z)
  switched : let R := (A \ univ.biUnion x.sel.kept) \ univ.biUnion Q
    Switched G R O S (R ∩ (T.A ∩ T.virtual)) (P.X ∪ P.W) Q L Z w T.D (2^l)
      (g-2^l) (20*z) K U r
  low : ∀ y, r y ≤ T.D

set_option maxHeartbeats 600000 in
theorem effect (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (u : Working T L Z A O S g i j l N b η z)
    (d : Window T A g i j l N b η z) (v : Ready T L Z w A H g j N a) :
    ∃ Q K U r, Effect T L Z w A O S H g j l N k b z x Q K U r := by
  obtain ⟨Q,K,U,r,chosen,_,_,s,low⟩ :=
    after_selection x.sel x.supply u.tr d.ground (u.ok.mono subset_union_left)
      d.en d.gp d.gd d.start d.budget d.tiny u.cover u.past u.stock v.pads
      h.shore.right h.shore.cross h.shore.simple (h.sc.restore g u.low) h.v.size
      h.sc.switch v.one subset_union_right v.fam d.post.le
  exact ⟨Q,K,U,r,chosen,s,low⟩

end
end MultiTotal.Iteration
