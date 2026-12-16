import MultiIteration.Update

/-! Advancing a full stage preserves the fixed data and working
conditions, now on the enlarged graph. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

open Transition Switch
open TotalColoring.Restore (Copies)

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
variable {Q : V → Finset E} {K U : Finset E} {r : V → ℕ} [NeZero T.D]

set_option maxHeartbeats 1100000 in
theorem advance [Fintype C] (h : Setting T Y Z₀ L Z w H j a l b η θ z)
    (u : Working T L Z A O S g i j l N b η z)
    (d : Window T A g i j l N b η z) (v : Ready T L Z w A H g j N a)
    (kp : 0 < k) (kh : k ≤ 2*stageCount T.D)
    (trim : P.Good A (univ.biUnion x.F) g (2^l*k) T.n z)
    (c : Effect T L Z w A O S H g j l N k b z x Q K U r)
    (room : 10*z*T.D ≤ ((g-2^l:ℕ):ℝ)) :
    ∃ idx : V → Option (Fin p),
      let R := (A \ univ.biUnion x.sel.kept) \ univ.biUnion Q
      let M := artificial T.D r
      let T' := enlarge T M idx
      let A' := active (Copies T.D) ((R \ K) ∪ U) (univ : Finset (JoinName T.D r))
      let S' := Layers.copies (Copies T.D) (JoinName T.D r) (S \ U)
      let O' := active (Copies T.D) (O ∪ U) (univ : Finset (JoinName T.D r))
      let L' := fun ki : Copies T.D × I => (L ki.2).map (put ki.1)
      let Z' := fun ki : Copies T.D × I => (Z ki.2).map (put ki.1)
      Setting T' Y Z₀ L' Z' (fun ki => w ki.2) (repeatTests (Copies T.D) H) j a l b η θ z ∧
        Working T' L' Z' A' O' S' (g-2^l) (i+1) j l N b η z := by
  let R := (A \ univ.biUnion x.sel.kept) \ univ.biUnion Q
  have sub : R ⊆ A := sdiff_subset.trans sdiff_subset
  have legal : T.Legal (R ∪ S) := u.ok.mono (union_subset_union sub (Subset.refl _))
  obtain ⟨idx,lay,ok,_,_,covered,stock,past,mult⟩ :=
    c.switched.next h.lay h.s.mp legal c.low (sub.trans u.cover) u.past u.mult
  have even : Even (2^l) := Even.pow_of_ne_zero (show Even (2:ℕ) from ⟨1,rfl⟩)
    (Nat.ne_of_gt h.sc.stage.width.np)
  have spent : 2^l*(i+1)+(g-2^l) ≤ T.D := by
    rw [mul_add,mul_one]
    have := u.spent
    have := d.post
    omega
  have charge : earlierCost T.D i + (22*err T.D+2) = earlierCost T.D (i+1) := by
    unfold earlierCost
    push_cast
    ring
  refine ⟨idx,h.copy (artificial T.D r) (fun _ => False) (artLab idx) ∅ lay,stock,
    covered,next_full _ _ U u.full,ok,mult,fun y => (past y).trans_eq charge,
    update x h u d v kp kh trim c idx,?_,spent,room⟩
  obtain ⟨a₀,h₀⟩ := u.even
  obtain ⟨b₀,h₁⟩ := even
  exact ⟨a₀-b₀,by omega⟩

end
end MultiTotal.Iteration
