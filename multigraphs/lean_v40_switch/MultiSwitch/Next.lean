import MultiSwitch.CopyStock
import MultiSwitch.Past

/-! Restore all regular degrees and copy the issued and available
names. Each new name joins two copies of one regular vertex. -/

namespace MultiTotal.Switch

open Finset Division Layers TotalColoring.Split
open TotalColoring.Restore (Copies)
open scoped Classical
noncomputable section

variable {V E I J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {H : Graph U B} [Fintype U] [Fintype B] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ ρ a η θ : ℝ} {Y : H.Extraction T.D n N m α ρ a β γ}
    {F : Y.later.Tests} {q t : ℕ} {b δ : ℝ}
    {A W S D K X : Finset E} {Q : V → Finset E} {L Z : I → Finset V}
    {w : I → ℝ} {r : V → ℕ} [NeZero T.D]

set_option maxHeartbeats 800000 in
theorem Switched.next (s : Switched G A W S D (P.X ∪ P.W) Q L Z w T.D q t δ K X r)
    (lay : T.Layout Y F η θ) (mp : 0 < T.μ) (legal : T.Legal (A ∪ S))
    (low : ∀ x, r x ≤ T.D) (sub : A ⊆ W)
    (past : ∀ x, ((G.star (W \ T.A) x).card:ℝ) ≤ b)
    (mult : ∀ x ∈ P.X, ∀ y ∈ P.X, (G.bundle x y).card ≤ T.μ) :
    ∃ idx : V → Option (Fin p),
      let J' := artificial T.D r
      let G' := graph G J'
      let T' := enlarge T J' idx
      let P' := plan P J' (fun _ => False) (artLab idx)
      let A' := active (Copies T.D) ((A \ K) ∪ X) (univ : Finset (JoinName T.D r))
      let S' := copies (Copies T.D) (JoinName T.D r) (S \ X)
      let W' := active (Copies T.D) (W ∪ X) (univ : Finset (JoinName T.D r))
      T'.Layout Y F η θ ∧ T'.Legal (A' ∪ S') ∧
        (∀ x ∈ P'.X ∪ P'.W, (G'.star A' x).card = t) ∧
        (∀ x, x ∉ P'.X ∪ P'.W → (G'.star A' x).card = (G.star ((A \ K) ∪ X) x.2).card) ∧
        A' ⊆ W' ∧
        Stock G' W' S' (fun ki : Copies T.D × I => (L ki.2).map (put ki.1))
          (fun ki : Copies T.D × I => (Z ki.2).map (put ki.1)) ∧
        (∀ y, ((G'.star (W' \ T'.A) y).card:ℝ) ≤ b + (22*err T.D+2)) ∧
        ∀ x ∈ P'.X, ∀ y ∈ P'.X, (G'.bundle x y).card ≤ T.μ := by
  obtain ⟨idx,layout,ok,reg,other⟩ :=
    restore T T.D _ _ r lay mp (legal.mono s.inside) s.regular low s.off
  refine ⟨idx,layout,ok,reg,other,?_,s.stock.copy _ (artificial_cross T.D r),
    past_charge G T.D T.A W X r low past s.budget,?_⟩
  · rintro (⟨k,e⟩ | f) he
    · exact (inl_mem_active _ _ k e).mpr (s.covered sub ((inl_mem_active _ _ k e).mp he))
    · exact (inr_mem_active _ _ _ f).mpr (mem_univ f)
  · rintro ⟨k,x⟩ hx ⟨l,y⟩ hy
    simp only [plan_X] at hx hy
    exact full_mult G T.D r P.X mp mult (k,x) hx (l,y) hy

end
end MultiTotal.Switch
