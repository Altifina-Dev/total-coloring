import MultiMain.Launch
import MultiMain.Envelope

/-! Degree, parity, gap, forbidden pairs and available original
names at the entrance to the next stage. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Split TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {D K : Finset E} {X : Graph V F} {q : V → ℕ}
    {d N j p l t r : ℕ} [NeZero d] {θ γ β : ℝ} {M : Fin (2^j) → Finset E}
    {T : Finset (Finset V)} {Q : V → Finset E}

def History (G : Graph V E) (F₀ : SimpleGraph V) [DecidableRel F₀.Adj]
    (d l : ℕ) (θ γ : ℝ) :=
  G.view univ ≤ F₀ ∧ ∀ x, (F₀.degree x : ℝ) ≤ d + changes d l θ γ

theorem State.advance (st : State G D d N j l t r θ γ β) (plan : Plan d j N p β γ)
    {F₀ : SimpleGraph V} [DecidableRel F₀.Adj] (hist : History G F₀ d l θ γ)
    (enough : 2^j ≤ r) (pick : Picked G univ T d N j t (2^j) γ M)
    (singles : ∀ x, {x} ∈ T)
    (er : Erasure G (univ \ univ.biUnion M) D (Round.missed G M) d Q)
    (b : Exchange G (erasedSet (univ \ univ.biUnion M) Q) Q K X q) :
    let R := univ \ univ.biUnion M
    let C := erasedSet R Q
    let H := successor G C K X q d
    State H (originals C K D F q d) d N j (l+1) (t-2^j) (r-2^j) θ γ β ∧
    History H (clone (Copies d) F₀ ⊔ H.view univ) d (l+1) θ γ ∧
    ∀ x, ((G.star (R \ (C \ K)) x).card:ℝ) + X.deg x + q x ≤ 23*err d := by
  have limit := (Nat.le_add_right _ _).trans st.budget
  have high := st.stop.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  obtain ⟨reg,mu,gap,used,edit⟩ :=
    plan.advance pick limit high st.td st.reg st.mu st.gap singles st.used er b
  have eq := er.degrees (pick.degrees le_rfl st.reg)
  have low (x) : q x ≤ d :=
    (Nat.le_add_left _ _).trans ((b.degree eq x).le.trans ((Nat.sub_le _ _).trans st.td))
  have sub : G.view (erasedSet (univ \ univ.biUnion M) Q) ≤ F₀ :=
    (G.view_mono (subset_univ _)).trans hist.1
  refine ⟨⟨?_,Nat.sub_le_sub_right st.width _,?_,(Nat.sub_le _ _).trans st.td,?_,
    reg,mu,gap,used⟩,⟨le_sup_right,next_forbidden F₀ sub low hist.2 (b.cost plan.w.dp er.bound)⟩,
    edit⟩
  · rw [Nat.succ_mul]
    have := st.budget
    omega
  · rw [show t-2^j-(r-2^j) = t-r by omega]
    exact st.stop
  · obtain ⟨u,hu⟩ := st.even
    obtain ⟨v,hv⟩ := plan.w.even
    exact ⟨u-v,by omega⟩

end
end MultiTotal.Stage
