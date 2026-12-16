import MultiHolder.Scale
import MultiHolder.Vacancy

/-! The two estimates hold for one law on the actual indexed paths.
The conditional statement includes any trial of positive probability. -/

namespace MultiTotal.Holder

open Finset TotalColoring.Selection TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq Y] {S : Finset Y}
    {d r m : ℕ} {z θ ν cap τ : ℝ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {O : Finset V} {A : Finset (Finset V)} {j : V ↪ Y}
    {D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ}

def TrialBounds (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V ↪ Y)
    (O : Finset V) (A : Finset (Finset V)) (z θ ν : ℝ) : Prop :=
  ∃ (link : D.Multilink G O A j z θ (Stage.menuMiss d))
    (T : (D.multiMenu link).Parameters (duration z))
    (table : BitTable (System.Trial Y (Fin r) m) (duration z)),
    T.epsilon = (z^2)^2 ∧ T.gamma = Graph.gain z ∧
    (D.multiProcess link T).SmallSteps ∧
    (∑ i, T.sigma i) * r / d = 1 - T.epsilon / 8 ∧
    Vacancy (D.multiMenu link) T table ∧
    (∃ L δ E m H : ℝ, (D.multiProcess link T).TailNumbers cap θ ν (100*z) L δ E m H) ∧
    let weight := First.Contacts.light G d θ O A j
    ∃ (nn : ∀ s v, 0 ≤ weight s v) (pos : 0 ≤ ν),
    ∀ (t : ℝ) (cut : t ≤ θ) (c : Fin r) (s : ↥A) (b : ℝ), 0 < b → b ≤ θ →
    let W := D.multiProcess link T
    let contacts := System.realContacts S m weight nn t θ ν cut pos
    let event := fun x => ν / 2 < contacts.load (fun q y => W.schedule.selected (duration z) y q) c s b x
    let target := W.epsilon * b / (100 * W.budgetConstant)
    table.source.law.prob event ≤ target ∧
    (∀ p i, (table.force p i).source.law.prob event ≤ target) ∧
    ∀ p i, 0 < table.source.law.prob (fun x => (x p).1 i = true) →
      table.source.law.prob (fun x => (x p).1 i = true ∧ event x) /
        table.source.law.prob (fun x => (x p).1 i = true) ≤ target

set_option maxHeartbeats 2400000 in
theorem Prices.trials (p : Prices d z θ ν cap)
    (link : D.Multilink G O A j z θ (Stage.menuMiss d))
    (pal : (1-Graph.gain z/4)*d ≤ r) (rd : r ≤ d)
    (vac : ∀ T : (D.multiMenu link).Parameters (duration z), (D.multiProcess link T).SmallSteps →
      (∑ i, T.sigma i) * r / d = 1 - T.epsilon / 8 → ∃ B, Vacancy (D.multiMenu link) T B) :
    TrialBounds D G j O A z θ ν := by
  obtain ⟨T,eq,eg,steps,last,l,δ,e,m',h,numbers⟩ := p.schedule link pal rd
  rw [Fintype.card_fin] at last
  obtain ⟨table,B⟩ := vac T steps last
  obtain ⟨nn,mass,_,_⟩ := link.contacts.light_bounds j S (by have := p.size.big; omega) p.base.ht
  refine ⟨link,T,table,eq,eg,steps,last,B,⟨l,δ,e,m',h,numbers⟩,nn,p.base.pos.le,?_⟩
  intro t cut c s b bp up
  exact D.claim_10_3 link T _ nn cut p.base.pos.le mass numbers table B.calibrated c s b bp up

end
end MultiTotal.Holder
