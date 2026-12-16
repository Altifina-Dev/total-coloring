import MultiSelected.Exact

/-! Claims 10.2 and 10.3 for the minimum-round schedule. -/

namespace MultiTotal.Holder

open Finset TotalColoring.Selection TotalColoring.Oriented
open scoped Classical
noncomputable section

def finishTime (z : ℝ) (d r : ℕ) := MenuData.horizon ((z^2)^2) d r
def extra (z : ℝ) (d r : ℕ) := MenuData.extraSteps ((z^2)^2) (Graph.gain z) (finishTime z d r)

variable {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq Y] {S : Finset Y}
    {d r m : ℕ} {z θ ν cap τ B : ℝ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {O : Finset V} {A : Finset (Finset V)} {j : V ↪ Y}
    {D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ}

set_option maxHeartbeats 1400000 in
theorem PaperPrices.schedule (p : PaperPrices d z θ ν cap)
    (link : D.Multilink G O A j z θ B)
    (pal : (1-Graph.gain z/4)*d ≤ r) (rd : r ≤ d) :
    ∃ T : (D.multiMenu link).Parameters (extra z d r + 1),
      T.epsilon = (z^2)^2 ∧ T.gamma = Graph.gain z ∧
      T.sigma = MenuData.increment (extra z d r) (finishTime z d r) ∧
      (D.multiProcess link T).SmallSteps ∧
      (∑ i, T.sigma i) * Fintype.card (Fin r) / d = 1 - T.epsilon / 8 ∧
      ∃ L δ E m H : ℝ, (D.multiProcess link T).TailNumbers cap θ ν (100*z) L δ E m H := by
  have zp := p.base.wp
  have gp : 0 < Graph.gain z := by unfold Graph.gain; positivity
  have low : (1-Graph.gain z/2)*d ≤ (Fintype.card (Fin r) : ℝ) := by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right (show 1-Graph.gain z/2 ≤ 1-Graph.gain z/4 by linarith only [gp]) (Nat.cast_nonneg _)).trans pal
  have high : Fintype.card (Fin r) ≤ d := by rwa [Fintype.card_fin]
  have small : (z^2)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (sq_nonneg z) p.base.small 2
  have plan := (D.multiMenu link).exact_schedule
    (by change 0 < z^2; positivity) p.base.small (by positivity) small
    (show Graph.gain z = z^2 / 10000000000000 by unfold Graph.gain; norm_num) (fun m hm => Nat.cast_le.mpr (p.all m hm).1) low (Nat.cast_le.mpr high)
  rw [Fintype.card_fin] at plan
  obtain ⟨T,eq,eg,inc,bd,steps,last⟩ := plan
  rw [Fintype.card_fin]
  exact ⟨T,eq,eg,inc,steps,last,(p.all _ bd).2 (D.multiProcess link T) rfl eq eg⟩

def PaperBounds (D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V ↪ Y)
    (O : Finset V) (A : Finset (Finset V)) (z θ ν : ℝ) : Prop :=
  ∃ (link : D.Multilink G O A j z θ (Stage.menuMiss d))
    (T : (D.multiMenu link).Parameters (extra z d r + 1))
    (table : BitTable (System.Trial Y (Fin r) m) (extra z d r + 1)),
    T.epsilon = (z^2)^2 ∧ T.gamma = Graph.gain z ∧
    T.sigma = MenuData.increment (extra z d r) (finishTime z d r) ∧
    (D.multiProcess link T).SmallSteps ∧
    (∑ i, T.sigma i) * r / d = 1 - T.epsilon / 8 ∧
    Vacancy (D.multiMenu link) T table ∧
    (∃ L δ E m H : ℝ, (D.multiProcess link T).TailNumbers cap θ ν (100*z) L δ E m H) ∧
    let weight := First.Contacts.light G d θ O A j
    ∃ (nn : ∀ s v, 0 ≤ weight s v) (pos : 0 ≤ ν),
    ∀ (t : ℝ) (cut : t ≤ θ) (c : Fin r) (s : ↥A) (b : ℝ), 0 < b → b ≤ θ →
    let W := D.multiProcess link T
    let contacts := System.realContacts S m weight nn t θ ν cut pos
    let event := fun x => ν / 2 < contacts.load (fun q y => W.schedule.selected (extra z d r + 1) y q) c s b x
    let target := W.epsilon * b / (100 * W.budgetConstant)
    table.source.law.prob event ≤ target ∧
    (∀ p i, (table.force p i).source.law.prob event ≤ target) ∧
    ∀ p i, 0 < table.source.law.prob (fun x => (x p).1 i = true) →
      table.source.law.prob (fun x => (x p).1 i = true ∧ event x) /
        table.source.law.prob (fun x => (x p).1 i = true) ≤ target

set_option maxHeartbeats 2400000 in
theorem PaperPrices.trials (p : PaperPrices d z θ ν cap)
    (link : D.Multilink G O A j z θ (Stage.menuMiss d))
    (pal : (1-Graph.gain z/4)*d ≤ r) (rd : r ≤ d)
    (vac : ∀ T : (D.multiMenu link).Parameters (extra z d r + 1), (D.multiProcess link T).SmallSteps →
      (∑ i, T.sigma i) * r / d = 1 - T.epsilon / 8 → ∃ B, Vacancy (D.multiMenu link) T B) :
    PaperBounds D G j O A z θ ν := by
  obtain ⟨T,eq,eg,inc,steps,last,l,δ,e,m',h,numbers⟩ := p.schedule link pal rd
  rw [Fintype.card_fin] at last
  obtain ⟨table,B⟩ := vac T steps last
  obtain ⟨nn,mass,_,_⟩ := link.contacts.light_bounds j S (by have := p.size.big; omega) p.base.ht
  refine ⟨link,T,table,eq,eg,inc,steps,last,B,⟨l,δ,e,m',h,numbers⟩,nn,p.base.pos.le,?_⟩
  intro t cut c s b bp up
  exact D.claim_10_3 link T _ nn cut p.base.pos.le mass numbers table B.calibrated c s b bp up

end
end MultiTotal.Holder
