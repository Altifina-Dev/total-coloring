import MultiPick.Opening
import MultiSelected.Choose
import MultiSelected.Budget

/-! Payment of the deterministic costs on the named path system. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (degree : ∀ x, (G.star R x).card ≤ d)

variable {J : Type} [Fintype J] (part : J → Finset V)


variable {Z : Type} [Fintype Z] {H : SimpleGraph Z} [DecidableRel H.Adj]
    {O : Finset Z} {L : Finset (Finset Z)} {j : Z ↪ V} {w θ b₀ δ : ℝ} {a : ℕ}
    (link : X.Multilink H O L j w θ b₀) (T : (X.multiMenu link).Parameters a)

open TotalColoring.Selection

open TotalColoring.Extraction
variable {ν : ℝ} (price : Price N d m a (γ/μ) θ z ν (δ/μ) τ τ₁ T.epsilon T.gamma)

include spec p total small upper degree price in
set_option maxHeartbeats 2400000 in
theorem PathEstimates.run (M : System.Transfers V C) (ends : C → Finset V)
    (np : 1 ≤ N) (rd : Fintype.card C ≤ d)
    (size : ∀ i, ((part i).card : ℝ) ≤ 4002*(N:ℝ)*d)
    (few : Pairwise fun i j => Disjoint (part i) (part j))
    (absent : ∀ x ∈ S, ((X.absent x).card : ℝ) ≤ Stage.allowance d)
    (steps : (X.multiProcess link T).SmallSteps)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    (mean : 2 * (100*w) ≤ ν / 4) (contact : X.MultiContactReady link T ν)
    (loss : ∀ v ∈ S, (∀ c, v ∉ ends c) →
      X.multi_transferMass link T M v ≤ Fintype.card C * τ + T.epsilon / 400 * d) :
    ∃ K, X.MultiRun link T (spec.groups p total small) M
      (tests C m j O H (constraint H d θ O L))
      (openPaths (partSites I part) (coreSites J A B) m) (openCount d δ (coreSize J A B d))
      ends (First.Contacts.light H d θ O L j) ν θ K := by
  have gp := p.gp
  have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr p.mp
  have den := div_pos gp mp
  have edge : X.p = 100/((γ/μ)*d) := by
    rw [spec.names.2.1,div_mul_eq_mul_div,div_div_eq_mul_div]
  have zp := price.zp
  have dp : 0 < d := Nat.cast_pos.mp p.dp
  have plus : 0 ≤ X.interaction + 3*X.t*d := by
    rw [interaction,spec.names.2.1,spec.names.1]
    positivity
  have scr := X.multi_screen_actual link T price.tau rd edge price.room
    (by rw [spec.names.1]; exact price.screen) plus absent
  have opens := spec.openings p total small upper degree part link T np rd size few price.zp.le price.budget
  refine X.multi_choose_paths link T (spec.groups p total small) M _ _ ends steps endtime price.tau rd
    scr (Group.roots _ _) (Group.size _ _ (by positivity)) ?_ loss mean contact
    (spec.support_of_reserve p upper degree) price.run opens
  intro q
  have meet : X.interaction ≤ (d:ℝ) := by
    rw [interaction,edge,show 100/((γ/μ)*d) = 5/((γ/μ)/20*d) by field_simp; ring]
    exact (price.screen.encounters rd).trans price.meet
  change 1 + (X.interaction + 3*X.t*d*((1:ℕ):ℝ)) ≤ _
  rw [Nat.cast_one,mul_one,spec.names.1]
  linarith only [meet,show (1:ℝ) ≤ d by exact_mod_cast dp,
    mul_le_mul_of_nonneg_right price.zl (Nat.cast_nonneg (α := ℝ) d)]

end
end MultiTotal.Shortcut
