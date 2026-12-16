import MultiPick.AvoidSteps
import MultiMoving.Realize
import MultiShortcut.Estimates

/-! Proposition 14.7, Step 6. Use the actual visit bound on each set
and vertex. The resulting savings in the jump term of the earlier
scale estimate cover the matching shortcuts on both kinds of cores. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Flow TotalColoring.Oriented TotalColoring.Round
open scoped Classical
noncomputable section

private theorem avoid_cost {n r a p q : ℝ} (nn : 0 ≤ n) (rn : 0 ≤ r)
    (ap : 0 ≤ a) (pp : 0 ≤ p) (qp : 0 ≤ q) :
    a + r*((n+2)*(a*p) + (n+1)*(4*a*p)) ≤
      2*a + r*((n+2)*(2*a*q) + (n+1)*(4*(2*a)*p)) := by
  refine add_le_add (by linarith only [ap]) (mul_le_mul_of_nonneg_left ?_ rn)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  linarith only [mul_nonneg (show 0 ≤ 3*n+2 by positivity) (mul_nonneg ap pp)]

variable {V E I C Z : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C] [Fintype Z]
    {G : Graph V E} {R : Finset E} {U Y : C → Finset E}
    {A B : I → Finset V} {S : Finset V} {e : V → Option I}
    {d n m μ : ℕ} {u γ g ε ρ η b τ τ₁ κ z w θ b₀ L : ℝ}
    {W : Finset (Finset V)} {X : System C S n (τ₁/d) τ}
    {J : SimpleGraph Z} [DecidableRel J.Adj] {O : Finset Z} {F : Finset (Finset Z)}
    {j : Z ↪ V} {s : X.Screen} {T : Table (misses G U S) m}

set_option maxHeartbeats 1500000 in
theorem PathEstimates.avoid_chosen
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u L μ) (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (tiny : 2*η ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d)
    (tests : AvoidTests G A B W)
    (link : X.Multilink J O F j w θ b₀) (H : System.Transfers V C)
    (scale : AvoidScale d n (γ/μ) ε) (rd : Fintype.card C ≤ d)
    (law : Shortcut.Mixed G R U S A B e u ρ T) (x : Index (misses G U S) → Pick V m)
    (pos : ∀ i, 0 < T.law.atom i (x i)) (safe : X.SeparatedPicks s x)
    (swaps : Shortcut.Swaps G R U S A B u x Y d κ g)
    (sets : ∀ c, ∀ Z ∈ W, ((Z ∩ used x c).card:ℝ) ≤ eighth d)
    (sites : ∀ v, ((univ.filter fun c => v ∈ used x c).card:ℝ) ≤ eighth d)
    (eq : H.used = used x)
    (ins : H.inserted = insertPairs G R ∅ u (extra A B (remain (actual G R u))) x)
    (v : V) (hv : v ∈ S) :
    X.multi_avoidMass link H v ≤ ε/400*d := by
  have ap : 0 ≤ eighth d := Real.rpow_nonneg (by positivity) _
  have pp : 0 ≤ X.p := by
    rw [spec.names.2.1]
    exact div_nonneg (by positivity) (mul_pos p.gp p.dp).le
  have count (v : V) : ((univ.filter fun c => v ∈ H.used c).card:ℝ) ≤ eighth d := by
    rw [eq]
    exact sites v
  have degree := H.degree_of_picks x eq (insertPairs_jump G R ∅ u _ x H ins)
    swaps.simple (live := S) (near := X.nearPair s) safe count
  have norm : X.p = 100/((γ/μ)*d) := by
    rw [spec.names.2.1,div_mul_eq_mul_div γ (μ:ℝ),div_div_eq_mul_div]
  have bound := scale _ rd
  rw [← norm] at bound
  refine le_trans (X.multi_avoid_rows link H (a := eighth d) (b := eighth d * X.p)
    ap (mul_nonneg ap pp) ?_ ?_ degree v hv (count v))
      ((avoid_cost (by positivity) (by positivity) ap pp (by positivity)).trans bound)
  · intro c y hy
    rw [(spec.names.2.2 c).1,eq,spec.names.2.1]
    rw [eq] at hy
    exact p.avoid_first tests ap (sets c) (inputs.matching c) (inputs.occupied c)
      tiny room (law.closed inputs.matching x pos c) y hy
  · intro c y _
    obtain ⟨_,hr,hk,_⟩ := spec.names.2.2 c
    rw [hr,hk,eq,spec.names.2.1]
    exact p.avoid_jump tests ap (sets c) y

end
end MultiTotal.Shortcut
