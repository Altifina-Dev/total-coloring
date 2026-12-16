import MultiTests.Active
import MultiPick.AvoidChosen

/-! Adapted from MultiPick.AvoidSteps and MultiPick.AvoidChosen. Positive
reserve mass supplies a name in the tested bundle. The matching estimate
only uses the core tests and remains unchanged. -/

/-! Proposition 14.7, Step 6. The visited vertices are closed under
the old matching, so only a shortcut can enter them on a matching step.
For an ordinary core the denominator excludes the departing vertex. -/

namespace MultiTotal.Shortcut

open Finset Matrix Walk
open private MultiTotal.Walk.avoid_sum MultiTotal.Walk.core_sum from MultiSelected.AvoidSteps
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R U : Finset E}
    {A B : I → Finset V} {S Z : Finset V} {W : Finset (Finset V)}
    {d γ u L η a : ℝ} {μ : ℕ} (p : Data G R A B S d γ u L μ)

local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "P" => (100*(μ:ℝ)/(γ*d))

include p

variable (tests : ActiveTests G R A B W) (ap : 0 ≤ a)
    (few : ∀ Y ∈ W, ((Y ∩ Z).card:ℝ) ≤ a)

include tests ap few

theorem Data.avoid_first_active (hm : G.Matching U)
    (occ : ∀ i, hits G U (A i ∪ B i) ≤ 2*η*d)
    (tiny : 2*η ≤ l₀) (room : 1 ≤ l₀*d)
    (closed : ∀ e ∈ U, G.a e ∈ Z ↔ G.b e ∈ Z) (x : V) (out : x ∉ Z) :
    ∑ y ∈ Z, matching G U A B x y ≤ a*P := by
  have pp : 0 ≤ P := div_nonneg (by positivity) (mul_pos p.gp p.dp).le
  refine MultiTotal.Walk.core_sum p.zones Z x _ ap pp (tests.core_le few) ?_
  intro y hy pos
  rcases matching_support G U A B hm x y pos with ⟨e,⟨he,hb⟩,_⟩ | ⟨fx,fy,i,link⟩
  · simp only [Graph.bundle,mem_filter,mem_univ,true_and] at hb
    obtain ⟨ne,ax,ay⟩ := hb
    have eq := closed e he
    unfold Graph.Inc at ax ay
    grind
  change Link A B i x y at link
  exact ⟨(p.free_cap hm occ tiny room fx fy link).trans p.free_cap_le,
    i,link.start,link.reverse.start⟩

theorem Data.avoid_jump_active (x : V) :
    ∑ y ∈ Z, reserve A B (actual G R u) x y ≤ 2*a*P := by
  let K := extra A B (remain (actual G R u))
  have pp : 0 ≤ P := div_nonneg (by positivity) (mul_pos p.gp p.dp).le
  have real : ∑ y ∈ Z, actual G R u x y ≤ a*P := by
    obtain ⟨Y,hY,cover⟩ := tests.neighbors x
    refine MultiTotal.Walk.avoid_sum Z Y _ pp (few Y hY) ?_
    intro y _ pos
    have ne : (R ∩ G.bundle x y).Nonempty := by
      by_contra fail
      rw [actual_apply,not_nonempty_iff_eq_empty.mp fail,card_empty,Nat.cast_zero,zero_div] at pos
      exact lt_irrefl _ pos
    exact ⟨cover y ne,
      (le_add_of_nonneg_right (extra_nonneg A B _ p.nn x y)).trans (p.cap x y)⟩
  have shortcuts : ∑ y ∈ Z, K x y ≤ a*P := by
    refine MultiTotal.Walk.core_sum p.zones Z x _ ap pp (tests.core_le few) ?_
    intro y _ pos
    obtain ⟨i,link⟩ := support pos.ne'
    exact ⟨(le_add_of_nonneg_left (p.base_kernel.nn x y)).trans (p.cap x y),
      i,link.start,link.reverse.start⟩
  simp only [reserve,Matrix.add_apply,sum_add_distrib]
  exact (add_le_add real shortcuts).trans_eq (by ring)

end
end MultiTotal.Shortcut

/-! Proposition 14.7, Step 6. Use the actual visit bound on each set
and vertex. The resulting savings in the jump term of the earlier
scale estimate cover the matching shortcuts on both kinds of cores. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Flow TotalColoring.Oriented TotalColoring.Round
open scoped Classical
noncomputable section

private theorem active_cost {n r a p q : ℝ} (nn : 0 ≤ n) (rn : 0 ≤ r)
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
theorem PathEstimates.avoid_chosen_active
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u L μ) (inputs : Shortcut.PathInputs G U R A B S u η d b)
    (tiny : 2*η ≤ 1/(10*(μ:ℝ))) (room : 1 ≤ (1/(10*(μ:ℝ)))*d)
    (tests : ActiveTests G R A B W)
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
      ((active_cost (by positivity) (by positivity) ap pp (by positivity)).trans bound)
  · intro c y hy
    rw [(spec.names.2.2 c).1,eq,spec.names.2.1]
    rw [eq] at hy
    exact p.avoid_first_active tests ap (sets c) (inputs.matching c) (inputs.occupied c)
      tiny room (law.closed inputs.matching x pos c) y hy
  · intro c y _
    obtain ⟨_,hr,hk,_⟩ := spec.names.2.2 c
    rw [hr,hk,eq,spec.names.2.1]
    exact p.avoid_jump_active tests ap (sets c) y

end
end MultiTotal.Shortcut
