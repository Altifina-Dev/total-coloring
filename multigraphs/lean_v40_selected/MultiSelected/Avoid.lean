import MultiSelected.Guard
import MultiTransfer.Result
import MultiPath.Estimates
import TotalColoring.FlowAvoidRows
import TotalColoring.FlowAvoidDegree
import TotalColoring.FlowAvoidScale

/-!
# Transfer loss from visits and inserted names

Keep precisely the endpoint pairs of surviving insertions. Their degree
bound uses the simplicity and separation of the transfer tracks. The
row estimate adapts v66 FlowAvoidRows to the multigraph menu.
-/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)

theorem multi_avoid_rows (H : Transfers V C) {a b : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (first : ∀ c x, x ∉ H.used c → ∑ y ∈ H.used c, D.M c x y ≤ b)
    (jump : ∀ c x, x ∉ H.used c → ∑ y ∈ H.used c, (D.R c + D.K c) x y ≤ 2*a*D.p)
    (degree : ∀ x, ((univ.filter (H.insertedAt x)).card : ℝ) ≤ 2*a)
    (x : V) (hx : x ∈ S) (sites : ((univ.filter fun c => x ∈ H.used c).card : ℝ) ≤ a) :
    D.multi_avoidMass h H x ≤ a +
        (Fintype.card C : ℝ) * (((n:ℝ)+2)*b + ((n:ℝ)+1)*(4*a*D.p)) := by
  let M := D.multiMenu h
  let rows (c : C) := (M.graph.row (.inl x) c).filter H.badRoute
  let cost := ((n:ℝ)+2)*b + ((n:ℝ)+1)*(4*a*D.p)
  have sub (p) (hp : p ∈ (M.graph.incident (.inl x)).filter H.badRoute) :
      ∃ c ∈ univ, p ∈ rows c := by
    obtain ⟨hit, bad⟩ := mem_filter.mp hp
    obtain ⟨c, hc, row⟩ := (M.graph.incident_rows (.inl x) p).mp hit
    exact ⟨c, hc, mem_filter.mpr ⟨row, bad⟩⟩
  have rowBound (c : C) : ∑ p ∈ rows c, full S D.weights p ≤
      (if x ∈ H.used c then (1:ℝ) else 0) + cost := by
    by_cases hit : x ∈ H.used c
    · have pp := (D.kernels c).cap_nn
      rw [ite_eq_left hit]
      exact ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => M.nonneg p).trans
        (M.upper (.inl x) c)).trans (le_add_of_nonneg_right (by unfold cost; positivity))
    rw [ite_eq_right hit, zero_add]
    refine le_trans (le_of_eq ?_) (D.avoid_cost H c ap bp (first c) (jump c) degree x hit)
    rw [← real_row S M.graph.closed (D.avoidWeights H) (D.avoid_symmetric H) x hx c]
    unfold rows
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold full avoidWeights
    split_ifs <;> rfl
  refine (protect_cover _ univ rows (full S D.weights) M.nonneg sub).trans
    ((sum_le_sum fun c _ => rowBound c).trans ?_)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, card_univ]
  exact add_le_add sites le_rfl

end
end TotalColoring.Oriented.System

namespace MultiTotal.Walk

open Finset TotalColoring.Flow TotalColoring.Oriented.System TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E I C : Type} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
    {M : C → Finset V} {n : ℕ}

def insertPairs (G : Graph V E) (R F : Finset E) (u : ℝ) (K : Matrix V V ℝ)
    (x : Index M → Pick V n) : Finset (V × V) :=
  (univ.biUnion (inserted G R F u K x)).image (fun e => (G.a e, G.b e))

theorem insertPairs_jump (G : Graph V E) (R F : Finset E) (u : ℝ) (K : Matrix V V ℝ)
    (x : Index M → Pick V n) (H : TotalColoring.Oriented.System.Transfers V C)
    (ins : H.inserted = insertPairs G R F u K x) (v w : V) (hit : H.insertedAt v w) :
    ∃ i, Pick.jump i.2.val (x i) v w := by
  obtain ⟨p,hp,pair⟩ := hit
  rw [ins] at hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨c,_,mem⟩ := mem_biUnion.mp he
  obtain ⟨i,_,jump⟩ := ((mem_inserted G R F u K x).mp mem).1
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨i,jump⟩
  · exact ⟨i,Pick.jump_flip jump⟩

/-- All host neighborhoods and both sides of each paired core are
contained in the sets tested in the transfer stage. -/
structure AvoidTests (G : Graph V E) (A B : I → Finset V) (W : Finset (Finset V)) : Prop where
  neighbors : ∀ x, ∃ Y ∈ W, ∀ y, ∀ e ∈ G.bundle x y, y ∈ Y
  parts : ∀ i, ∃ Y ∈ W, A i ∪ B i ⊆ Y

/-- Double the visit allowance to cover the smaller minimum mass on
the free sides. The jump parameter in the old estimate is γ/20. -/
def AvoidScale (d n : ℕ) (γ ε : ℝ) : Prop :=
  ∀ r ≤ d, 2 * eighth d +
    (r : ℝ) * (((n:ℝ)+2)*(2*eighth d*(3/d)) +
      ((n:ℝ)+1)*(4*(2*eighth d)*(100/(γ*d)))) ≤ ε/400*d

theorem avoid_scale (n : ℕ) {γ ε : ℝ} (gp : 0 < γ) (ep : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, AvoidScale d n γ ε := by
  obtain ⟨D,large⟩ := TotalColoring.Flow.avoid_scale n
    (by positivity : 0 < γ/20) (by positivity : 0 < ε/800)
  refine ⟨D,fun d hd r hr => ?_⟩
  have cost := large d hd r hr
  rw [div_mul_eq_mul_div γ 20, div_div_eq_mul_div] at cost
  linarith only [cost]

end
end MultiTotal.Walk
