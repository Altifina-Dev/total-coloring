import MultiEntry.Boundary
import MultiEntry.Selected
import MultiEntry.Gap

/-! The estimates of Proposition 14.3(1–2) for the original
edge names. The comparison for a shore uses its original mass,
and the signed estimate uses the original signed degree sum. -/

namespace MultiTotal.Entry

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    {A B D : Finset E}

variable [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {U F : Type} {H : Graph U F} [Fintype U] [Fintype F] [DecidableRel H.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : H.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E]

open TotalColoring.Split

structure Reserved (A : Finset E) (k N j : ℕ) (z : ℝ) : Prop where
  near : |(k:ℝ) - 5*z*T.D| ≤ 1
  even : Even k
  regular : ∀ x ∈ P.X ∪ P.W, (G.star A x).card = k ∨ (G.star A x).card = k-1
  classes : ∀ x ∈ P.X ∪ P.W, ∀ i, |(P.cl A x i:ℝ) - (k:ℝ)/T.D*P.cl T.A x i| ≤ a₁ p z+5
  home : ∀ i, ∀ x ∈ assigned P i, 7*(k:ℝ) ≤ 40*T.μ*P.count A (.group x i)
  rep : ∀ x, |((G.star A x).card:ℝ) - (k:ℝ)/T.D*(G.star T.A x).card| ≤
    a₁ p z+2+(Real.log T.D)^2
  shore : ∀ i side, |(∑ x ∈ part P i side, ((G.star A x).card:ℝ)) -
    (k:ℝ)/T.D*(∑ x ∈ part P i side, ((G.star T.A x).card:ℝ))| ≤ T.D*(Real.log T.D)^3
  signed : ∀ i, |P.signed A i - (k:ℝ)/T.D*P.signed T.A i| ≤ T.D*(Real.log T.D)^3
  gap : ∀ S ⊆ P.X ∪ P.W, S.card ≤ T.n →
    2*((G.inside S ∩ A).card:ℝ) ≤ (1-T.g)*k*S.card
  selected : ∀ I : Finset J, I.card ≤ j → ∀ S ⊆ P.X, (region P I S).card ≤ T.n →
    |mass A (Factor.inSet G (region P I S)) -
      (k:ℝ)/T.D*mass T.A (Factor.inSet G (region P I S))| ≤ 4*N*(T.D:ℝ)^((7:ℝ)/4)

variable [Fintype C] {d k j u l : ℕ} {b t z : ℝ} {W : Finset V}
    {R : Finset ((Bool × E) ⊕ V)} {idx : V → Option (Fin p)}
open Layers
local notation "T₁" => (enlarge T (pair V) idx)
local notation "A₁" => (active Bool (univ \ D) W)

theorem reserve_result (lay : T.Layout Y L η θ) (v : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ)
    (q : StageScale p u T.μ N j T.D l T.g b η θ z β)
    (sc : FirstScale p T.μ j T.D b η θ z t)
    (whole : T.A = univ)
    (bound : ∀ i, (((T.layer T.A T.D).B i).card:ℝ) ≤ numberBound T.μ T.D (2*η*T.D^2) θ)
    (h : Touch G D W T.D d)
    (split : FirstSplit T₁ A₁ R d k j (2*b/3) (5/((T.D-1:ℕ):ℝ)+t) z) (c : Bool) :
    Reserved T (edgeSlice R c) k N j z := by
  have good := split.reserve
  have pos := Plan.cost_pos p s.zp
  have en : 0 ≤ a₁ p z + 5 := by positivity
  have degree (x : V) :
      |((G.star (edgeSlice R c) x).card:ℝ) - (k:ℝ)/T.D*(G.star T.A x).card| ≤ a₁ p z+5 := by
    rw [whole]
    exact reserve_degree_error P (artLab idx) h split.le good c x
  have pay (i : J) : ((T.layer T.A T.D).B i).card*(a₁ p z+5) ≤ T.D*(Real.log T.D)^3 :=
    (mul_le_mul_of_nonneg_right (bound i) en).trans sc.core_cost
  refine ⟨split.near,split.even,reserve_regular P (artLab idx) good c,?_,?_,?_,
    fun i b => (shore_error T degree en i b).trans (pay i),
    fun i => (signed_error T degree i).trans (pay i),reserve_sparse T lay v s q sc split c,?_⟩
  · rw [whole]
    exact reserve_class P (artLab idx) h split.le good c
  · intro i x hx
    have old := lay.home i x hx
    rw [whole] at old
    exact home_estimate Y.positive old (reserve_group P (artLab idx) h split.le good c x i)
      (sc.local_cost.trans split.low)
  · intro x
    exact (degree x).trans (by linarith only [sc.rep_cost])
  · have real (e : E) := lay.real e (by rw [whole]; exact mem_univ _)
    have np : 0 < T.n := by rw [v.size]; exact Nat.mul_pos s.np Y.positive
    rw [whole]
    exact selected P (artLab idx) h split.le real good c s.zp np v.size sc.union_cost

end
end MultiTotal.Entry
