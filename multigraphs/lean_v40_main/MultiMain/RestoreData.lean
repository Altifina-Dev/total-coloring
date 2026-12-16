import MultiMain.RestoreLayout
import MultiStages.Paid

/-! Regularity after protecting the named edges. Record the chosen
short vertices, the removed virtual names and the pointwise deficits
together with the regular host that fills these deficits. -/

namespace MultiTotal.Protect

open Finset Factor TotalColoring.Split TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I B : Type} [Fintype V] {G : Graph V E} {D : PadLayout G B}
    {W R F : Finset E} {H L : Finset V} {S : I → Finset V} {f : V → ℕ}
    {A : ↥H → Finset E} {d N j k h : ℕ} [NeZero d] {θ θ₁ z β γ a η : ℝ}

def surviving (W F : Finset E) (A : ↥H → Finset E) (removed : Finset E) :=
  ((W \ F) ∪ incoming H A) \ removed

structure Restoration (D : PadLayout G B) (W R F : Finset E) (H L : Finset V)
    (S : I → Finset V) (f : V → ℕ) (d N h : ℕ) [NeZero d]
    (z η β : ℝ) (A : ↥H → Finset E) where
  paid : Paid G W R F H L S f d z η A
  P : PruneData B G ((W \ F) ∪ incoming H A) (W.filter D.virtualEdge) h f
  block : P.block = D.block
  short : P.short = (· ∈ D.short)
  high : P.high = (· ∈ H)
  undersized : P.undersized = (· ∈ L)
  removed : Finset E
  sub : removed ⊆ W.filter D.virtualEdge
  targets : Finset V
  q : V → ℕ
  pruned : P.Pruned removed targets q
  disjoint : Disjoint (surviving W F A removed) ((R \ incoming H A) ∪ F)
  edits : ∀ x, (Protect.edits G W (surviving W F A removed) q x : ℝ) ≤
    200 * ((Real.log d)^2 / z)
  reg : ∀ v, ((G.spanning (surviving W F A removed)).restored (d := d) q).deg v = h
  mu : ((G.spanning (surviving W F A removed)).restored (d := d) q).mu ≤ 2
  gap : ∀ X : Finset (TotalColoring.Restore.Copies d × V), X.card ≤ N*d →
    2 * ((((G.spanning (surviving W F A removed)).restored (d := d) q).inside X).card : ℝ)
      ≤ (1 - β / 3) * h * X.card

abbrev Restoration.host (r : Restoration D W R F H L S f d N h z η β A) :=
  (G.spanning (surviving W F A r.removed)).restored (d := d) r.q

omit [NeZero d] in
theorem working_lower (deg : Degrees d j k h) (hj : 2 ≤ j) (gs : γ ≤ 1/2)
    (trim : 2 * ((2^j:ℕ):ℝ) + 1 ≤ (d:ℝ)/10) :
    γ * d ≤ (h : ℝ) := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  linarith only [deg.restLow, trim, dn, mul_le_mul_of_nonneg_right gs dn,
    mul_le_mul_of_nonneg_right (share_small hj).2 dn]

theorem Paid.restore [Fintype E] [DecidableEq E] [Fintype B] {C : Type} [DecidableEq C]
    {U : Finset E} {lab : V → E → C}
    (p : Paid G W R F H L S f d z η A) (factors : Factors G U R W lab d (N*d) j k h β)
    (scale : FeeScale d N θ θ₁ z β γ a) (zp : 0 < z) (zs : z ≤ 1) (bp : 0 < β)
    (hj : 2 ≤ j) (gs : γ ≤ 1/2) (trim : 2 * ((2^j:ℕ):ℝ) + 1 ≤ (d:ℝ)/10)
    (mu : G.mu ≤ 2) (layout : RestoreLayout D F H L S)
    (degree : ∀ x ∈ L, (24*η*d + 9*err d)/z ≤ (G.star (W.filter D.virtualEdge) x).card) :
    Nonempty (Restoration D W R F H L S f d N h z η β A) := by
  have gap (X : Finset V) (sm : X.card ≤ N*d) :
      2 * (((G.spanning W).inside X).card : ℝ) ≤ (1 - β / 2) * h * X.card := by
    rw [Graph.spanning_inside]
    exact factors.gapH X sm
  have virt : ∀ e ∈ W.filter D.virtualEdge, D.virtualEdge e :=
    fun _ he => (mem_filter.mp he).2
  obtain ⟨P,block,short,high,under,T,sub,Y,q,pruned,dis,edits,reg,mult,density⟩ :=
    p.regular scale zp zs bp D.block D.short (W.filter D.virtualEdge)
      factors.regH factors.degrees.hd (working_lower factors.degrees hj gs trim)
      mu gap (layout.untouched W) (layout.keep W)
      (D.target layout.src layout.away virt) (D.simple layout.src virt)
      layout.together degree
  exact ⟨⟨p,P,block,short,high,under,T,sub,Y,q,pruned,dis,edits,reg,mult,density⟩⟩

end
end MultiTotal.Protect
