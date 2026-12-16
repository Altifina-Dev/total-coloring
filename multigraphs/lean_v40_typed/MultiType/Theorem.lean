import MultiType.Filled
import MultiType.Parameters
import MultiSlot.Theorem

/-! Theorem 5.8. The tolerances of each type are inputs here.
The finite range of types, all scale choices and the degree
threshold precede the choice of graph. -/

namespace MultiTotal.Graph

open Slots Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

set_option maxHeartbeats 6400000 in
theorem theorem_5_8 (a ρ : ℝ) (tiny : a ≤ 1/10000) (rp : 0 < ρ) (narrow : ρ ≤ a/400)
    (row : 10^9*a*((charge:ℝ)+10) ≤ 1)
    (q : ℕ → ℝ) (qp : ∀ i, 3 ≤ i → 0 < q i) (qs : ∀ i, 3 ≤ i → q i ≤ 1/10) :
    ∃ (z : ℝ) (N n J : ℕ) (c : Cutoffs N n) (α : ℕ → ℝ) (β γ : ℝ),
      0 < z ∧ 100*z ≤ ρ ∧ c.ρ = ρ ∧ 3 ≤ N ∧ 3 ≤ J ∧
      (∀ i, 3 ≤ i → MultiTotal.Typed.Small N (α i) (q i) (z^2) c.ρ) ∧
      ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ p r : ℕ, r+p = D+2 ∧
        Slots.Scale D p a z c.lam c.ρ (a/4/20) c.θ (3*rate N n) ∧
        MultiTotal.Typed.Size N D (z^2) c.ρ ∧
        ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
          [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
          ∃ X : G.Extraction D n N J α z a β γ, X.Conclusions c (weightThreshold z) ∧
            ∃ A f, X.LateColors c p r (a/4/20) q A f ∧ ∃ v u, X.AllColors c q A f v u := by
  obtain ⟨z,j,zp,_,width,_,_,_,_,_,_,_,_,_,step⟩ :=
    theorem_5_7 1 le_rfl a ρ (a/4/20) 1 zero_lt_one tiny rp narrow rfl row
  have sp : 0 < 4*share j := by unfold share; positivity
  let δ := (4*share j)/100000
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,γ,_,_,_,N₀,_,_,_,_,prepare⟩ :=
    step δ δ dp dp (by unfold δ; linarith only [sp])
  let N := max N₀ 3
  have hn : N₀ ≤ N := le_max_left _ _
  have np : 0 < N := by unfold N; omega
  have pr : 0 < protectionRate N := by unfold protectionRate; positivity
  let θ := min (protectionRate N/100) (min (ρ/100) ((4*share j)/1000))
  have pos : 0 < θ := by unfold θ; positivity
  have tight : 400*θ < 4*share j := by
    have ub : θ ≤ (4*share j)/1000 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [sp,ub]
  obtain ⟨n,go⟩ := prepare N hn θ pos (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) tight
  obtain ⟨c,_,cr,_,_,_,three,_,choose⟩ := go n le_rfl
  have cp : 0 < c.ρ := by rwa [cr]
  have bp : 0 < z^2 := by positivity
  have bs : z^2 ≤ 1/100 := by
    have small : z ≤ 1/10 := by linarith only [narrow,tiny,width]
    exact (pow_le_pow_left₀ zp.le small 2).trans (by norm_num)
  obtain ⟨α,sm⟩ := MultiTotal.Typed.coefficients N bp cp q qp qs
  obtain ⟨J,lo,β,_,_,_,work⟩ := choose α (fun i hi => (sm i hi).positive)
  obtain ⟨D₀,data⟩ := work q (fun i hi _ => (sm i hi).col)
  obtain ⟨D₁,sz⟩ := MultiTotal.Typed.size_eventually N bp bs cp c.width
  refine ⟨z,N,n,J,c,α,β,γ,zp,width,cr,three,lo,sm,max D₀ D₁,?_⟩
  intro D hd
  obtain ⟨left,right⟩ := max_le_iff.mp hd
  obtain ⟨_,k,r,_,_,_,pal,_,_,_,_,scale,_,host⟩ := data D left
  refine ⟨2^k,r,pal,scale,sz D right,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,concl,A,f,late,v,u,target⟩ := host G reg mu
  obtain ⟨g,w,all,_⟩ := X.all_colors c concl reg scale late mu three sm (sz D right) pal target
  exact ⟨X,concl,A,f,late,g,w,all⟩

end
end MultiTotal.Graph
