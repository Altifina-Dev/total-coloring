import MultiStages.FeeScale
import MultiStages.FirstChoice
import MultiStages.GroupSupply
import MultiStages.ReserveEdits

/-! The two selections of Lemma 7.6 for the original graph. The original
names of W and R can be different in different layers. The common
threshold also suffices for the later restoration. -/

namespace MultiTotal.Protect

open Finset Replacements TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I J B K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    [Fintype B] [Fintype K] {G : Graph V E} {d N p : ℕ} {θ θ₁ η : ℝ}

namespace FirstData

variable (D : FirstData G I J B K d N p θ θ₁ η)

def receivers := univ.biUnion D.S

theorem separate : Disjoint D.high D.receivers := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
  exact D.out x hx i hi

structure Chosen (W R : Finset E) (z : ℝ) (F : Finset E) (f : V → ℕ)
    (A : ↥D.high → Finset E) : Prop where
  first : D.Protected F f
  replaces : Replacements G W R F D.high D.receivers A
  reserve : ReserveEdit G R F (incoming D.high A) D.high D.receivers ((Real.log d)^2/z)
  arrive : ∀ x, (receipts G D.high D.receivers A x:ℝ) ≤ 64*((Real.log d)^2/z)
  perPart : ∀ i, ∑ x ∈ D.S i, (receipts G D.high D.receivers A x:ℝ) ≤
    (24*η*d+9*err d)/z

end FirstData

theorem protect_original (N p : ℕ) (hp : 1 ≤ p) {θ θ₁ z β γ : ℝ}
    (tp : 0 < θ) (ts : θ ≤ 1) (up : 0 < θ₁) (us : θ₁ ≤ 1)
    (zp : 0 < z) (zs : z ≤ 1) (bp : 0 < β) (gp : 0 < γ) (a : ℝ) (ha : 6 ≤ a) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, FeeScale d N θ θ₁ z β γ a ∧
      ∀ {V E I J B K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
        [Fintype B] [Fintype K] {G : Graph V E} {η : ℝ}
        (D : FirstData G I J B K d N p θ θ₁ η) (W R : Finset E),
        η ≤ 1 → Disjoint W R →
        (∀ x, z*d/4 - a ≤ ((available G R ∅ D.high D.receivers x).card:ℝ)) →
        ∃ F : Finset E, ∃ f : V → ℕ, ∃ A : ↥D.high → Finset E, D.Chosen W R z F f A := by
  obtain ⟨D₁,scale⟩ := fee_scale N tp up zp bp gp a ha
  obtain ⟨D₂,first⟩ := first_choice N p hp
  obtain ⟨D₃,second⟩ := replace_groups a ha z zp zs
  refine ⟨max D₁ (max D₂ D₃),?_⟩
  intro d hd
  obtain ⟨lo,hi⟩ := max_le_iff.mp hd
  obtain ⟨l,r⟩ := max_le_iff.mp hi
  have large := scale d lo
  refine ⟨large,?_⟩
  intro V E I J B K _ _ _ _ _ _ G η D W R es dis supply
  obtain ⟨F,f,fd⟩ := first d l D tp.le ts up.le us es large.hd large.logs large.cap
    large.he large.low large.core
  obtain ⟨A,moves,arrive,bud⟩ := second d r large.room G W R F D.high D.receivers f D.S η
    D.reg dis D.separate es (fun i => subset_biUnion_of_mem D.S (mem_univ i)) D.sep D.size
    fd.charge fd.single supply fd.weighted
  have fx (x : V) : (f x:ℝ) ≤ 2*((Real.log d)^2/z) := by
    refine (fd.single x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [le_div_iff₀ zp]
    simpa using mul_le_mul_of_nonneg_left zs (sq_nonneg (Real.log d))
  exact ⟨F,f,A,fd,moves,moves.edit fd.charge fx arrive,arrive,bud⟩

end
end MultiTotal.Protect
