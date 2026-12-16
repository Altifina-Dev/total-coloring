import MultiFinal.Criterion
import MultiFinal.StructureScale
import MultiFinal.ReserveTrace

/-! Lemma 14.8 on the final graph. Retain the names and incidences
of the surviving reserved edges at the regular vertices. -/

namespace MultiTotal.FinalStep

open Finset Filter
open MultiTotal.Odd hiding Shape Estimate
open scoped Classical
noncomputable section

variable {V E Z F I : Type} [Fintype V] [Fintype E] [Fintype F]
    {G : Graph V E} {H : Graph Z F} {W : Finset V} {R : Finset E}
    {A : Finset Z} {T : Finset F} {S : I → Finset V}
    {p μ D n₀ : ℕ} {θ θ₁ γ β d₀ : ℝ}

/-- The degree, multiplicity and incidence estimates on the graph after replacement.
The vertices outside the groups and outside W belong to grouped cores. -/
structure FinalGraph (G : Graph V E) (S : I → Finset V) (W : Finset V)
    (p μ : ℕ) (θ θ₁ d₀ : ℝ) : Prop where
  degree : ∀ x, G.deg x + 1 ≤ p
  thin : Bounded G μ (untouched S)
  apart : Pairwise fun i j => Disjoint (S i) (S j)
  groups : ∀ i, Shape G p θ (S i)
  exposed : ∀ i, 1/(10*(μ:ℝ))*p/8 ≤ (G.boundary (S i)).card
  tiny : ∀ x ∈ untouched S, x ∉ W → (G.deg x : ℝ) ≤ 1/(10*(μ:ℝ))*p/100
  regular : ∀ x ∈ untouched S, x ∈ W → ∀ i,
    (G.deg x : ℝ) ≤ (p:ℝ)-p/10 ∨
    0.8*d₀ ≤ ((away G (S i) x).card:ℝ) ∨ θ₁*p/20 ≤ ((away G (S i) x).card:ℝ)

theorem FinalGraph.estimate (h : FinalGraph G S W p μ θ θ₁ d₀)
    (sc : Scale μ p D θ θ₁ γ d₀)
    (middle : ∀ Y ⊆ W, Y.card < p → p < μ * Y.card → (p:ℝ) ≤ phi G p Y) :
    Estimate G p S μ θ := by
  refine ⟨h.degree,h.thin,h.apart,outside_bound G p h.degree sc.pos h.thin h.tiny middle,
    fun i _ met => (h.groups i).visit sc.small sc.room met,
    fun i => sc.cut.trans (h.exposed i),?_⟩
  intro i x hx
  have large (le : (G.deg x : ℝ) ≤ (p:ℝ)-p/10) : room G p μ θ (S i) x := by
    left
    unfold slack
    linarith only [sc.spare,le]
  by_cases reg : x ∈ W
  · rcases h.regular x hx reg i with deg|pad|ext
    · exact large deg
    · exact Or.inr (sc.pad.trans pad)
    · exact Or.inr (sc.ext.trans ext)
  · exact large ((h.tiny x hx reg).trans sc.tiny)

/-- The regular part of the reserve split and the losses before the final
coloring. No induced inequality on the new graph is required. -/
structure Split (h : ReserveTrace G W R H A T) (p D n₀ : ℕ)
    (β d₀ : ℝ) (virtual : V → ℝ) : Prop where
  size : p ≤ n₀
  inside : ∀ Y ⊆ A, Y.card ≤ n₀ → 2*((H.inside Y ∩ T).card : ℝ) ≤ (1-β/8)*d₀*Y.card
  degree : ∀ x ∈ A, d₀-1 ≤ ((H.star T x).card : ℝ)
  loss : ∀ x : ↥W, ((H.star T (h.vertex x)).card : ℝ) ≤
    (G.star R x.val).card + virtual x.val + 3*(D:ℝ)^((7:ℝ)/8)
  paid : ∀ x ∈ W, virtual x ≤ slack G p x + 4*(D:ℝ)^((7:ℝ)/8)

theorem lemma_14_8 (g : FinalGraph G S W p μ θ θ₁ d₀) (h : ReserveTrace G W R H A T)
    {virtual : V → ℝ} (s : Split h p D n₀ β d₀ virtual)
    (pos : 1 ≤ μ) (tp : 0 < θ₁) (tl : θ₁ ≤ 1) (eq : θ = θ₁/(10^5*(μ:ℝ)))
    (space : 4 ≤ θ*p) (pl : (p:ℝ) ≤ 2*γ*D) (dl : γ*D/5 ≤ d₀)
    (scale : (μ:ℝ) ≤ β*d₀/8-2-7*(D:ℝ)^((7:ℝ)/8)) :
    ∃ c : E → Fin p, ∀ x, Set.InjOn c (G.star univ x) := by
  have sc := Scale.of_bounds pos tp tl eq space pl dl
  have middle := reserve_from_split G p W R h s.size s.inside s.degree virtual s.loss s.paid scale
  apply (g.estimate sc middle).color
  by_contra! no
  rw [show p = 0 by omega] at space
  norm_num at space

theorem eventual (μ : ℕ) (pos : 1 ≤ μ) (bp : 0 < β) (gp : 0 < γ)
    (tp : 0 < θ₁) (tl : θ₁ ≤ 1) (eq : θ = θ₁/(10^5*(μ:ℝ))) :
    ∀ᶠ D : ℕ in atTop, ∀ (p : ℕ) (d₀ : ℝ), γ*D ≤ (p:ℝ) → (p:ℝ) ≤ 2*γ*D →
      |d₀ - (γ/4)*D| ≤ 1 →
      ∀ {V E Z F I : Type} [Fintype V] [Fintype E] [Fintype F]
        {G : Graph V E} {H : Graph Z F} {W : Finset V} {R : Finset E}
        {A : Finset Z} {T : Finset F} {S : I → Finset V} {n₀ : ℕ},
      FinalGraph G S W p μ θ θ₁ d₀ →
      ∀ (h : ReserveTrace G W R H A T) (virtual : V → ℝ), Split h p D n₀ β d₀ virtual →
        ∃ c : E → Fin p, ∀ x, Set.InjOn c (G.star univ x) := by
  have mp : (0:ℝ) < μ := by exact_mod_cast pos
  have th : 0 < θ := by rw [eq]; positivity
  obtain ⟨n,big⟩ := exists_nat_ge (4/(θ*γ))
  filter_upwards [reserve_threshold μ bp gp,eventually_ge_atTop n] with D r dn
  intro p d₀ low pl near V E Z F I iV iE iF G H W R A T S n₀ g h v s
  have dl := r.1 d₀ near
  refine lemma_14_8 g h s pos tp tl eq ?_ pl dl (r.2.1.trans (r.2.2 d₀ dl))
  have large := (div_le_iff₀ (mul_pos th gp)).mp (big.trans (Nat.cast_le.mpr dn))
  linarith only [large,mul_le_mul_of_nonneg_left low th.le]

end
end MultiTotal.FinalStep
