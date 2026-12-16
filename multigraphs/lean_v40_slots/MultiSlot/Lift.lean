import MultiOwner.Table
import TotalColoring.SlotsTightParts

/-! Lift the local switch counts on each part to permutations of the
disjoint union. One reserved class may be removed from the options. -/

namespace MultiTotal.Owners

open Finset TotalColoring.Tight
open scoped Classical
noncomputable section

variable {I : Type} {X : I → Type} [Fintype I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [DecidableEq I] (R : ∀ i, X i → X i → Prop) (w : ∀ i, X i → ℝ)

variable {d : ℝ}

theorem lift_swaps (p : Equiv.Perm (Σ i, X i)) (hp : p ∈ assignments (within R))
    (many : ∀ i, ∀ e ∈ assignments (R i), ∀ x, 2*d/w i (e x) ≤ (swaps (R i) e x).card)
    (u : Σ i, X i) :
    2*d/w (p u).1 (p u).2 ≤ (swaps (within R) p u).card := by
  obtain ⟨f,valid,eq⟩ := restrict_all R p hp
  obtain ⟨i,x⟩ := u
  let embed : X i → Σ i, X i := Sigma.mk i
  have inj : Function.Injective embed := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have sub : (swaps (R i) (f i) x).image embed ⊆ swaps (within R) p ⟨i,x⟩ := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨ne,one,two⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,fun h => ne (inj h),⟨_,eq i x,one⟩,⟨_,eq i y,two⟩⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj] at le
  rw [eq i x]
  exact (many i _ (valid i) x).trans (Nat.cast_le.mpr le)

theorem simultaneous (dp : 0 < d)
    (cost : ∀ i s, 0 < w i s ∧ w i s ≤ d/4)
    (start : ∀ i, (assignments (R i)).Nonempty)
    (many : ∀ i, ∀ p ∈ assignments (R i), ∀ x, 2*d/w i (p x) ≤ (swaps (R i) p x).card)
    (events : Finset (Event (Σ i, X i))) (apart : ∀ e ∈ events, e.x ≠ e.y)
    (light : Event.Light events (fun s => w s.1 s.2/d)) :
    ∃ f : ∀ i, Equiv.Perm (X i), (∀ i, ∀ x, R i x (f i x)) ∧
      ∀ e ∈ events, ¬e.occurs (Equiv.sigmaCongrRight f) := by
  let price (s : Σ i, X i) := w s.1 s.2
  have room (p) (hp : p ∈ assignments (within R)) (x z : Σ i, X i) :
      1 ≤ price (p x)/d * (options (within R) p x z).card := by
    have sub : swaps (within R) p x ⊆ insert z (options (within R) p x z) := by
      intro y hy
      obtain ⟨hy,_,a,b⟩ := mem_filter.mp hy
      by_cases eq : y = z
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hy,eq,a,b⟩))
    have bound : ((swaps (within R) p x).card:ℝ) ≤
        (options (within R) p x z).card + 1 := by
      exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)
    have c : 0 < price (p x) ∧ price (p x) ≤ d/4 := cost _ _
    have size := (div_le_iff₀ c.1).mp (lift_swaps R w p hp many x)
    rw [div_mul_eq_mul_div,le_div_iff₀ dp]
    linarith only [size,mul_le_mul_of_nonneg_right bound c.1.le,c.2,dp]
  obtain ⟨p,hp,clear⟩ := light.place events _ (fun s => (div_pos (cost _ _).1 dp).le)
    room (start_all R start) apart
  obtain ⟨f,valid,eq⟩ := restrict_all R p hp
  have same : p = Equiv.sigmaCongrRight f := by
    apply Equiv.ext
    rintro ⟨i,x⟩
    exact eq i x
  exact ⟨f,fun i => (mem_filter.mp (valid i)).2,same ▸ clear⟩

end
end MultiTotal.Owners
