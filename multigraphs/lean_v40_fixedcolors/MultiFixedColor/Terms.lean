import MultiFixedColor.Price
import MultiFixedColor.TypedScale

/-! The density parameters of each type are chosen before the
number of types is known. The finite family of degree thresholds
is then taken together with the common bound for large parts. -/

namespace MultiTotal.FixedColor

open Filter

structure Terms (N J d μ : ℕ) (w t θ γ ρ : ℝ) (α q : ℕ → ℝ) : Prop where
  tiny : ∀ i, 3 ≤ i → Typed.Small N (α i) (q i) (w^2) ρ
  size : Typed.Size N d (w^2) ρ
  pay : ∀ i, 3 ≤ i → 10^6*((N:ℝ)+5)^2*(Typed.cap N:ℝ)*α i ≤ ρ*t ∧
    10000*((N:ℝ)+5)*α i ≤ ρ*t ∧ q i ≤ t/10
  tail : Typed.limit N (w^2) ≤ t*d/10
  typed : ∀ j, 3 ≤ j → j ≤ J → TypedScale N μ d θ γ (α j) (q j)

theorem terms (N : ℕ) {μ : ℕ} {w t θ γ ρ : ℝ}
    (mp : 4 ≤ μ) (wp : 0 < w) (wl : w^2 ≤ 1/100)
    (tp : 0 < t) (tl : t ≤ 1/40) (hp : 0 < θ) (hg : θ ≤ γ) (gl : γ ≤ 1)
    (rp : 0 < ρ) (rl : ρ ≤ 1/100) (q : ℕ → ℝ)
    (qp : ∀ i, 0 < q i) (qs : ∀ i, q i ≤ t/10) :
    ∃ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) ∧
      ∀ J, ∀ᶠ d : ℕ in atTop, Terms N J d μ w t θ γ ρ α q := by
  obtain ⟨α,h⟩ := coefficients N μ hp wp rp tp (by linarith only [tl]) q
    (fun i _ => qp i) (fun i _ => qs i)
  have ap (i) (hi : 3 ≤ i) := (h i hi).2.1
  refine ⟨α,ap,fun J => ?_⟩
  have counts := typed_scales (μ := μ) (by omega) hp hg gl ap
    (fun i hi => (h i hi).2.2.1) (fun i _ => qp i) (fun i hi => (h i hi).2.2.2.1) J
  obtain ⟨D,sizes⟩ := Typed.size_eventually N (sq_pos_of_pos wp) wl rp rl
  filter_upwards [counts,eventually_ge_atTop D,
    Residual.linear_budget (10*Typed.limit N (w^2)) tp] with d tests hd large
  refine ⟨fun i hi => (h i hi).1,sizes d hd,?_,by linarith only [large],tests⟩
  intro i hi
  obtain ⟨_,_,_,_,u,v⟩ := h i hi
  exact ⟨u,v,qs i⟩

end MultiTotal.FixedColor
