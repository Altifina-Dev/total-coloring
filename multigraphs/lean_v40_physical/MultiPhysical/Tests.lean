import MultiShortcut.Tests
import MultiPhysical.Watch

/-! The additional tests of Proposition 14.3 are selected after
the reserve and before choosing any matchings. Project each assigned
set once, using injectivity on live vertices. -/

namespace MultiTotal.Physical

open Finset Graph Walk
open scoped Classical
noncomputable section

variable {V W I E : Type} [Fintype I] [DecidableEq W]
    (S : Finset V) (f : V → W) (e : V → Option I)

def tests : Finset (Finset W) :=
  univ.image fun i => (S.filter fun x => e x = some i).image f

theorem frequency (inj : Set.InjOn f (↑S : Set V)) (x : W) :
    ((tests S f e).filter fun U => x ∈ U).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro U hu T ht
  obtain ⟨hu,hx⟩ := mem_filter.mp hu
  obtain ⟨ht,hy⟩ := mem_filter.mp ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  obtain ⟨y,yi,yx⟩ := mem_image.mp hx
  obtain ⟨z,zj,zx⟩ := mem_image.mp hy
  obtain ⟨ys,yi⟩ := mem_filter.mp yi
  obtain ⟨zs,zj⟩ := mem_filter.mp zj
  have eq := inj ys zs (yx.trans zx.symm)
  subst z
  rw [Option.some.inj (yi.symm.trans zj)]

variable {S f e} {d : ℕ} {a L : ℝ} {U : Finset W}

theorem size (sub : S.image f ⊆ U)
    (bound : ∀ i, ((S.filter fun x => e x = some i).card:ℝ) ≤ a) (low : a ≤ d) :
    ∀ T ∈ tests S f e, T ⊆ U ∧ T.card ≤ d := by
  intro T ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact ⟨(image_subset_image (filter_subset _ _)).trans sub,
    card_image_le.trans (Nat.cast_le.mp ((bound i).trans low))⟩

theorem rare (inj : Set.InjOn f (↑S : Set V))
    (bound : ∀ i, ((S.filter fun x => e x = some i).card:ℝ) ≤ a)
    (cap : 4*a+Stage.allowance d ≤ L) (g : W → ℝ)
    (test : ∀ T ∈ tests S f e, ∑ x ∈ T, g x ≤ 4*(T.card:ℝ)+Stage.allowance d) (i : I) :
    (∑ y ∈ S.filter (fun y => e y = some i), g (f y)) ≤ L := by
  have rest : Set.InjOn f (↑(S.filter fun x => e x = some i) : Set V) :=
    fun _ hx _ hy => inj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have h := test _ (mem_image_of_mem _ (mem_univ i))
  rw [sum_image rest,card_image_of_injOn rest] at h
  exact h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left (bound i) (by norm_num : (0:ℝ) ≤ 4))
    _).trans cap)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {R : Finset E} {A B : I → Finset V}
    {γ u l b ε : ℝ} {μ m : ℕ}

local notation "E₀" => assign S (coreMass G R A B u) ε

theorem eligible (p : Shortcut.Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*b*d)
    (ep : 0 < ε) (small : 4*b ≤ ε) (inj : Set.InjOn f (↑S : Set V)) (sub : S.image f ⊆ U) :
    (∀ T ∈ tests S f E₀, T ⊆ U ∧ T.card ≤ d) ∧
    ∀ x, ((tests S f E₀).filter fun T => x ∈ T).card ≤ d^m := by
  refine ⟨size sub (p.class_bound total ep) ?_,fun x =>
    (frequency S f E₀ inj x).trans (show 1 ≤ d^m by have hd : 0 < d := Nat.cast_pos.mp p.dp; exact Nat.one_le_of_lt (by positivity))⟩
  rw [div_le_iff₀ ep,mul_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_right small p.dp.le

end
end MultiTotal.Physical
