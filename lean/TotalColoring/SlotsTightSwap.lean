import TotalColoring.SlotsTightAvoid

/-!
# Counting assignments after one exchange

Represent the groups and slots by the same finite index type. A slot
is identified by its index even when several slots carry one color.
One swap moves a prescribed slot from x to y. The resulting permutation
determines y and then the original permutation.
-/

namespace TotalColoring.Tight

open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def assignments (allow : X → X → Prop) : Finset (Equiv.Perm X) :=
  univ.filter fun p => ∀ x, allow x (p x)

def options (allow : X → X → Prop) (p : Equiv.Perm X) (x z : X) : Finset X :=
  univ.filter fun y => y ≠ z ∧ allow y (p x) ∧ allow x (p y)

def turn (p : Equiv.Perm X) (x y : X) : Equiv.Perm X := (Equiv.swap x y).trans p

theorem turn_good {allow : X → X → Prop} {p : Equiv.Perm X} (hp : p ∈ assignments allow)
    {x y z : X} (hy : y ∈ options allow p x z) : turn p x y ∈ assignments allow := by
  obtain ⟨_, _, atY, atX⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_univ _, fun u => ?_⟩
  change allow u (p (Equiv.swap x y u))
  by_cases a : u = x
  · subst u
    rwa [Equiv.swap_apply_left]
  by_cases b : u = y
  · subst u
    rwa [Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne a b]
  exact (mem_filter.mp hp).2 u

theorem turn_bound {allow : X → X → Prop} {w : X → ℝ} (pos : ∀ s, 0 ≤ w s)
    (many : ∀ p ∈ assignments allow, ∀ x z, 1 ≤ w (p x) * (options allow p x z).card)
    {T : Finset (Equiv.Perm X)} (sub : T ⊆ assignments allow) (x s z : X)
    (closed : ∀ p ∈ T, p x = s → ∀ y ∈ options allow p x z, turn p x y ∈ T) :
    ((T.filter fun p => p x = s).card : ℝ) ≤ w s * T.card := by
  let S := T.filter fun p => p x = s
  let D := S.sigma fun p => options allow p x z
  let f (u : Σ _p : Equiv.Perm X, X) := turn u.1 x u.2
  have parse (u) (hu : u ∈ D) :
      u.1 ∈ T ∧ u.1 x = s ∧ u.2 ∈ options allow u.1 x z :=
    ⟨(mem_filter.mp (mem_sigma.mp hu).1).1, (mem_filter.mp (mem_sigma.mp hu).1).2,
      (mem_sigma.mp hu).2⟩
  have moved (u) (hu : u ∈ D) : f u u.2 = s := by
    change u.1 (Equiv.swap x u.2 u.2) = s
    rw [Equiv.swap_apply_right, (parse u hu).2.1]
  have inj : Set.InjOn f D := by
    rintro ⟨p, y⟩ hp ⟨q, v⟩ hq eq
    have same := moved _ hp
    rw [eq] at same
    have a : y = v := (f ⟨q, v⟩).injective (same.trans (moved _ hq).symm)
    subst v
    have b : p = q := by
      ext t
      obtain ⟨u, rfl⟩ := (Equiv.swap x y).surjective t
      exact congrArg (fun r : Equiv.Perm X => r u) eq
    subst q
    rfl
  have inside : D.image f ⊆ T := by
    apply image_subset_iff.mpr
    intro u hu
    obtain ⟨p, eq, hy⟩ := parse u hu
    exact closed _ p eq _ hy
  have le := card_le_card inside
  rw [card_image_iff.mpr inj] at le
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (pos s))
  unfold D
  rw [card_sigma, Nat.cast_sum, mul_sum]
  change (S.card : ℝ) ≤ _
  have count : (S.card : ℝ) = ∑ _p ∈ S, (1 : ℝ) := by simp
  rw [count]
  apply sum_le_sum
  intro p hp
  obtain ⟨mem, eq⟩ := mem_filter.mp hp
  simpa only [eq] using many p (sub mem) x z

end
end TotalColoring.Tight
