import TotalColoring.SlotsTightHall

/-!
# Combining parts for the permutation argument

Take the disjoint sum of the index sets of all parts. An admissible
permutation of the sum preserves each part. Every local exchange then
gives a global exchange, even when the reserved group is in another part.
-/

namespace TotalColoring.Tight

open Finset
open scoped Classical
noncomputable section

variable {I : Type} {X : I → Type} [Fintype I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [DecidableEq I] (R : ∀ i, X i → X i → Prop) (w : ∀ i, X i → ℝ)

def within (x s : Σ i, X i) : Prop :=
  ∃ t : X x.1, s = ⟨x.1, t⟩ ∧ R x.1 x.2 t

theorem start_all (start : ∀ i, (assignments (R i)).Nonempty) :
    (assignments (within R)).Nonempty := by
  choose p hp using start
  let e : Equiv.Perm (Σ i, X i) := Equiv.sigmaCongrRight p
  refine ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rintro ⟨i, x⟩
  exact ⟨p i x, rfl, (mem_filter.mp (hp i)).2 x⟩

theorem restrict_all (p : Equiv.Perm (Σ i, X i)) (hp : p ∈ assignments (within R)) :
    ∃ f : ∀ i, Equiv.Perm (X i), (∀ i, f i ∈ assignments (R i)) ∧
      ∀ i x, p ⟨i, x⟩ = ⟨i, f i x⟩ := by
  have sub (i : I) (x : X i) : ∃ t : X i, p ⟨i, x⟩ = ⟨i, t⟩ ∧ R i x t :=
    (mem_filter.mp hp).2 ⟨i, x⟩
  choose g eq ok using sub
  have inj (i : I) : Function.Injective (g i) := by
    intro x y he
    have same := p.injective ((eq i x).trans ((congrArg (Sigma.mk i) he).trans (eq i y).symm))
    exact eq_of_heq (Sigma.mk.inj same).2
  let f (i) := Equiv.ofBijective (g i) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj i, rfl⟩)
  exact ⟨f, fun i => mem_filter.mpr ⟨mem_univ _, ok i⟩, eq⟩

theorem many_all (pos : ∀ i s, 0 ≤ w i s) (plenty : ∀ i, Plenty (R i) (w i))
    (p : Equiv.Perm (Σ i, X i)) (hp : p ∈ assignments (within R)) (u z : Σ i, X i) :
    1 ≤ w (p u).1 (p u).2 * (options (within R) p u z).card := by
  obtain ⟨f, valid, eq⟩ := restrict_all R p hp
  obtain ⟨i, x⟩ := u
  obtain ⟨r, reserve⟩ : ∃ r : X i, ∀ y : X i, y ≠ r → (⟨i, y⟩ : Σ j, X j) ≠ z := by
    by_cases h : ∃ t : X i, (⟨i, t⟩ : Σ j, X j) = z
    · obtain ⟨r, rfl⟩ := h
      exact ⟨r, fun y ne h => ne (eq_of_heq (Sigma.mk.inj h).2)⟩
    · exact ⟨x, fun y _ h' => h ⟨y, h'⟩⟩
  let embed : X i → Σ j, X j := Sigma.mk i
  have inj : Function.Injective embed := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have sub : (options (R i) (f i) x r).image embed ⊆ options (within R) p ⟨i, x⟩ z := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    obtain ⟨_, ne, one, two⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _, reserve y ne, ⟨_, eq i x, one⟩, ⟨_, eq i y, two⟩⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj] at le
  rw [eq i x]
  exact ((plenty i).many (pos i) (f i) (valid i) x r).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (pos _ _))

/-- The matching and exchange counts are local. Only the event charges
need information about the edges between different parts. -/
theorem simultaneous (pos : ∀ i s, 0 ≤ w i s)
    (room : ∀ i, ∃ c r, Room (R i) c r) (plenty : ∀ i, Plenty (R i) (w i))
    (events : Finset (Event (Σ i, X i))) (apart : ∀ e ∈ events, e.x ≠ e.y)
    (light : Event.Light events (fun s => w s.1 s.2)) :
    ∃ f : ∀ i, Equiv.Perm (X i), (∀ i, ∀ x, R i x (f i x)) ∧
      ∀ e ∈ events, ¬e.occurs (Equiv.sigmaCongrRight f) := by
  have start (i) : (assignments (R i)).Nonempty := by
    obtain ⟨_, _, h⟩ := room i
    exact h.start
  obtain ⟨p, hp, clear⟩ := light.place events _ (fun s => pos s.1 s.2)
    (many_all R w pos plenty) (start_all R start) apart
  obtain ⟨f, valid, eq⟩ := restrict_all R p hp
  have same : p = Equiv.sigmaCongrRight f := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    exact eq i x
  exact ⟨f, fun i => (mem_filter.mp (valid i)).2, same ▸ clear⟩

end
end TotalColoring.Tight
