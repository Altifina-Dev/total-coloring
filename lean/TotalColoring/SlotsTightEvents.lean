import TotalColoring.SlotsTightSwap

/-!
# Simultaneous placement of slots in tight parts

Each event prescribes the slots at two distinct groups. Events can
interact only by naming a common group or slot. In a swap of a group
and its assigned slot, every newly created incidence touches at least
one of those two indices. This preserves avoidance of nonneighbors.
-/

namespace TotalColoring.Tight

open Finset
open scoped Classical
noncomputable section

structure Event (X : Type*) where
  x : X
  y : X
  s : X
  t : X
  deriving DecidableEq

namespace Event

variable {X : Type*} [DecidableEq X]

def occurs (e : Event X) (p : Equiv.Perm X) := p e.x = e.s ∧ p e.y = e.t

def neighbor (e f : Event X) : Prop :=
  (f.x = e.x ∨ f.y = e.x) ∨ (f.x = e.y ∨ f.y = e.y) ∨
    (f.s = e.s ∨ f.t = e.s) ∨ (f.s = e.t ∨ f.t = e.t)

def fee (w : X → ℝ) (e : Event X) := 2 * (w e.s * w e.t)

omit [DecidableEq X] in
theorem fee_nonneg {w : X → ℝ} (pos : ∀ s, 0 ≤ w s) (e : Event X) : 0 ≤ fee w e :=
  mul_nonneg (by norm_num) (mul_nonneg (pos _) (pos _))

variable [Fintype X] {allow : X → X → Prop} {S : Finset (Event X)}

private theorem keep (e : Event X) (far : ∀ f ∈ S, ¬neighbor e f)
    {p : Equiv.Perm X} (hp : p ∈ avoids occurs (assignments allow) S)
    {x s y z : X} (hx : x = e.x ∨ x = e.y) (hs : s = e.s ∨ s = e.t)
    (eq : p x = s) (hy : y ∈ options allow p x z) :
    turn p x y ∈ avoids occurs (assignments allow) S := by
  obtain ⟨good, clear⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨turn_good good hy, ?_⟩
  intro f hf bad
  have separate := far f hf
  unfold neighbor at separate
  have unchanged (u v : X) (hu : u = f.x ∨ u = f.y) (hv : v = f.s ∨ v = f.t)
      (now : turn p x y u = v) : p u = v := by
    have ne : u ≠ x := by grind
    have out : u ≠ y := by
      intro h
      subst u
      change p (Equiv.swap x y y) = v at now
      rw [Equiv.swap_apply_right, eq] at now
      grind
    change p (Equiv.swap x y u) = v at now
    rwa [Equiv.swap_apply_of_ne_of_ne ne out] at now
  exact clear f hf ⟨unchanged _ _ (.inl rfl) (.inl rfl) bad.1,
    unchanged _ _ (.inr rfl) (.inr rfl) bad.2⟩

theorem conditional {w : X → ℝ} (pos : ∀ s, 0 ≤ w s)
    (many : ∀ p ∈ assignments allow, ∀ x z, 1 ≤ w (p x) * (options allow p x z).card)
    (e : Event X) (apart : e.x ≠ e.y) (far : ∀ f ∈ S, ¬neighbor e f) :
    2 * ((hits occurs (assignments allow) S e).card : ℝ) ≤
      fee w e * (avoids occurs (assignments allow) S).card := by
  let T := avoids occurs (assignments allow) S
  let R := T.filter fun p => p e.x = e.s
  have sub : T ⊆ assignments allow := filter_subset _ _
  have one : (R.card : ℝ) ≤ w e.s * T.card :=
    turn_bound pos many sub e.x e.s e.y (fun p hp eq _ hy =>
      keep e far hp (.inl rfl) (.inl rfl) eq hy)
  have two : ((R.filter fun p => p e.y = e.t).card : ℝ) ≤ w e.t * R.card := by
    apply turn_bound pos many (show R ⊆ assignments allow from (filter_subset _ _).trans sub)
      e.y e.t e.x
    intro p hp eq y hy
    obtain ⟨mem, atX⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨keep e far mem (.inr rfl) (.inr rfl) eq hy, ?_⟩
    change p (Equiv.swap e.y y e.x) = e.s
    rw [Equiv.swap_apply_of_ne_of_ne apart (mem_filter.mp hy).2.1.symm, atX]
  have eq : hits occurs (assignments allow) S e = R.filter fun p => p e.y = e.t := by
    ext p
    simp only [hits, R, T, mem_filter, occurs, and_assoc]
  rw [eq, fee]
  change _ ≤ 2 * (w e.s * w e.t) * T.card
  linarith only [two, mul_le_mul_of_nonneg_left one (pos e.t)]

/-- A finite family of simultaneous assignments exists if all exchange
counts and the sums of event weights at the resources satisfy the bounds. -/
theorem placement {w : X → ℝ} (pos : ∀ s, 0 ≤ w s)
    (many : ∀ p ∈ assignments allow, ∀ x z, 1 ≤ w (p x) * (options allow p x z).card)
    (start : (assignments allow).Nonempty)
    (events : Finset (Event X)) (apart : ∀ e ∈ events, e.x ≠ e.y)
    (low : ∀ e ∈ events, fee w e < 1)
    (sum : ∀ e ∈ events, ∀ U ⊆ events, (∀ f ∈ U, neighbor e f) → ∑ f ∈ U, fee w f ≤ 1 / 2) :
    ∃ p ∈ assignments allow, ∀ e ∈ events, ¬occurs e p := by
  apply avoid_events occurs _ neighbor (fee w) events start
    (fun e he => ⟨fee_nonneg pos e, low e he⟩) sum
  exact fun e he _ _ far => conditional pos many e (apart e he) far

end Event
end
end TotalColoring.Tight
