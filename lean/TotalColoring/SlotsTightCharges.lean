import TotalColoring.SlotsTightPrice

/-!
# From edge counts and slot multiplicities to event charges

The collision events on one edge form a relation between its two sets
of slots. Both projections have fibers bounded by the maximum color
multiplicity. A slot of fixed color can occur in at most that many
events per boundary edge incidence of its part.
-/

namespace TotalColoring.Tight.Event

open Finset
open scoped Classical

variable {X C : Type*} [DecidableEq X] (P N : X → Finset X) (name : X → C)

structure Legal (e : Event X) : Prop where
  forward : e.y ∈ N e.x
  reverse : e.x ∈ N e.y
  left : e.s ∈ P e.x
  right : e.t ∈ P e.y
  first : e.x ∈ P e.s
  second : e.y ∈ P e.t
  same : name e.s = name e.t

structure Estimates (w : X → ℝ) (m : ℕ) (u v : ℝ) : Prop where
  pos : ∀ s, 0 ≤ w s
  cap : ∀ s, w s ≤ u
  colors : ∀ x a, ((P x).filter fun s => name s = name a).card ≤ m
  squares : ∀ x, ∑ s ∈ P x, (w s)^2 ≤ v
  perGroup : ∀ x, ((N x).card : ℝ) * (2 * m * v) ≤ 1 / 16
  perSlot : ∀ s, (∑ x ∈ P s, ((N x).card : ℝ)) * (2 * m * u^2) ≤ 1 / 16

private theorem squares_of_fibers {F : Type*} (T : Finset F) (π : F → X)
    (S : Finset X) (map : ∀ e ∈ T, π e ∈ S) (m : ℕ)
    (small : ∀ x ∈ S, (T.filter fun e => π e = x).card ≤ m)
    (w : X → ℝ) {v : ℝ} (sq : ∑ x ∈ S, (w x)^2 ≤ v) :
    ∑ e ∈ T, (w (π e))^2 ≤ m * v := by
  rw [← sum_fiberwise_of_maps_to' map (fun x => (w x)^2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small x hx)) (sq_nonneg _)

namespace Estimates

variable {P N name} {w : X → ℝ} {m : ℕ} {u v : ℝ} (a : Estimates P N name w m u v)

include a

theorem on_edge (T : Finset (Event X)) (legal : ∀ e ∈ T, Legal P N name e)
    (i j : X) (edge : ∀ e ∈ T, e.x = i ∧ e.y = j) :
    ∑ e ∈ T, fee w e ≤ 2 * m * v := by
  have left (e) (he : e ∈ T) : e.s ∈ P i := (edge e he).1 ▸ (legal e he).left
  have right (e) (he : e ∈ T) : e.t ∈ P j := (edge e he).2 ▸ (legal e he).right
  have first (s) (_ : s ∈ P i) : (T.filter fun e => e.s = s).card ≤ m := by
    apply le_trans _ (a.colors j s)
    apply card_le_card_of_injOn Event.t
    · intro e he
      obtain ⟨mem, eq⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨right _ mem, (legal _ mem).same.symm.trans (congrArg name eq)⟩
    · intro e he f hf eq
      obtain ⟨mem, es⟩ := mem_filter.mp he
      obtain ⟨mem', fs⟩ := mem_filter.mp hf
      have := edge e mem
      have := edge f mem'
      cases e
      cases f
      grind
  have second (t) (_ : t ∈ P j) : (T.filter fun e => e.t = t).card ≤ m := by
    apply le_trans _ (a.colors i t)
    apply card_le_card_of_injOn Event.s
    · intro e he
      obtain ⟨mem, eq⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨left _ mem, (legal _ mem).same.trans (congrArg name eq)⟩
    · intro e he f hf eq
      obtain ⟨mem, et⟩ := mem_filter.mp he
      obtain ⟨mem', ft⟩ := mem_filter.mp hf
      have := edge e mem
      have := edge f mem'
      cases e
      cases f
      grind
  calc
    _ ≤ ∑ e ∈ T, ((w e.s)^2 + (w e.t)^2) := by
      apply sum_le_sum
      intro e _
      unfold fee
      linarith only [sq_nonneg (w e.s - w e.t)]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add (squares_of_fibers T _ _ left m first w (a.squares i))
        (squares_of_fibers T _ _ right m second w (a.squares j))).trans_eq (by ring)

theorem at_group (T : Finset (Event X)) (legal : ∀ e ∈ T, Legal P N name e)
    (i : X) (fixed : ∀ e ∈ T, e.x = i) : ∑ e ∈ T, fee w e ≤ 1 / 16 := by
  have maps : ∀ e ∈ T, e.y ∈ N i := fun e he => (fixed e he) ▸ (legal e he).forward
  rw [← sum_fiberwise_of_maps_to maps]
  apply le_trans _ (a.perGroup i)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j _
  exact a.on_edge _ (fun e he => legal e (mem_filter.mp he).1) i j (fun e he =>
    ⟨fixed e (mem_filter.mp he).1, (mem_filter.mp he).2⟩)

theorem at_slot (T : Finset (Event X)) (legal : ∀ e ∈ T, Legal P N name e)
    (s : X) (fixed : ∀ e ∈ T, e.s = s) : ∑ e ∈ T, fee w e ≤ 1 / 16 := by
  have maps : ∀ e ∈ T, e.x ∈ P s := fun e he => (fixed e he) ▸ (legal e he).first
  rw [← sum_fiberwise_of_maps_to maps]
  apply le_trans _ (a.perSlot s)
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  let M := T.filter fun e => e.x = x
  have maps' : ∀ e ∈ M, e.y ∈ N x := fun e he =>
    (mem_filter.mp he).2 ▸ (legal e (mem_filter.mp he).1).forward
  rw [← sum_fiberwise_of_maps_to maps', ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y _
  let F := M.filter fun e => e.y = y
  have facts (e) (he : e ∈ F) : e ∈ T ∧ e.x = x ∧ e.y = y ∧ e.s = s :=
    ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp (mem_filter.mp he).1).2,
      (mem_filter.mp he).2, fixed e (mem_filter.mp (mem_filter.mp he).1).1⟩
  have size : F.card ≤ m := by
    apply le_trans _ (a.colors y s)
    apply card_le_card_of_injOn Event.t
    · intro e he
      obtain ⟨mem, _, ey, es⟩ := facts e he
      exact mem_filter.mpr ⟨ey ▸ (legal _ mem).right,
        (legal _ mem).same.symm.trans (congrArg name es)⟩
    · intro e he f hf eq
      have := facts e he
      have := facts f hf
      cases e
      cases f
      grind
  have each (e : Event X) : fee w e ≤ 2 * u^2 := by
    have le := mul_le_mul (a.cap e.s) (a.cap e.t) (a.pos _) ((a.pos _).trans (a.cap e.s))
    unfold fee
    linarith only [le]
  apply (sum_le_sum (s := F) (fun e _ => each e)).trans
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)).trans_eq (by ring)

omit a in
private def reverse (e : Event X) : Event X := ⟨e.y, e.x, e.t, e.s⟩

omit a [DecidableEq X] in
private theorem reverse_fee (e : Event X) : fee w (reverse e) = fee w e := by
  unfold fee reverse
  simp only [mul_comm (w e.t)]

theorem light (T : Finset (Event X)) (legal : ∀ e ∈ T, Legal P N name e) :
    Light T w := by
  have inv : Function.Involutive (reverse (X := X)) := fun _ => rfl
  have rev (D : Finset (Event X)) (sub : D ⊆ T) :
      ∀ e ∈ D.image reverse, Legal P N name e := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨ab, ba, l, r, s, t, eq⟩ := legal f (sub hf)
    exact ⟨ba, ab, r, l, t, s, eq.symm⟩
  have eq (D : Finset (Event X)) : ∑ e ∈ D.image reverse, fee w e = ∑ e ∈ D, fee w e := by
    rw [sum_image inv.injective.injOn]
    exact sum_congr rfl fun e _ => reverse_fee e
  unfold Light charged
  refine ⟨fun i => ?_, fun i => ?_, fun s => ?_, fun s => ?_⟩
  · rw [← sum_filter]
    exact a.at_group _ (fun e he => legal _ (mem_filter.mp he).1) i (fun _ h => (mem_filter.mp h).2)
  · rw [← sum_filter, ← eq]
    apply a.at_group _ (rev _ (filter_subset _ _)) i
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hf).2
  · rw [← sum_filter]
    exact a.at_slot _ (fun e he => legal _ (mem_filter.mp he).1) s (fun _ h => (mem_filter.mp h).2)
  · rw [← sum_filter, ← eq]
    apply a.at_slot _ (rev _ (filter_subset _ _)) s
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hf).2

end Estimates
end TotalColoring.Tight.Event
