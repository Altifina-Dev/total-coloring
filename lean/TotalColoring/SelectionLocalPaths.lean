import TotalColoring.SelectionLocalBranches
import TotalColoring.SelectionLocalIncidence

/-!
# Incidence bounds for the oriented selection menu

The active set in the menu is a subset of the full positive support
of the walk. Real endpoints, visits to a prescribed set and the two
physical encounter rules can therefore be counted there.
-/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk Selection
noncomputable section

variable {V C : Type} {n : ℕ}

private theorem first_in_list (k : ℕ) (x y : V) (s : Jumps V k) :
    x ∈ vertices k x y s := by
  cases k <;> simp [vertices]

private theorem jump_in_list (k : ℕ) (x y : V) (s : Jumps V k) (i : Fin k) :
    (s i).1 ∈ vertices k x y s ∧ (s i).2 ∈ vertices k x y s := by
  induction k generalizing x with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [vertices]
    cases i using Fin.cases with
    | zero =>
      exact ⟨by simp, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (first_in_list _ _ _ _))⟩
    | succ i =>
      obtain ⟨h, g⟩ := ih (s 0).2 (Fin.tail s) i
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ g)⟩

variable [DecidableEq V]

theorem jump_visited (q : Trial V C n) {e : V × V} (he : e ∈ jumpsOf q) :
    e.1 ∈ visits q ∧ e.2 ∈ visits q := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp he
  obtain ⟨a, b⟩ := jump_in_list _ q.2.1 q.2.2.1 q.2.2.2.2 i
  exact ⟨List.mem_toFinset.mpr a, List.mem_toFinset.mpr b⟩

variable [Fintype V] [Fintype C] [DecidableEq C]

theorem common_visit {q p : Trial V C n} (hp : p ∈ encounters q) :
    ∃ x ∈ visits q, x ∈ visits p := by
  rcases (mem_encounters _ _).mp hp with h | ⟨e, he, i, hit⟩
  · exact h.2
  obtain ⟨a, b⟩ := jump_visited q he
  have g := (jump_visited p (mem_image.mpr ⟨i, mem_univ _, rfl⟩)).1
  rcases hit with h | h
  · exact ⟨e.1, a, h.1 ▸ g⟩
  · exact ⟨e.2, b, h.1 ▸ g⟩

variable {S : Finset V} {T τ : ℝ} {B : ℕ} (D : System C S n T τ)

omit [DecidableEq C] in
theorem visits_card_of_set (support : D.RowSupport B) (X : Finset V)
    (P : Finset (Trial V C n))
    (valid : ∀ q ∈ P, 0 < full S D.weights q ∧ ∃ x ∈ X, x ∈ visits q) :
    P.card ≤ X.card * (Fintype.card C * routeCap n B) := by
  classical
  let row (x : V) := P.filter (fun q => x ∈ visits q)
  have sub : P ⊆ X.biUnion row := by
    intro q hq
    obtain ⟨x, hx, h⟩ := (valid q hq).2
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hq, h⟩⟩
  have count (x : V) : (row x).card ≤ Fintype.card C * routeCap n B :=
    D.visit_card support x _ fun q hq =>
      ⟨(valid q (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  simpa only [sum_const, smul_eq_mul] using sum_le_sum (s := X) (fun x _ => count x)

omit [Fintype C] [DecidableEq C] in
theorem real_end_visits {q : Trial V C n} (pos : 0 < full S D.weights q)
    {x : V} (hit : Sum.inl x = first q ∨ Sum.inl x = last S q) : x ∈ visits q := by
  apply List.mem_toFinset.mpr
  rcases hit with h | h
  · rw [Sum.inl.inj h]
    exact first_in_list _ _ _ _
  · unfold last at h
    split at h
    · rw [Sum.inl.inj h]
      exact last_mem (D.valid q pos).2.1
    · contradiction

section Menu

variable {Z : Type} [Fintype Z] {G : SimpleGraph Z} [DecidableRel G.Adj]
  {d : ℕ} {τ₁ w θ b : ℝ} {X : Finset Z} {parts : Finset (Finset Z)}
  {j : Z ↪ V} (H : System C S n (τ₁ / d) τ) (link : H.Link G X parts j w θ b)
  {R : ℕ} (params : (H.menu link).Parameters R)

theorem active_full {q : Trial V C n} (hq : q ∈ ((H.menu link).toVacancyData params).active) :
    0 < full S H.weights q := by
  have h : 0 < (H.menu link).weight q := (mem_filter.mp hq).2
  exact h.trans_le ((H.menu link).weight_bound q).2

theorem active_visits (support : H.RowSupport B) (x : V) :
    ((((H.menu link).toVacancyData params).active).filter
      (fun q => x ∈ visits q)).card ≤ Fintype.card C * routeCap n B := by
  refine H.visit_card support x _ ?_
  intro q hq
  exact ⟨H.active_full link params (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩

theorem active_incidence (support : H.RowSupport B) (v : Site V C n)
    (hv : v ∈ (H.menu link).real) :
    ((H.menu link).graph.incident v ∩ ((H.menu link).toVacancyData params).active).card ≤
      Fintype.card C * routeCap n B := by
  obtain ⟨x, _, rfl⟩ := mem_map.mp hv
  refine H.visit_card support x _ ?_
  intro q hq
  obtain ⟨hi, ha⟩ := mem_inter.mp hq
  have pos := H.active_full link params ha
  have he : Sum.inl x ∈ ({first q, last S q} : Finset (Site V C n)) :=
    (mem_filter.mp hi).2
  exact ⟨pos, H.real_end_visits pos (by simpa only [mem_insert, mem_singleton] using he)⟩

/-- Count a family of paths each meeting the reference path in a
physical vertex. This includes either direction of the encounter rule. -/
theorem active_meet (support : H.RowSupport B) (p : Trial V C n)
    (U : Finset (Trial V C n)) (sub : U ⊆ ((H.menu link).toVacancyData params).active)
    (meets : ∀ q ∈ U, q ∈ encounters p ∨ p ∈ encounters q) :
    U.card ≤ (2 * n + 4) * (Fintype.card C * routeCap n B) := by
  refine le_trans (H.visits_card_of_set support (visits p) U ?_)
    (Nat.mul_le_mul_right _ (visits_card p))
  intro q hq
  refine ⟨H.active_full link params (sub hq), ?_⟩
  rcases meets q hq with h | h
  · exact common_visit h
  · obtain ⟨x, hx, hy⟩ := common_visit h
    exact ⟨x, hy, hx⟩

/-- Only the incidences in the deletion masks and the test families
remain to be bounded. The degree and active endpoint bound are supplied
by the concrete walk and the menu. -/
theorem menu_counts {I J : Type} [Fintype I] [Fintype J] (support : H.RowSupport B)
    (mask : Trial V C n → Finset (Trial V C n)) (A : I → Finset (Site V C n))
    (U : J → Finset (Trial V C n)) {m m' a u u' : ℕ}
    (masks : ∀ p ∈ ((H.menu link).toVacancyData params).active,
      (mask p ∩ ((H.menu link).toVacancyData params).active).card ≤ m)
    (rev : ∀ p ∈ ((H.menu link).toVacancyData params).active,
      (readers ((H.menu link).toVacancyData params).active mask p).card ≤ m')
    (sets : ∀ i, A i ⊆ (H.menu link).real ∧ ((A i).card : ℝ) ≤ d)
    (vertices : ∀ v ∈ (H.menu link).real, (readers univ A v).card ≤ a)
    (loads : ∀ j, (U j ∩ ((H.menu link).toVacancyData params).active).card ≤ u)
    (reverseLoads : ∀ p ∈ ((H.menu link).toVacancyData params).active,
      (readers univ U p).card ≤ u') :
    ((H.menu link).toVacancyData params).Counts mask A U
      (2 * ((d + 1) * (Fintype.card C * routeCap n B)))
      (max (d * (Fintype.card C * routeCap n B * m)) u) (m' * (2 * a) + u') :=
  ((H.menu link).toVacancyData params).counts_of_incidence mask A U (n := d) le_rfl
    (H.active_incidence link params support) masks rev sets vertices loads reverseLoads

end Menu

end
end TotalColoring.Oriented.System
