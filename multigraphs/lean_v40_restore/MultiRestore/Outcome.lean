import MultiRestore.Means
import MultiRestore.Erasure

/-! One choice of erasures gives the single-vertex, regular-set,
grouped-core and directed padding estimates together. -/

namespace MultiTotal.Restore

open Finset Stage TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V]
variable [Fintype V] [Fintype E] [eqE : DecidableEq E] {G : Graph V E}
    {R : Finset V} {T : Finset (Request V E)} {A D : Finset E}
    {d N q μ g p : ℕ} {γ : ℝ} {m : V → ℕ}

structure Chosen (G : Graph V E) (A D : Finset E) (R : Finset V)
    (T : Finset (Request V E)) (m : V → ℕ) (Q : V → Finset E)
    (d N q μ : ℕ) (γ : ℝ) : Prop where
  erase : Stage.Erasure G A D m d Q
  regular : ∀ Y ⊆ R, recv D Y ∈ T →
    (tally Q (enter G D Y):ℝ) ≤ rate d N q μ γ * Y.card + err d
  aggregate : ∀ J ∈ T, ∀ β : ℝ, 0 ≤ β → β ≤ 1 → (J.volume G : ℝ) ≤ β*(d:ℝ)^2+d →
    (tally Q (J.event G):ℝ) ≤ groupRate d N q γ β + err d

omit [DecidableEq V] in
theorem incoming_estimate {Q : V → Finset E} (sub : ∀ x, Q x ⊆ G.star D x)
    (Y : Finset V) :
    (∑ x ∈ Y, ((incoming G Q x).card:ℝ)) ≤ (tally Q (enter G D Y):ℝ) := by
  rw [← Nat.cast_sum,Nat.cast_le]
  have eq : eqE = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [eq]
  exact incoming_tally (G := G) (B := D) (Q := Q) sub Y

theorem choose (s : Scale d N q μ g p γ) (f : Family G D R T d N μ g p)
    (a : Demand G R T m d N q)
    (supply : ∀ x ∈ R, 3*(g:ℝ)/4 + m x ≤ ((G.star (A ∩ D) x).card:ℝ)) :
    ∃ Q, Chosen G A D R T m Q d N q μ γ := by
  let S := G.star (A ∩ D)
  have sub : ∀ x, S x ⊆ G.star D x := fun _ => filter_subset_filter _ inter_subset_right
  have inc : ∀ x, ∀ e ∈ S x, G.Inc x e := fun _ _ he => (G.mem_star.mp he).2
  obtain ⟨Q,ok,tests⟩ := CanChoose.apply s.can R T f.deg sub s.pos a.off supply a.small
    f.size f.load (common_cap s f a inc)
  have within : ∀ x, Q x ⊆ G.star D x := fun x => (ok x).1.trans (sub x)
  refine ⟨Q,⟨fun x => (ok x).1,fun x => (ok x).2,?_⟩,?_,?_⟩
  · intro x
    have occ := incoming_estimate within {x}
    rw [sum_singleton] at occ
    exact occ.trans ((tests _ (f.single x)).trans
      ((add_le_add (point_mean s f a inc x) le_rfl).trans_eq (two_mul _).symm))
  · intro Y ys hit
    exact (tests _ hit).trans (add_le_add (regular_mean s f a inc Y ys hit) le_rfl)
  · intro J hj β bn bs vol
    exact (tests _ hj).trans (add_le_add (aggregate_mean s f a inc J hj bn bs vol) le_rfl)

variable {Q : V → Finset E}

omit [DecidableEq V] in
theorem Chosen.incoming_bound (h : Chosen G A D R T m Q d N q μ γ)
    (Y : Finset V) (ys : Y ⊆ R) (hit : recv D Y ∈ T) :
    (∑ x ∈ Y, ((incoming G Q x).card:ℝ)) ≤ rate d N q μ γ * Y.card + err d := by
  have sub (x : V) : Q x ⊆ G.star D x :=
    (h.erase.eligible x).trans (filter_subset_filter _ inter_subset_right)
  exact (incoming_estimate sub Y).trans (h.regular Y ys hit)

end
end MultiTotal.Restore
