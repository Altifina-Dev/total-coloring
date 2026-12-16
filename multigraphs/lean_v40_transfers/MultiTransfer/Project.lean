import MultiStep.Route

/-! Forget the labels on the reserve steps by summing their masses.
Every route of positive mass still admits labels avoiding the protected
names, and both endpoint marginals stay unchanged. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

theorem project_alloc {X Y J : Type} [Fintype Y] [Fintype J]
    {L : J → Type} [∀ r, Fintype (L r)] {S : Finset X} {w : X → Y → J → ℝ}
    {f t : X → Y → (Σ r, L r) → ℝ} {a : ℝ}
    (alloc : TotalColoring.Flow.Allocated S f t a)
    (total : ∀ x y r, ∑ i, f x y ⟨r,i⟩ = w x y r) :
    ∃ p, TotalColoring.Flow.Allocated S w p a ∧
      (∀ x y r, p x y r = ∑ i, t x y ⟨r,i⟩) ∧
      (∀ x y r, 0 < p x y r → ∃ i, 0 < t x y ⟨r,i⟩) := by
  let p (x : X) (y : Y) (r : J) := ∑ i, t x y ⟨r,i⟩
  have mass (x y) : ∑ r, p x y r = ∑ z, t x y z := by
    rw [Fintype.sum_sigma]
  refine ⟨p, ⟨?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl, ?_⟩
  · exact fun x y r => sum_nonneg fun i _ => alloc.nn x y ⟨r,i⟩
  · intro x y r
    rw [← total, mul_sum]
    exact sum_le_sum fun i _ => alloc.bound x y ⟨r,i⟩
  · intro x hx y r
    exact sum_eq_zero fun i _ => alloc.off x hx y ⟨r,i⟩
  · intro x hx
    exact (sum_congr rfl fun y _ => mass x y).trans (alloc.row x hx)
  · intro y
    exact (sum_congr rfl fun x _ => mass x y).trans_le (alloc.col y)
  · intro x y r pos
    by_contra! h
    exact pos.not_ge (sum_nonpos fun i _ => h i)

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F U : Finset E}
    {A B : I → Finset V} {S T : Finset V} {d h : ℕ} {u γ L g : ℝ}

local notation "M₀" => matchMatrix G U A B
local notation "K₀" => short A B (remain (actual G R u))

theorem Routed.project (p : Routed G R F U S A B u T γ L g h d) :
    ∃ w, TotalColoring.Flow.Allocated T
      (pairWeight (actual G R u + (K₀)) (M₀) (flowLength γ L h)) w (2048 * g / (L * d)) ∧
      ∀ x y r, 0 < w x y r →
        Valid T (matchGood G U S) (actual G (R \ F) u + (K₀)) (M₀) x y r ∧
        ∃ lab : Labels E r, ∀ i, match lab i with
        | none => 0 < (K₀) (endpoints x r i).1 (endpoints x r i).2
        | some e => e ∈ R ∧ e ∉ F ∧ e ∈ G.bundle (endpoints x r i).1 (endpoints x r i).2 := by
  obtain ⟨t, alloc, valid⟩ := p
  obtain ⟨w, ok, _, support⟩ := project_alloc (L := Labels E) alloc
    (namedWeight_sum G R u (M₀) (K₀))
  refine ⟨w, ok, ?_⟩
  intro x y r pos
  obtain ⟨lab, hit⟩ := support x y r pos
  obtain ⟨path, names⟩ := valid x y ⟨r,lab⟩ hit
  exact ⟨path, lab, names⟩

end
end MultiTotal.Walk
