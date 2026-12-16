import MultiGrouped.Extract

/-! Uniform padding bounds before restricting to the ungrouped family.
On an untested part no absorption occurs, so the initial loss bound is
sufficient regardless of its type index. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N m α r a β γ)
    (L : X.later.Tests) (c : Cutoffs N n) {w : ℝ} (parts : X.later.FixedPartBounds c L a w)

local notation "hostP" => X.later.hostParts L X.bound X.positive X.first
local notation "Z" => X.later.absorb L

include parts

private theorem pad_later {t : ℝ} (ha : a ≤ t) (ht : 2*c.θ ≤ t)
    (i : X.later.idx) (x : V) (hx : x ∈ (Z).enlarged G D i) :
    (1-t)*D ≤ ((G.star ((Z).retained G D i) x).card:ℝ) := by
  by_cases test : (Z).tested i
  · obtain ⟨_,_,_,_,_,_,tight,small,_⟩ := parts i
    by_cases h : (Z).tight i
    · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (Nat.cast_nonneg D)).trans
        ((tight test h).2.1 x hx)
    · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ht _) (Nat.cast_nonneg D)).trans
        ((small test h).2.2 x hx)
  · refine (Z).minimum_degree X.bound X.positive (i := i) ?_ ?_ x hx
    · intro y hy
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (c.loss.trans ht) _)
        (Nat.cast_nonneg D)).trans (X.later.initial_degree i y hy)
    · intro other
      change L.test (X.later.pair i).val.1 at other
      rw [X.later.pair_core] at other
      exact (test other).elim

theorem pad_bounds (hr : 100*r ≤ 1) (ha : a ≤ 1/10000) : G.PadBounds hostP N D := by
  refine (Z).hostParts_bounds X.bound X.positive X.first (X.later.host_away L)
    hr ha (fun i => (parts i).2.1) ?_
  intro i x hx
  rw [(Z).retained_degree X.bound X.positive hx]
  exact X.pad_later L c parts ha (by linarith only [c.spread,c.order,c.high]) i x hx

theorem pad_retained {t : ℝ} (ha : a ≤ t) (ht : 2*c.θ ≤ t)
    (i : ↥X.A ⊕ X.later.idx) (x : V) (hx : x ∈ (hostP).part i) :
    (1-t)*D ≤ ((G.star (G.retainedPart hostP i) x).card:ℝ) := by
  cases i with
  | inl s =>
    rw [(Z).hostParts_first X.bound X.positive X.first (X.later.host_away L)]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (Nat.cast_nonneg D)).trans
      ((X.first_bounds s.property).2.2 x hx)
  | inr i =>
    rw [(Z).hostParts_later X.bound X.positive X.first (X.later.host_away L)]
    exact X.pad_later L c parts ha ht i x hx

theorem pad_point {μ : ℕ} (ha : a ≤ 1/(100*μ:ℝ)) (ht : 2*c.θ ≤ 1/(100*μ:ℝ))
    (i : ↥X.A ⊕ X.later.idx) (x : V) (hx : x ∈ (hostP).part i) :
    ((G.star (G.keptEdges hostP) x).card:ℝ) ≤ D/(100*μ:ℝ) := by
  have cap := Nat.cast_le (α := ℝ) |>.mpr
    ((G.kept_degree hostP hx).le.trans ((G.deg_le x).trans X.bound))
  rw [Nat.cast_add] at cap
  have keep := X.pad_retained L c parts ha ht i x hx
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul] at keep
  linarith only [cap,keep]

end
end MultiTotal.Graph.Extraction
